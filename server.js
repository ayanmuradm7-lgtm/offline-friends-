/**
 * Offline Friends Relay Server (Protocol v1)
 * Single-file Node.js WebSocket & Health Check Relay Server
 * Includes:
 * - Account System v2: Mojang UUID verification for Premium accounts, Scrypt Passwords & 20-char Recovery Codes for Offline accounts, and Legacy Token backward compatibility
 * - Sliding 60-day Sessions (max 10 per account, SHA-256 hashed 32-byte base64url tokens)
 * - Safe, Idempotent Database Migration with automatic timestamped backup
 * - Brute-Force Protection (5 failed logins/15m per account -> 15m lock; 20 failed/hr per IP; 10 premium proofs/min per IP; delayed wrong-password replies)
 * - Admin Password Reset via ADMIN_RESET_USERNAME environment variable
 * - Friends, Presence, Offline Queued DMs, Live Position Tracking, Custom Avatars, and World Hosting / LAN Invites (e4mc)
 */

const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = parseInt(process.env.PORT || '3000', 10);
const DATA_FILE = path.join(__dirname, 'relay_data.json');

// Protocol & Security Constants
const SEVEN_DAYS_MS = 7 * 24 * 60 * 60 * 1000;
const SIXTY_DAYS_MS = 60 * 24 * 60 * 60 * 1000;
const MAX_SESSIONS_PER_ACCOUNT = 10;
const CHALLENGE_TTL_MS = 30 * 1000;
const ACCOUNT_LOCK_WINDOW_MS = 15 * 60 * 1000;
const ACCOUNT_LOCK_DURATION_MS = 15 * 60 * 1000;
const ACCOUNT_MAX_FAILED_LOGINS = 5;
const IP_LOGIN_WINDOW_MS = 60 * 60 * 1000;
const IP_MAX_FAILED_LOGINS = 20;
const IP_PREMIUM_WINDOW_MS = 60 * 1000;
const IP_MAX_PREMIUM_ATTEMPTS = 10;
const WRONG_PASSWORD_DELAY_MS = 250;

const MAX_QUEUED_PER_FRIEND = 50;
const MAX_QUEUED_OPS_PER_FRIEND = 100;
const MAX_DM_LENGTH = 256;
const RATE_LIMIT_COUNT = 20;
const RATE_LIMIT_WINDOW_MS = 30 * 1000;
const CLIENT_TIMEOUT_MS = 75 * 1000;
const TRACK_INACTIVITY_TIMEOUT_MS = 120 * 1000;
const TRACK_RATE_LIMIT_PER_SEC = 3;
const PROFILE_RATE_LIMIT_MS = 10 * 1000;
const HOST_UPDATE_RATE_LIMIT_MS = 2000;
const INVITE_RATE_LIMIT_COUNT = 10;
const INVITE_RATE_LIMIT_WINDOW_MS = 60 * 1000;
const JOIN_INTENT_TTL_MS = 120 * 1000; // 2 minutes

// Built-in list of 140+ very common passwords (checked case-insensitively)
const COMMON_PASSWORDS = new Set([
  'password', 'password1', 'password12', 'password123', 'p@ssw0rd', 'passw0rd',
  '12345678', '123456789', '1234567890', '01234567', '0123456789', '87654321',
  '98765432', '987654321', '11111111', '22222222', '33333333', '44444444',
  '55555555', '66666666', '77777777', '88888888', '99999999', '00000000',
  '12341234', '123123123', '11223344', '12121212', '78945612', '789456123',
  'qwertyui', 'qwertyuiop', 'qwerty12', 'qwerty123', '1q2w3e4r', '1q2w3e4r5t',
  'asdfghjk', 'asdfghjkl', 'asdf1234', 'zxcvbnm1', 'zxcvbnm123', 'qazwsxed',
  'qwer1234', 'zaq12wsx', '1qaz2wsx', 'q1w2e3r4', 'abcd1234', 'abcdefgh',
  'minecraft', 'minecraft1', 'minecraft123', 'creeper1', 'creeper123', 'enderman',
  'herobrine', 'diamonds', 'diamond1', 'redstone', 'hypixel1', 'craft123',
  'iloveyou', 'iloveyou1', 'iloveyou2', 'lovely12', 'sunshine', 'sunshine1',
  'princess', 'princess1', 'football', 'football1', 'baseball', 'baseball1',
  'basketball', 'soccer12', 'hockey12', 'champion', 'superman', 'superman1',
  'batman12', 'spiderman', 'ironman1', 'deadpool', 'starwars', 'starwars1',
  'pokemon1', 'pikachu1', 'naruto12', 'dragon12', 'dragon123', 'master12',
  'monkey12', 'monkey123', 'shadow12', 'shadow123', 'letmein1', 'letmein123',
  'welcome1', 'welcome123', 'admin123', 'administrator', 'root1234', 'guest123',
  'trustno1', 'whatever', 'nothing1', 'freedom1', 'forever1', 'computer',
  'internet', 'security', 'secret12', 'secret123', 'changeme', 'test1234',
  'testing1', 'pass1234', 'user1234', 'player12', 'verify12', 'michael1',
  'charlie1', 'andrew12', 'matthew1', 'jessica1', 'jennifer', 'michelle',
  'daniel12', 'joshua12', 'ashley12', 'amanda12', 'nicole12', 'stephanie',
  'elizabeth', 'samantha', 'victoria', 'jonathan', 'nicholas', 'benjamin',
  'alexander', 'mustang1', 'corvette', 'mercedes', 'ferrari1', 'porsche1',
  'harley12', 'maverick', 'assassin', 'hunter12', 'ranger12', 'warrior1',
  '65432100', '10203040', '13579246', '24681357', '98761234', '43214321'
]);

const RECOVERY_ALPHABET = '23456789ABCDEFGHJKLMNPQRSTUVWXYZ'; // 32 unambiguous chars
const NONCE_ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789';

// Primary State
const accounts = new Map(); // account.id -> AccountRecord
const usernameToAccountId = new Map(); // lowercase(username) -> account.id
const uuidToAccountId = new Map(); // normalizedUuid -> account.id
const sessions = new Map(); // token_hash -> SessionRecord

const friendships = new Set(); // "accId1:accId2" (sorted)
const pendingRequests = new Set(); // "fromAccId:toAccId"
const blocks = new Set(); // "blockerAccId:blockedAccId"
const groups = new Map(); // groupId -> GroupRecord
let queuedDms = [];
let queuedDmOps = [];

// Live Connections
const activeClients = new Map(); // clientSession.id -> ClientSession
const accountIdToClientId = new Map(); // account.id -> clientSession.id
const usernameToClientId = new Map(); // lowercase(username) -> clientSession.id

// Brute-Force Protection State (In-Memory)
const accountFailedLogins = new Map(); // account.id -> timestamps[]
const accountLockedUntil = new Map(); // account.id -> timestamp
const ipFailedLogins = new Map(); // ip -> timestamps[]
const ipPremiumAttempts = new Map(); // ip -> timestamps[]

// Tracking State (In-Memory)
const pendingTrackRequests = new Set(); // "requester:target"
const activeTrackSessions = new Map(); // "sender->viewer"

// World Hosting & Invites (In-Memory Only - Never written to disk)
const activeHostSessions = new Map(); // sid -> HostSession
const hostAccountToSid = new Map(); // account.id -> sid
const hostUserToSid = new Map(); // lowercase(host) -> sid
const activeInvites = new Map(); // `${sid}:${lowercase(to)}` -> HostInvite
let joinIntents = []; // [{ username, sid, timestamp }]

let saveTimeout = null;

// Helpers
function parseAllowedSuffixes() {
  const raw = process.env.ALLOWED_ADDRESS_SUFFIXES || '.e4mc.link';
  return raw
    .split(',')
    .map((s) => s.trim().toLowerCase())
    .filter(Boolean);
}

function isValidHostAddress(address) {
  if (typeof address !== 'string') return false;
  const trimmed = address.trim();
  if (trimmed.length === 0 || trimmed.length > 100) return false;
  if (trimmed !== trimmed.toLowerCase()) return false;

  const suffixes = parseAllowedSuffixes();
  for (const suf of suffixes) {
    const normSuf = suf.startsWith('.') ? suf : `.${suf}`;
    const escapedSuffix = normSuf.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const regex = new RegExp(`^[a-z0-9-]+(\\.[a-z0-9-]+)*${escapedSuffix}(?::([0-9]{1,5}))?$`);
    const match = regex.exec(trimmed);
    if (match) {
      if (match[2] !== undefined) {
        const port = parseInt(match[2], 10);
        if (port <= 0 || port > 65535) return false;
      }
      return true;
    }
  }
  return false;
}

function isValidUsername(name) {
  return typeof name === 'string' && /^[a-zA-Z0-9_]{3,16}$/.test(name);
}

function normalizeUuid(uuid) {
  if (typeof uuid !== 'string') return null;
  const trimmed = uuid.trim();
  if (/^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$/.test(trimmed)) {
    return trimmed.replace(/-/g, '').toLowerCase();
  }
  if (/^[0-9a-fA-F]{32}$/.test(trimmed)) {
    return trimmed.toLowerCase();
  }
  return null;
}

function validateAvatar(avatar) {
  if (!avatar || typeof avatar !== 'object' || Array.isArray(avatar)) {
    return null;
  }
  if (avatar.kind === 'default') {
    if (typeof avatar.id !== 'string' || !/^[a-z]{1,16}$/.test(avatar.id)) {
      return null;
    }
    return { kind: 'default', id: avatar.id };
  }
  if (avatar.kind === 'pixels') {
    if (
      typeof avatar.data !== 'string' ||
      avatar.data.length > 256 ||
      !/^[A-Za-z0-9+/=]+$/.test(avatar.data)
    ) {
      return null;
    }
    try {
      const buf = Buffer.from(avatar.data, 'base64');
      if (buf.length !== 192 || buf.toString('base64') !== avatar.data) {
        return null;
      }
      return { kind: 'pixels', data: avatar.data };
    } catch {
      return null;
    }
  }
  return null;
}

function isValidReplyTo(replyTo) {
  if (!replyTo || typeof replyTo !== 'object' || Array.isArray(replyTo)) return false;
  if (typeof replyTo.id !== 'string' || replyTo.id.length < 1 || replyTo.id.length > 40) return false;
  if (!isValidUsername(replyTo.from)) return false;
  if (typeof replyTo.snippet !== 'string' || replyTo.snippet.length > 60) return false;
  return true;
}

function hashToken(token, existingSalt) {
  const salt = existingSalt || crypto.randomBytes(16).toString('hex');
  const hash = crypto.createHash('sha256').update(`${salt}:${token}`).digest('hex');
  return `${salt}:${hash}`;
}

function verifyToken(token, storedHash) {
  if (!storedHash || !storedHash.includes(':')) return false;
  const [salt, originalHash] = storedHash.split(':');
  const computedHash = crypto.createHash('sha256').update(`${salt}:${token}`).digest('hex');
  try {
    const a = Buffer.from(computedHash, 'utf8');
    const b = Buffer.from(originalHash, 'utf8');
    if (a.length !== b.length) return false;
    return crypto.timingSafeEqual(a, b);
  } catch {
    return false;
  }
}

// Scrypt password & recovery code hashing (N=16384, r=8, p=1, 16-byte random salt)
function hashPasswordScrypt(secret) {
  const N = 16384;
  const r = 8;
  const p = 1;
  const salt = crypto.randomBytes(16);
  const derivedKey = crypto.scryptSync(secret, salt, 64, { N, r, p });
  return `scrypt$${N}$${r}$${p}$${salt.toString('hex')}$${derivedKey.toString('hex')}`;
}

function verifyPasswordScrypt(secret, stored) {
  if (!stored || typeof stored !== 'string') return false;
  const parts = stored.split('$');
  if (parts.length !== 6 || parts[0] !== 'scrypt') return false;
  const N = parseInt(parts[1], 10);
  const r = parseInt(parts[2], 10);
  const p = parseInt(parts[3], 10);
  const saltHex = parts[4];
  const hashHex = parts[5];
  if (!N || !r || !p || !saltHex || !hashHex) return false;
  try {
    const salt = Buffer.from(saltHex, 'hex');
    const expected = Buffer.from(hashHex, 'hex');
    const derived = crypto.scryptSync(secret, salt, expected.length, { N, r, p });
    if (derived.length !== expected.length) return false;
    return crypto.timingSafeEqual(derived, expected);
  } catch {
    return false;
  }
}

function isStrongPassword(password, username) {
  if (typeof password !== 'string') return false;
  if (password.length < 8 || password.length > 64) return false;
  const lowerPass = password.toLowerCase();
  const lowerUser = username.toLowerCase();
  if (lowerPass === lowerUser) return false;
  if (COMMON_PASSWORDS.has(lowerPass)) return false;
  return true;
}

function generateRecoveryCode() {
  const bytes = crypto.randomBytes(20);
  let raw = '';
  for (let i = 0; i < 20; i++) {
    raw += RECOVERY_ALPHABET[bytes[i] & 31];
  }
  const formatted = `${raw.slice(0, 5)}-${raw.slice(5, 10)}-${raw.slice(10, 15)}-${raw.slice(15, 20)}`;
  return { formatted, normalized: raw };
}

function normalizeRecoveryCode(code) {
  if (typeof code !== 'string') return null;
  const cleaned = code.replace(/[-\s]/g, '').toUpperCase();
  if (cleaned.length !== 20) return null;
  for (let i = 0; i < cleaned.length; i++) {
    if (!RECOVERY_ALPHABET.includes(cleaned[i])) return null;
  }
  return cleaned;
}

function generateChallengeNonce() {
  const bytes = crypto.randomBytes(24);
  let out = '';
  for (let i = 0; i < 24; i++) {
    out += NONCE_ALPHABET[bytes[i] % NONCE_ALPHABET.length];
  }
  return out;
}

function generateSessionToken() {
  const token = crypto.randomBytes(32).toString('base64url');
  const tokenHash = crypto.createHash('sha256').update(token).digest('hex');
  return { token, tokenHash };
}

function hashSessionToken(token) {
  return crypto.createHash('sha256').update(token).digest('hex');
}

function makeFriendKey(u1, u2) {
  return u1.toLowerCase() < u2.toLowerCase()
    ? `${u1.toLowerCase()}:${u2.toLowerCase()}`
    : `${u2.toLowerCase()}:${u1.toLowerCase()}`;
}

function makeAccountPairKey(id1, id2) {
  return id1 < id2 ? `${id1}:${id2}` : `${id2}:${id1}`;
}

async function verifyMojangHasJoined(username, serverId) {
  const url = `https://sessionserver.mojang.com/session/minecraft/hasJoined?username=${encodeURIComponent(
    username
  )}&serverId=${encodeURIComponent(serverId)}`;
  const controller = new AbortController();
  const timeout = setTimeout(() => controller.abort(), 5000);
  try {
    const res = await fetch(url, { signal: controller.signal });
    clearTimeout(timeout);
    if (res.status === 200) {
      const data = await res.json();
      const normId = normalizeUuid(data && data.id);
      if (normId && data && typeof data.name === 'string' && isValidUsername(data.name)) {
        return { ok: true, id: normId, name: data.name };
      }
    }
    return { ok: false };
  } catch {
    clearTimeout(timeout);
    return { ok: false };
  }
}

function generateAccountId() {
  let id = `acc_${crypto.randomBytes(8).toString('hex')}`;
  while (accounts.has(id)) {
    id = `acc_${crypto.randomBytes(8).toString('hex')}`;
  }
  return id;
}

function getAccountByUsername(username) {
  if (typeof username !== 'string') return undefined;
  const id = usernameToAccountId.get(username.toLowerCase());
  if (!id) return undefined;
  return accounts.get(id);
}

function getAccountByUuid(uuid) {
  const norm = normalizeUuid(uuid);
  if (!norm) return undefined;
  const id = uuidToAccountId.get(norm);
  if (!id) return undefined;
  return accounts.get(id);
}

function putAccount(account) {
  const existing = accounts.get(account.id);
  if (existing) {
    usernameToAccountId.delete(existing.username.toLowerCase());
    if (existing.uuid) {
      uuidToAccountId.delete(existing.uuid);
    }
  }
  accounts.set(account.id, account);
  usernameToAccountId.set(account.username.toLowerCase(), account.id);
  if (account.uuid) {
    const norm = normalizeUuid(account.uuid);
    if (norm) {
      account.uuid = norm;
      uuidToAccountId.set(norm, account.id);
    }
  }
}

function resolveAccountIdOrCreateLegacyPlaceholder(identifier) {
  if (accounts.has(identifier)) return identifier;
  const byName = getAccountByUsername(identifier);
  if (byName) return byName.id;
  const acc = {
    id: generateAccountId(),
    username: identifier,
    type: 'legacy',
    uuid: null,
    passwordHash: null,
    recoveryCodeHash: null,
    legacyTokenHash: null,
    created_at: Date.now(),
    last_login_at: null,
  };
  putAccount(acc);
  return acc.id;
}

function saveStorageImmediate() {
  if (saveTimeout) {
    clearTimeout(saveTimeout);
    saveTimeout = null;
  }
  try {
    const now = Date.now();
    const validSessions = Array.from(sessions.values()).filter((s) => s.expires_at > now);
    const data = {
      schemaVersion: 2,
      accounts: Object.fromEntries(accounts.entries()),
      sessions: validSessions,
      friendships: Array.from(friendships),
      pendingRequests: Array.from(pendingRequests),
      blocks: Array.from(blocks),
      groups: Object.fromEntries(groups.entries()),
      queuedDms,
      queuedDmOps,
    };
    const tmp = `${DATA_FILE}.tmp`;
    fs.writeFileSync(tmp, JSON.stringify(data, null, 2), 'utf8');
    fs.renameSync(tmp, DATA_FILE);
  } catch (err) {
    console.error('[Relay] Error saving storage:', err);
  }
}

function saveStorage() {
  if (saveTimeout) clearTimeout(saveTimeout);
  saveTimeout = setTimeout(() => {
    saveStorageImmediate();
  }, 100);
}

function loadStorage() {
  try {
    if (!fs.existsSync(DATA_FILE)) return;
    const raw = fs.readFileSync(DATA_FILE, 'utf8');
    if (!raw.trim()) return;
    const data = JSON.parse(raw);

    const needsMigration = !data.schemaVersion || data.schemaVersion < 2 || (!data.accounts && Boolean(data.users));

    if (needsMigration) {
      // 1. Copy existing database file to a timestamped backup before migrating
      const backupPath = `${DATA_FILE}.backup-${Date.now()}`;
      try {
        fs.copyFileSync(DATA_FILE, backupPath);
        console.log(`[Relay] Created pre-migration database backup at ${backupPath}`);
      } catch (backupErr) {
        console.error('[Relay] Failed to create backup file:', backupErr);
      }

      // 2. Migrate legacy users -> accounts (type: "legacy")
      if (data.users && typeof data.users === 'object') {
        for (const [, u] of Object.entries(data.users)) {
          if (!u || typeof u.username !== 'string') continue;
          const existing = getAccountByUsername(u.username);
          if (!existing) {
            const acc = {
              id: generateAccountId(),
              username: u.username,
              type: 'legacy',
              uuid: null,
              passwordHash: null,
              recoveryCodeHash: null,
              legacyTokenHash: u.tokenHash || null,
              created_at: typeof u.createdAt === 'number' ? u.createdAt : Date.now(),
              last_login_at: null,
              avatar: u.avatar,
              lastProfileTime: u.lastProfileTime,
            };
            putAccount(acc);
          }
        }
      }

      if (data.accounts && typeof data.accounts === 'object') {
        for (const acc of Object.values(data.accounts)) {
          if (acc && acc.id && acc.username) {
            putAccount(acc);
          }
        }
      }

      if (Array.isArray(data.friendships)) {
        for (const entry of data.friendships) {
          if (typeof entry !== 'string' || !entry.includes(':')) continue;
          const [p1, p2] = entry.split(':');
          if (!p1 || !p2) continue;
          const id1 = resolveAccountIdOrCreateLegacyPlaceholder(p1);
          const id2 = resolveAccountIdOrCreateLegacyPlaceholder(p2);
          if (id1 !== id2) {
            friendships.add(makeAccountPairKey(id1, id2));
          }
        }
      }

      if (Array.isArray(data.pendingRequests)) {
        for (const entry of data.pendingRequests) {
          if (typeof entry !== 'string' || !entry.includes(':')) continue;
          const [fromP, toP] = entry.split(':');
          if (!fromP || !toP) continue;
          const fromId = resolveAccountIdOrCreateLegacyPlaceholder(fromP);
          const toId = resolveAccountIdOrCreateLegacyPlaceholder(toP);
          if (fromId !== toId) {
            pendingRequests.add(`${fromId}:${toId}`);
          }
        }
      }

      if (Array.isArray(data.blocks)) {
        for (const entry of data.blocks) {
          if (typeof entry !== 'string' || !entry.includes(':')) continue;
          const [b1, b2] = entry.split(':');
          if (!b1 || !b2) continue;
          const id1 = resolveAccountIdOrCreateLegacyPlaceholder(b1);
          const id2 = resolveAccountIdOrCreateLegacyPlaceholder(b2);
          if (id1 !== id2) {
            blocks.add(`${id1}:${id2}`);
          }
        }
      }

      if (data.groups && typeof data.groups === 'object') {
        for (const [gid, g] of Object.entries(data.groups)) {
          if (!g || typeof g !== 'object') continue;
          const ownerId = resolveAccountIdOrCreateLegacyPlaceholder(g.ownerAccountId || '');
          const memberIds = Array.isArray(g.memberAccountIds)
            ? g.memberAccountIds.map((m) => resolveAccountIdOrCreateLegacyPlaceholder(m))
            : [];
          groups.set(gid, {
            id: g.id || gid,
            name: g.name || gid,
            ownerAccountId: ownerId,
            memberAccountIds: memberIds,
            createdAt: g.createdAt || Date.now(),
          });
        }
      }

      if (Array.isArray(data.queuedDms)) {
        const now = Date.now();
        for (const dm of data.queuedDms) {
          if (!dm || dm.expiresAt <= now) continue;
          const fromId = dm.fromAccountId || resolveAccountIdOrCreateLegacyPlaceholder(dm.from);
          const toId = dm.toAccountId || resolveAccountIdOrCreateLegacyPlaceholder(dm.to);
          const fromAcc = accounts.get(fromId);
          const toAcc = accounts.get(toId);
          queuedDms.push({
            id: dm.id,
            fromAccountId: fromId,
            toAccountId: toId,
            from: fromAcc ? fromAcc.username : dm.from,
            to: toAcc ? toAcc.username : dm.to,
            text: dm.text,
            ts: dm.ts,
            expiresAt: dm.expiresAt,
          });
        }
      }

      saveStorageImmediate();
      console.log(`[Relay] Migrated ${accounts.size} accounts to schema v2.`);
    } else {
      if (data.accounts && typeof data.accounts === 'object') {
        for (const acc of Object.values(data.accounts)) {
          if (acc && acc.id && acc.username) {
            putAccount(acc);
          }
        }
      }
      if (Array.isArray(data.sessions)) {
        const now = Date.now();
        for (const s of data.sessions) {
          if (s && s.token_hash && s.account_id && s.expires_at > now && accounts.has(s.account_id)) {
            sessions.set(s.token_hash, s);
          }
        }
      }
      if (Array.isArray(data.friendships)) {
        for (const f of data.friendships) friendships.add(f);
      }
      if (Array.isArray(data.pendingRequests)) {
        for (const r of data.pendingRequests) pendingRequests.add(r);
      }
      if (Array.isArray(data.blocks)) {
        for (const b of data.blocks) blocks.add(b);
      }
      if (data.groups && typeof data.groups === 'object') {
        for (const [gid, g] of Object.entries(data.groups)) {
          groups.set(gid, g);
        }
      }
      if (Array.isArray(data.queuedDms)) {
        const now = Date.now();
        queuedDms = data.queuedDms.filter((dm) => dm.expiresAt > now);
      }
      if (Array.isArray(data.queuedDmOps)) {
        const now = Date.now();
        queuedDmOps = data.queuedDmOps.filter((op) => op && op.expiresAt > now);
      }
    }
  } catch (err) {
    console.error('[Relay] Error loading storage:', err);
  }
}

function createSessionForAccount(accountId, deviceLabel) {
  const now = Date.now();
  const { token, tokenHash } = generateSessionToken();
  const cleanDevice = (deviceLabel || 'Minecraft').slice(0, 24);
  const record = {
    account_id: accountId,
    token_hash: tokenHash,
    device_label: cleanDevice,
    created_at: now,
    last_used_at: now,
    expires_at: now + SIXTY_DAYS_MS,
  };
  sessions.set(tokenHash, record);

  const accountSessions = [];
  for (const s of sessions.values()) {
    if (s.account_id === accountId) {
      accountSessions.push(s);
    }
  }
  if (accountSessions.length > MAX_SESSIONS_PER_ACCOUNT) {
    accountSessions.sort((a, b) => a.last_used_at - b.last_used_at || a.created_at - b.created_at);
    const toRemoveCount = accountSessions.length - MAX_SESSIONS_PER_ACCOUNT;
    for (let i = 0; i < toRemoveCount; i++) {
      sessions.delete(accountSessions[i].token_hash);
    }
  }

  saveStorage();
  return { token, record };
}

function invalidateSessionsForAccount(accountId, keepTokenHash) {
  const toDelete = [];
  for (const [hash, s] of sessions.entries()) {
    if (s.account_id === accountId && hash !== keepTokenHash) {
      toDelete.push(hash);
    }
  }
  for (const h of toDelete) {
    sessions.delete(h);
  }
  saveStorage();
}

function pruneExpiredSessions() {
  const now = Date.now();
  let changed = false;
  for (const [hash, s] of sessions.entries()) {
    if (now >= s.expires_at) {
      sessions.delete(hash);
      changed = true;
    }
  }
  if (changed) {
    saveStorage();
  }
}

function pruneExpiredQueuedDmOps() {
  const now = Date.now();
  const before = queuedDmOps.length;
  queuedDmOps = queuedDmOps.filter((op) => op && op.expiresAt > now);
  if (queuedDmOps.length !== before) {
    saveStorage();
  }
}

function applyAdminResetFromEnv() {
  const rawTarget = process.env.ADMIN_RESET_USERNAME;
  if (!rawTarget || typeof rawTarget !== 'string' || !rawTarget.trim()) {
    return;
  }
  const targetName = rawTarget.trim();
  const acc = getAccountByUsername(targetName);
  if (!acc) {
    console.log(`[AdminReset] ADMIN_RESET_USERNAME="${targetName}" set, but no matching account was found.`);
    return;
  }
  if (acc.type === 'premium') {
    console.log(`[AdminReset] Account "${acc.username}" is a Mojang-verified premium account (no password to reset).`);
    return;
  }
  const hadCreds = Boolean(acc.passwordHash || acc.recoveryCodeHash || acc.legacyTokenHash || acc.nameReserved);
  acc.passwordHash = null;
  acc.recoveryCodeHash = null;
  acc.legacyTokenHash = null;
  acc.type = 'offline';
  acc.nameReserved = false;
  acc.displacedFromName = null;
  accountFailedLogins.delete(acc.id);
  accountLockedUntil.delete(acc.id);
  invalidateSessionsForAccount(acc.id);
  if (hadCreds) {
    saveStorageImmediate();
  }
  console.log(
    `[AdminReset] Password and sessions cleared for account "${acc.username}" (${acc.id}). Next connection will prompt to register a new password while keeping all friends and data. Remove ADMIN_RESET_USERNAME from Render Environment after reset.`
  );
}

function resolveId(userOrId) {
  if (accounts.has(userOrId)) return userOrId;
  const acc = getAccountByUsername(userOrId);
  return acc ? acc.id : null;
}

function addFriendship(userOrIdA, userOrIdB) {
  const idA = resolveId(userOrIdA);
  const idB = resolveId(userOrIdB);
  if (idA && idB && idA !== idB) {
    friendships.add(makeAccountPairKey(idA, idB));
  } else {
    friendships.add(makeFriendKey(userOrIdA, userOrIdB));
  }
}

function areFriends(userOrIdA, userOrIdB) {
  const idA = resolveId(userOrIdA);
  const idB = resolveId(userOrIdB);
  if (idA && idB && friendships.has(makeAccountPairKey(idA, idB))) {
    return true;
  }
  const accA = idA ? accounts.get(idA) : undefined;
  const accB = idB ? accounts.get(idB) : undefined;
  const nameA = accA ? accA.username : userOrIdA;
  const nameB = accB ? accB.username : userOrIdB;
  return friendships.has(makeFriendKey(nameA, nameB));
}

function getFriendAccountsOf(userOrId) {
  const id = resolveId(userOrId);
  const acc = id ? accounts.get(id) : undefined;
  const lowerName = (acc ? acc.username : userOrId).toLowerCase();
  const seenIds = new Set();
  const result = [];

  for (const key of friendships) {
    const [p1, p2] = key.split(':');
    let friendAcc;
    if (id && (p1 === id || p2 === id)) {
      const otherId = p1 === id ? p2 : p1;
      friendAcc = accounts.get(otherId);
    } else if (p1 === lowerName || p2 === lowerName) {
      const otherName = p1 === lowerName ? p2 : p1;
      friendAcc = getAccountByUsername(otherName);
    }
    if (friendAcc && !seenIds.has(friendAcc.id)) {
      seenIds.add(friendAcc.id);
      result.push(friendAcc);
    }
  }
  return result;
}

function getFriendsOf(usernameOrId) {
  return getFriendAccountsOf(usernameOrId).map((a) => a.username);
}

function getCanonicalUsername(lowerName) {
  const acc = getAccountByUsername(lowerName);
  return acc ? acc.username : lowerName;
}

function getPendingRequestsFor(userOrId) {
  const id = resolveId(userOrId);
  const acc = id ? accounts.get(id) : undefined;
  const lower = (acc ? acc.username : userOrId).toLowerCase();
  const result = [];
  const seen = new Set();

  for (const req of pendingRequests) {
    const [from, to] = req.split(':');
    if ((id && to === id) || to === lower) {
      const fromAcc = accounts.get(from) || getAccountByUsername(from);
      const name = fromAcc ? fromAcc.username : getCanonicalUsername(from);
      if (!seen.has(name.toLowerCase())) {
        seen.add(name.toLowerCase());
        result.push(name);
      }
    }
  }
  return result;
}

function getSessionByAccountId(accountId) {
  const clientId = accountIdToClientId.get(accountId);
  if (!clientId) return undefined;
  return activeClients.get(clientId);
}

function getSessionByUsername(username) {
  const acc = getAccountByUsername(username);
  if (acc) {
    const byAcc = getSessionByAccountId(acc.id);
    if (byAcc) return byAcc;
  }
  const clientId = usernameToClientId.get(username.toLowerCase());
  if (!clientId) return undefined;
  return activeClients.get(clientId);
}

function sendToUser(usernameOrAccountId, msgObj) {
  const session = getSessionByAccountId(usernameOrAccountId) || getSessionByUsername(usernameOrAccountId);
  if (session) {
    session.send(JSON.stringify(msgObj));
    return true;
  }
  return false;
}

function renameAccount(account, newUsername) {
  const oldUsername = account.username;
  const oldLower = oldUsername.toLowerCase();
  const newLower = newUsername.toLowerCase();

  usernameToAccountId.delete(oldLower);
  account.username = newUsername;
  usernameToAccountId.set(newLower, account.id);

  const clientId = accountIdToClientId.get(account.id);
  if (clientId) {
    usernameToClientId.delete(oldLower);
    usernameToClientId.set(newLower, clientId);
    const liveSession = activeClients.get(clientId);
    if (liveSession) {
      liveSession.username = newUsername;
    }
  }

  const sid = hostAccountToSid.get(account.id) || hostUserToSid.get(oldLower);
  if (sid) {
    hostUserToSid.delete(oldLower);
    hostUserToSid.set(newLower, sid);
    const hostSession = activeHostSessions.get(sid);
    if (hostSession) {
      hostSession.host = newUsername;
    }
  }

  for (const dm of queuedDms) {
    if (dm.fromAccountId === account.id) dm.from = newUsername;
    if (dm.toAccountId === account.id) dm.to = newUsername;
  }

  saveStorage();

  if (oldUsername !== newUsername) {
    const friends = getFriendAccountsOf(account.id);
    const msg = JSON.stringify({
      type: 'friend_renamed',
      old: oldUsername,
      new: newUsername,
    });
    for (const fAcc of friends) {
      const fSession = getSessionByAccountId(fAcc.id);
      if (fSession) {
        fSession.send(msg);
      }
    }
  }
}

function displaceAccountWithSuffix(account) {
  const baseName = account.username;
  let suffix = 2;
  let candidate = `${baseName}_${suffix}`;
  while (usernameToAccountId.has(candidate.toLowerCase())) {
    suffix++;
    candidate = `${baseName}_${suffix}`;
  }

  account.nameReserved = true;
  account.displacedFromName = baseName;
  renameAccount(account, candidate);
  return candidate;
}

function broadcastFriendUpdate(fromUsername, online, server) {
  const acc = getAccountByUsername(fromUsername);
  const friends = getFriendAccountsOf(acc ? acc.id : fromUsername);
  const updateObj = {
    type: 'friend_update',
    username: acc ? acc.username : fromUsername,
    online,
    server,
    verified: Boolean(acc && acc.type === 'premium'),
  };
  if (acc && acc.avatar) {
    updateObj.avatar = acc.avatar;
  }
  const updateMsg = JSON.stringify(updateObj);

  for (const fAcc of friends) {
    const fSession = getSessionByAccountId(fAcc.id) || getSessionByUsername(fAcc.username);
    if (fSession) {
      fSession.send(updateMsg);
    }
  }
}

function endTrackingSessionsForUser(username) {
  const acc = getAccountByUsername(username);
  const accId = acc ? acc.id : '';
  const lower = username.toLowerCase();
  const toDelete = [];

  for (const [key, session] of activeTrackSessions.entries()) {
    const senderAcc = accounts.get(session.senderAccountId);
    const viewerAcc = accounts.get(session.viewerAccountId);
    const senderName = senderAcc ? senderAcc.username : session.sender;
    const viewerName = viewerAcc ? viewerAcc.username : session.viewer;

    if ((accId && session.senderAccountId === accId) || senderName.toLowerCase() === lower) {
      sendToUser(session.viewerAccountId || viewerName, { type: 'track_stopped', by: senderName });
      toDelete.push(key);
    } else if ((accId && session.viewerAccountId === accId) || viewerName.toLowerCase() === lower) {
      sendToUser(session.senderAccountId || senderName, { type: 'track_stopped', by: viewerName });
      toDelete.push(key);
    }
  }

  for (const k of toDelete) {
    activeTrackSessions.delete(k);
  }

  const pendingToDelete = [];
  for (const req of pendingTrackRequests) {
    const [u1, u2] = req.split(':');
    if (u1 === accId || u2 === accId || u1 === lower || u2 === lower) {
      pendingToDelete.push(req);
    }
  }
  for (const p of pendingToDelete) {
    pendingTrackRequests.delete(p);
  }
}

function endTrackingBetween(stopper, other) {
  const lowerStopper = stopper.toLowerCase();
  const lowerOther = other.toLowerCase();
  const stopperAcc = getAccountByUsername(stopper);
  const otherAcc = getAccountByUsername(other);

  activeTrackSessions.delete(`${lowerStopper}->${lowerOther}`);
  activeTrackSessions.delete(`${lowerOther}->${lowerStopper}`);
  if (stopperAcc && otherAcc) {
    activeTrackSessions.delete(`${stopperAcc.id}->${otherAcc.id}`);
    activeTrackSessions.delete(`${otherAcc.id}->${stopperAcc.id}`);
    pendingTrackRequests.delete(`${stopperAcc.id}:${otherAcc.id}`);
    pendingTrackRequests.delete(`${otherAcc.id}:${stopperAcc.id}`);
  }

  pendingTrackRequests.delete(`${lowerStopper}:${lowerOther}`);
  pendingTrackRequests.delete(`${lowerOther}:${lowerStopper}`);

  sendToUser(other, { type: 'track_stopped', by: stopper });
}

function pruneExpiredTrackSessions() {
  const now = Date.now();
  const toDelete = [];

  for (const [key, session] of activeTrackSessions.entries()) {
    if (now - session.lastPosTime > TRACK_INACTIVITY_TIMEOUT_MS) {
      const senderAcc = accounts.get(session.senderAccountId);
      const senderName = senderAcc ? senderAcc.username : session.sender;
      sendToUser(session.viewerAccountId || session.viewer, { type: 'track_stopped', by: senderName });
      toDelete.push(key);
    }
  }

  for (const k of toDelete) {
    activeTrackSessions.delete(k);
  }
}

// World Hosting Helpers
function getHostingInfo(session) {
  return {
    sid: session.sid,
    world: session.world,
    mcVersion: session.mcVersion,
    players: session.players,
    maxPlayers: session.maxPlayers,
    names: [...session.names],
    visibility: session.visibility,
    onlineMode: session.onlineMode,
  };
}

function canUserSeeHosting(hostName, viewerName) {
  if (hostName.toLowerCase() === viewerName.toLowerCase()) return true;
  const hostAcc = getAccountByUsername(hostName);
  const viewerAcc = getAccountByUsername(viewerName);
  const sid = (hostAcc && hostAccountToSid.get(hostAcc.id)) || hostUserToSid.get(hostName.toLowerCase());
  if (!sid) return false;
  const session = activeHostSessions.get(sid);
  if (!session) return false;
  if (!areFriends(hostName, viewerName)) return false;

  if (session.visibility === 'ask') {
    return true;
  }
  if (session.visibility === 'invite') {
    const viewerKey = viewerAcc ? `${session.sid}:${viewerAcc.id}` : `${session.sid}:${viewerName.toLowerCase()}`;
    return (
      activeInvites.has(viewerKey) ||
      activeInvites.has(`${session.sid}:${viewerName.toLowerCase()}`)
    );
  }
  return false;
}

function broadcastHostingUpdate(hostName, hosting) {
  const friends = getFriendsOf(hostName);
  for (const friendName of friends) {
    const session = getSessionByUsername(friendName);
    if (session) {
      if (!hosting) {
        session.send(JSON.stringify({ type: 'hosting_update', username: hostName, hosting: null }));
      } else if (canUserSeeHosting(hostName, friendName)) {
        session.send(JSON.stringify({ type: 'hosting_update', username: hostName, hosting }));
      }
    }
  }
}

function stopHostSession(hostName, reason) {
  const lower = hostName.toLowerCase();
  const hostAcc = getAccountByUsername(hostName);
  const sid = (hostAcc && hostAccountToSid.get(hostAcc.id)) || hostUserToSid.get(lower);
  if (!sid) return;
  const session = activeHostSessions.get(sid);

  const toRemove = [];
  for (const [key, invite] of activeInvites.entries()) {
    if (invite.sid === sid) {
      toRemove.push(key);
      const toAcc = accounts.get(invite.toAccountId);
      const toTarget = toAcc ? toAcc.username : invite.to;
      sendToUser(toTarget, {
        type: 'invite_cancelled',
        sid,
        from: session ? session.host : hostName,
        reason,
      });
      if (session && session.visibility === 'invite') {
        sendToUser(toTarget, {
          type: 'hosting_update',
          username: hostName,
          hosting: null,
        });
      }
    }
  }
  for (const k of toRemove) {
    activeInvites.delete(k);
  }

  activeHostSessions.delete(sid);
  hostUserToSid.delete(lower);
  if (hostAcc) hostAccountToSid.delete(hostAcc.id);
  if (session && session.hostAccountId) hostAccountToSid.delete(session.hostAccountId);

  const friends = getFriendsOf(hostName);
  for (const f of friends) {
    sendToUser(f, { type: 'hosting_update', username: hostName, hosting: null });
  }
}

function pruneExpiredInvites() {
  const now = Date.now();
  const toRemove = [];
  for (const [key, invite] of activeInvites.entries()) {
    if (now >= invite.expires) {
      toRemove.push(key);
      const toAcc = accounts.get(invite.toAccountId);
      const fromAcc = accounts.get(invite.fromAccountId);
      const toName = toAcc ? toAcc.username : invite.to;
      const fromName = fromAcc ? fromAcc.username : invite.from;
      sendToUser(toName, {
        type: 'invite_cancelled',
        sid: invite.sid,
        from: fromName,
        reason: 'expired',
      });
      const session = activeHostSessions.get(invite.sid);
      if (session && session.visibility === 'invite') {
        sendToUser(toName, {
          type: 'hosting_update',
          username: fromName,
          hosting: null,
        });
      }
    }
  }
  for (const k of toRemove) {
    activeInvites.delete(k);
  }
}

function pruneExpiredIntents() {
  const now = Date.now();
  joinIntents = joinIntents.filter((i) => now - i.timestamp <= JOIN_INTENT_TTL_MS);
}

function checkDmRateLimit(session) {
  const now = Date.now();
  session.dmTimestamps = session.dmTimestamps.filter((t) => now - t < RATE_LIMIT_WINDOW_MS);
  if (session.dmTimestamps.length >= RATE_LIMIT_COUNT) return false;
  session.dmTimestamps.push(now);
  return true;
}

// Brute-Force Protection Helpers
function checkIpLoginLock(ip) {
  const now = Date.now();
  const list = (ipFailedLogins.get(ip) || []).filter((t) => now - t < IP_LOGIN_WINDOW_MS);
  ipFailedLogins.set(ip, list);
  if (list.length >= IP_MAX_FAILED_LOGINS) {
    const oldest = list[0];
    const retryAfter = Math.max(1, Math.ceil((oldest + IP_LOGIN_WINDOW_MS - now) / 1000));
    return { locked: true, retryAfter };
  }
  return { locked: false, retryAfter: 0 };
}

function checkAccountLock(accountId) {
  const now = Date.now();
  const lockedUntil = accountLockedUntil.get(accountId);
  if (lockedUntil && lockedUntil > now) {
    const retryAfter = Math.max(1, Math.ceil((lockedUntil - now) / 1000));
    return { locked: true, retryAfter };
  }
  if (lockedUntil && lockedUntil <= now) {
    accountLockedUntil.delete(accountId);
  }
  return { locked: false, retryAfter: 0 };
}

function recordFailedLogin(ip, accountId) {
  const now = Date.now();
  const ipList = (ipFailedLogins.get(ip) || []).filter((t) => now - t < IP_LOGIN_WINDOW_MS);
  ipList.push(now);
  ipFailedLogins.set(ip, ipList);

  if (accountId) {
    const accList = (accountFailedLogins.get(accountId) || []).filter((t) => now - t < ACCOUNT_LOCK_WINDOW_MS);
    accList.push(now);
    accountFailedLogins.set(accountId, accList);
    if (accList.length >= ACCOUNT_MAX_FAILED_LOGINS) {
      const until = now + ACCOUNT_LOCK_DURATION_MS;
      accountLockedUntil.set(accountId, until);
      return { newlyLocked: true, retryAfter: Math.ceil(ACCOUNT_LOCK_DURATION_MS / 1000) };
    }
  }
  return { newlyLocked: false, retryAfter: 0 };
}

function clearAccountFailedLogins(accountId) {
  accountFailedLogins.delete(accountId);
  accountLockedUntil.delete(accountId);
}

function checkAndRecordIpPremiumAttempt(ip) {
  const now = Date.now();
  const list = (ipPremiumAttempts.get(ip) || []).filter((t) => now - t < IP_PREMIUM_WINDOW_MS);
  if (list.length >= IP_MAX_PREMIUM_ATTEMPTS) {
    const oldest = list[0];
    const retryAfter = Math.max(1, Math.ceil((oldest + IP_PREMIUM_WINDOW_MS - now) / 1000));
    ipPremiumAttempts.set(ip, list);
    return { allowed: false, retryAfter };
  }
  list.push(now);
  ipPremiumAttempts.set(ip, list);
  return { allowed: true, retryAfter: 0 };
}

function sendDelayedAuthResult(session, payload) {
  const json = JSON.stringify(payload);
  setTimeout(() => {
    session.send(json);
  }, WRONG_PASSWORD_DELAY_MS);
}

function sendAuthRequiredForName(session, username) {
  const existing = getAccountByUsername(username);
  if (!existing || (existing.type === 'offline' && !existing.passwordHash)) {
    session.send(
      JSON.stringify({
        type: 'auth_required',
        mode: 'register',
        message: 'Create a password to register this username.',
      })
    );
    return;
  }

  if (existing.type === 'premium') {
    session.send(
      JSON.stringify({
        type: 'auth_required',
        mode: 'premium_reserved',
        message: 'This username belongs to a verified premium Minecraft account.',
      })
    );
    return;
  }

  if (existing.passwordHash) {
    session.send(
      JSON.stringify({
        type: 'auth_required',
        mode: 'login',
        message: 'Enter your password to sign in.',
      })
    );
    return;
  }

  session.send(
    JSON.stringify({
      type: 'auth_required',
      mode: 'legacy_unclaimed',
      message: 'Open Offline Friends on the device you first used this account on and set a password there.',
    })
  );
}

function completeAuthentication(session, account, sessionTokenHash) {
  const now = Date.now();
  account.last_login_at = now;
  saveStorage();

  const lowerName = account.username.toLowerCase();

  // One live connection per account: replace old connection and send error {code:"replaced"}
  const prevClientId = accountIdToClientId.get(account.id) || usernameToClientId.get(lowerName);
  if (prevClientId && prevClientId !== session.id) {
    const prevSession = activeClients.get(prevClientId);
    accountIdToClientId.delete(account.id);
    usernameToClientId.delete(lowerName);
    if (prevSession) {
      prevSession.accountId = null;
      prevSession.username = null;
      prevSession.send(
        JSON.stringify({
          type: 'error',
          code: 'replaced',
          message: 'You signed in from another location.',
        })
      );
      prevSession.close();
    }
  }

  session.accountId = account.id;
  session.username = account.username;
  session.sessionTokenHash = sessionTokenHash || null;
  session.invisible = Boolean(session.pendingInvisible);
  session.server = session.pendingServer ?? null;
  session.pendingChallenge = null;

  accountIdToClientId.set(account.id, session.id);
  usernameToClientId.set(lowerName, session.id);

  const friendsList = [];
  const friendAccounts = getFriendAccountsOf(account.id);
  for (const fAcc of friendAccounts) {
    const fSession = getSessionByAccountId(fAcc.id) || getSessionByUsername(fAcc.username);
    const isOnline = Boolean(fSession && !fSession.invisible);
    const item = {
      username: fAcc.username,
      online: isOnline,
      server: isOnline ? fSession.server : null,
      verified: fAcc.type === 'premium',
    };
    if (fAcc.avatar) {
      item.avatar = fAcc.avatar;
    }
    const fSid = hostAccountToSid.get(fAcc.id) || hostUserToSid.get(fAcc.username.toLowerCase());
    if (fSid) {
      const fHostSession = activeHostSessions.get(fSid);
      if (fHostSession && canUserSeeHosting(fAcc.username, account.username)) {
        item.hosting = getHostingInfo(fHostSession);
      }
    }
    friendsList.push(item);
  }

  const pendingIn = getPendingRequestsFor(account.id);

  queuedDms = queuedDms.filter((dm) => dm.expiresAt > now);
  const queuedForUser = [];
  const remainingDms = [];

  for (const dm of queuedDms) {
    const matchesAccount =
      (dm.toAccountId && dm.toAccountId === account.id) ||
      (!dm.toAccountId && dm.to.toLowerCase() === lowerName);
    if (matchesAccount) {
      const fromAcc = dm.fromAccountId ? accounts.get(dm.fromAccountId) : getAccountByUsername(dm.from);
      queuedForUser.push({
        id: dm.id,
        from: fromAcc ? fromAcc.username : dm.from,
        text: dm.text,
        ts: dm.ts,
        ...(dm.replyTo !== undefined ? { replyTo: dm.replyTo } : {}),
      });
    } else {
      remainingDms.push(dm);
    }
  }
  if (queuedForUser.length > 0) {
    queuedDms = remainingDms;
    saveStorage();
  }

  pruneExpiredInvites();
  const validInvitesForUser = [];
  for (const invite of activeInvites.values()) {
    const isRecipient = invite.toAccountId === account.id || invite.to.toLowerCase() === lowerName;
    if (isRecipient && now < invite.expires) {
      const fromAcc = accounts.get(invite.fromAccountId);
      const fromName = fromAcc ? fromAcc.username : invite.from;
      const currentSid = (fromAcc && hostAccountToSid.get(fromAcc.id)) || hostUserToSid.get(fromName.toLowerCase());
      if (currentSid === invite.sid) {
        validInvitesForUser.push({
          sid: invite.sid,
          from: fromName,
          world: invite.world,
          address: invite.address,
          mcVersion: invite.mcVersion,
          players: invite.players,
          maxPlayers: invite.maxPlayers,
          onlineMode: invite.onlineMode,
          expires: invite.expires,
        });
      }
    }
  }

  const welcomeMsg = {
    type: 'welcome',
    account: {
      type: account.type,
      username: account.username,
      hasPassword: Boolean(account.passwordHash),
      legacy: account.type === 'legacy',
    },
    friends: friendsList,
    pending_in: pendingIn,
    queued_dms: queuedForUser,
  };
  if (validInvitesForUser.length > 0) {
    welcomeMsg.invites = validInvitesForUser;
  }

  session.send(JSON.stringify(welcomeMsg));

  queuedDmOps = queuedDmOps.filter((op) => op && op.expiresAt > now);
  const opsForUser = [];
  const remainingOps = [];
  for (const op of queuedDmOps) {
    const matchesOpAccount = op.toAccountId === account.id || op.toAccountId === lowerName;
    if (matchesOpAccount) {
      opsForUser.push(op);
    } else {
      remainingOps.push(op);
    }
  }
  if (opsForUser.length > 0) {
    queuedDmOps = remainingOps;
    saveStorage();
    const hasEditCap = Boolean(session.caps && session.caps.has('edit'));
    for (const op of opsForUser) {
      const fromAcc = accounts.get(op.fromAccountId);
      const fromName = fromAcc ? fromAcc.username : op.fromAccountId;
      if (hasEditCap) {
        if (op.kind === 'edit') {
          session.send(
            JSON.stringify({
              type: 'dm_edit_in',
              id: op.id,
              from: fromName,
              text: op.text,
              ts: op.ts,
            })
          );
        } else if (op.kind === 'delete') {
          session.send(
            JSON.stringify({
              type: 'dm_delete_in',
              id: op.id,
              from: fromName,
            })
          );
        }
      } else {
        const senderSession = getSessionByAccountId(op.fromAccountId);
        if (senderSession) {
          senderSession.send(
            JSON.stringify({
              type: op.kind === 'delete' ? 'dm_delete_ack' : 'dm_edit_ack',
              id: op.id,
              status: 'unsupported',
            })
          );
        }
      }
    }
  }

  if (!session.invisible) {
    broadcastFriendUpdate(account.username, true, session.server);
  }
}

function handleMessage(session, rawText) {
  session.lastActive = Date.now();

  if (rawText.length > 16384) {
    session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Message exceeds 16KB limit' }));
    return;
  }

  let msg;
  try {
    msg = JSON.parse(rawText);
  } catch {
    session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Malformed JSON' }));
    return;
  }

  if (!msg || typeof msg !== 'object' || Array.isArray(msg) || typeof msg.type !== 'string') {
    session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid message format' }));
    return;
  }

  const type = msg.type;

  if (type === 'ping') {
    session.send(JSON.stringify({ type: 'pong' }));
    return;
  }

  if (type === 'hello') {
    if (msg.protocol !== 1) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Expected protocol 1' }));
      return;
    }
    if (!isValidUsername(msg.username)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Username must be 3-16 chars [a-zA-Z0-9_]' }));
      return;
    }
    if (msg.device !== undefined && msg.device !== null) {
      if (typeof msg.device !== 'string' || msg.device.length > 24) {
        session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'device label max 24 chars' }));
        return;
      }
    }
    let normalizedUuid = null;
    if (msg.uuid !== undefined && msg.uuid !== null) {
      normalizedUuid = normalizeUuid(msg.uuid);
      if (!normalizedUuid) {
        session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid UUID format' }));
        return;
      }
    }
    if (msg.premium !== undefined && typeof msg.premium !== 'boolean') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'premium must be a boolean' }));
      return;
    }
    if (msg.session !== undefined && msg.session !== null && typeof msg.session !== 'string') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'session must be a string or null' }));
      return;
    }
    if (msg.token !== undefined && msg.token !== null && typeof msg.token !== 'string') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'token must be a string or null' }));
      return;
    }

    const canonicalName = msg.username.trim();
    const lowerName = canonicalName.toLowerCase();
    const premium = Boolean(msg.premium);
    const rawSession = typeof msg.session === 'string' && msg.session.trim().length > 0 ? msg.session.trim() : null;
    const rawLegacyToken = typeof msg.token === 'string' && msg.token.trim().length > 0 ? msg.token.trim() : null;
    const deviceLabel = typeof msg.device === 'string' && msg.device.trim().length > 0 ? msg.device.trim() : 'Minecraft';
    const invisible = Boolean(msg.invisible);
    const serverVal = typeof msg.server === 'string' ? msg.server.slice(0, 128) : null;

    session.helloReceived = true;
    session.pendingUsername = canonicalName;
    session.pendingUuid = normalizedUuid;
    session.pendingDevice = deviceLabel;
    session.pendingInvisible = invisible;
    session.pendingServer = serverVal;
    session.pendingChallenge = null;
    const parsedCaps = new Set();
    if (Array.isArray(msg.caps)) {
      const capLimit = Math.min(msg.caps.length, 8);
      for (let i = 0; i < capLimit; i++) {
        const c = msg.caps[i];
        if (c === 'reply' || c === 'edit') {
          parsedCaps.add(c);
        }
      }
    }
    session.caps = parsedCaps;

    // 2. If "session" is valid for that account: authenticated (sliding expiry)
    if (rawSession) {
      pruneExpiredSessions();
      const sHash = hashSessionToken(rawSession);
      const sRecord = sessions.get(sHash);
      const now = Date.now();
      if (sRecord && sRecord.expires_at > now) {
        const sAcc = accounts.get(sRecord.account_id);
        if (sAcc) {
          if (sAcc.nameReserved) {
            session.send(
              JSON.stringify({
                type: 'auth_result',
                ok: false,
                code: 'name_reserved',
                message: 'This name now belongs to a verified Minecraft account. Choose another Minecraft username.',
              })
            );
            return;
          }
          if (sAcc.username.toLowerCase() === lowerName) {
            sRecord.last_used_at = now;
            sRecord.expires_at = now + SIXTY_DAYS_MS;
            completeAuthentication(session, sAcc, sHash);
            return;
          }
        }
      }
    }

    // 3. Else if premium=true and uuid is given: send auth_challenge
    if (premium && normalizedUuid) {
      const nonce = generateChallengeNonce();
      session.pendingChallenge = {
        nonce,
        username: canonicalName,
        uuid: normalizedUuid,
        expiresAt: Date.now() + CHALLENGE_TTL_MS,
      };
      session.send(JSON.stringify({ type: 'auth_challenge', nonce }));
      return;
    }

    // 4. Else if a legacy "token" matches a legacy account and LEGACY_TOKEN_AUTH is not "off" (default on)
    const legacyAuthEnabled = (process.env.LEGACY_TOKEN_AUTH || 'on').toLowerCase() !== 'off';
    const existingByName = getAccountByUsername(canonicalName);
    if (
      legacyAuthEnabled &&
      rawLegacyToken &&
      existingByName &&
      existingByName.type === 'legacy' &&
      !existingByName.passwordHash &&
      existingByName.legacyTokenHash
    ) {
      if (verifyToken(rawLegacyToken, existingByName.legacyTokenHash)) {
        completeAuthentication(session, existingByName, null);
        return;
      }
    }

    // 5. Else look up name and send auth_required
    sendAuthRequiredForName(session, canonicalName);
    return;
  }

  if (type === 'auth_premium') {
    if (!session.helloReceived || !session.pendingUsername) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'You must send hello first' }));
      return;
    }

    const nonce = typeof msg.nonce === 'string' ? msg.nonce : '';
    const challenge = session.pendingChallenge;
    session.pendingChallenge = null;

    const ip = session.ip || '127.0.0.1';
    const rateCheck = checkAndRecordIpPremiumAttempt(ip);
    if (!rateCheck.allowed) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Too many premium verification attempts from this IP. Please wait.',
          retryAfter: rateCheck.retryAfter,
        })
      );
      return;
    }

    if (!challenge || !nonce || challenge.nonce !== nonce || Date.now() > challenge.expiresAt) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'premium_failed',
          message: 'Invalid or expired auth_challenge nonce.',
        })
      );
      sendAuthRequiredForName(session, session.pendingUsername);
      return;
    }

    verifyMojangHasJoined(challenge.username, challenge.nonce).then((verifyRes) => {
      const normReturnedId = normalizeUuid(verifyRes.id);
      if (!verifyRes.ok || !normReturnedId || normReturnedId !== challenge.uuid || !verifyRes.name) {
        session.send(
          JSON.stringify({
            type: 'auth_result',
            ok: false,
            code: 'premium_failed',
            message: 'Could not verify premium Minecraft session with Mojang.',
          })
        );
        sendAuthRequiredForName(session, session.pendingUsername);
        return;
      }

      const verifiedName = verifyRes.name;
      const verifiedUuid = normReturnedId;

      let account = getAccountByUuid(verifiedUuid);
      if (account) {
        if (account.username.toLowerCase() !== verifiedName.toLowerCase()) {
          const conflictAcc = getAccountByUsername(verifiedName);
          if (conflictAcc && conflictAcc.id !== account.id) {
            displaceAccountWithSuffix(conflictAcc);
          }
          renameAccount(account, verifiedName);
        } else if (account.username !== verifiedName) {
          renameAccount(account, verifiedName);
        }
      } else {
        const byName = getAccountByUsername(verifiedName);
        if (byName) {
          if (byName.type === 'legacy' && !byName.passwordHash) {
            const oldName = byName.username;
            byName.type = 'premium';
            byName.uuid = verifiedUuid;
            byName.legacyTokenHash = null;
            putAccount(byName);
            if (oldName !== verifiedName) {
              renameAccount(byName, verifiedName);
            }
            account = byName;
          } else {
            displaceAccountWithSuffix(byName);
            account = {
              id: generateAccountId(),
              username: verifiedName,
              type: 'premium',
              uuid: verifiedUuid,
              passwordHash: null,
              recoveryCodeHash: null,
              legacyTokenHash: null,
              created_at: Date.now(),
              last_login_at: Date.now(),
            };
            putAccount(account);
          }
        } else {
          account = {
            id: generateAccountId(),
            username: verifiedName,
            type: 'premium',
            uuid: verifiedUuid,
            passwordHash: null,
            recoveryCodeHash: null,
            legacyTokenHash: null,
            created_at: Date.now(),
            last_login_at: Date.now(),
          };
          putAccount(account);
        }
      }

      const { token: sessionToken, record: sessionRecord } = createSessionForAccount(
        account.id,
        session.pendingDevice || 'Minecraft'
      );

      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: true,
          session: sessionToken,
        })
      );

      completeAuthentication(session, account, sessionRecord.token_hash);
    });
    return;
  }

  if (type === 'auth_register') {
    if (!session.helloReceived || !session.pendingUsername) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'You must send hello first' }));
      return;
    }

    const username = session.pendingUsername;
    const existing = getAccountByUsername(username);
    if (existing && !(existing.type === 'offline' && !existing.passwordHash)) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'invalid',
          message: 'Username is already registered.',
        })
      );
      return;
    }

    const password = msg.password;
    if (!isStrongPassword(password, username)) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'weak_password',
          message: 'Password must be 8-64 characters, not equal to your username, and not a common password.',
        })
      );
      return;
    }

    const passwordHash = hashPasswordScrypt(password);
    const { formatted: recoveryCode, normalized: normRecovery } = generateRecoveryCode();
    const recoveryCodeHash = hashPasswordScrypt(normRecovery);
    const now = Date.now();

    let account;
    if (existing) {
      existing.passwordHash = passwordHash;
      existing.recoveryCodeHash = recoveryCodeHash;
      existing.type = 'offline';
      existing.nameReserved = false;
      existing.displacedFromName = null;
      existing.last_login_at = now;
      putAccount(existing);
      account = existing;
    } else {
      account = {
        id: generateAccountId(),
        username,
        type: 'offline',
        uuid: null,
        passwordHash,
        recoveryCodeHash,
        legacyTokenHash: null,
        created_at: now,
        last_login_at: now,
      };
      putAccount(account);
    }

    const { token: sessionToken, record: sessionRecord } = createSessionForAccount(
      account.id,
      session.pendingDevice || 'Minecraft'
    );

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        session: sessionToken,
        recoveryCode,
      })
    );

    completeAuthentication(session, account, sessionRecord.token_hash);
    return;
  }

  if (type === 'auth_login') {
    if (!session.helloReceived || !session.pendingUsername) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'You must send hello first' }));
      return;
    }

    const ip = session.ip || '127.0.0.1';
    const ipLock = checkIpLoginLock(ip);
    if (ipLock.locked) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Too many failed login attempts from this IP address.',
          retryAfter: ipLock.retryAfter,
        })
      );
      return;
    }

    const username = session.pendingUsername;
    let account = getAccountByUsername(username);

    if (account && account.type === 'premium') {
      for (const candidate of accounts.values()) {
        if (
          candidate.nameReserved &&
          candidate.displacedFromName &&
          candidate.displacedFromName.toLowerCase() === username.toLowerCase()
        ) {
          account = candidate;
          break;
        }
      }
    }

    if (!account) {
      recordFailedLogin(ip);
      sendDelayedAuthResult(session, {
        type: 'auth_result',
        ok: false,
        code: 'wrong_password',
        message: 'Invalid username or password.',
      });
      return;
    }

    const accLock = checkAccountLock(account.id);
    if (accLock.locked) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account temporarily locked due to repeated failed login attempts.',
          retryAfter: accLock.retryAfter,
        })
      );
      return;
    }

    if (account.nameReserved) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'name_reserved',
          message: 'This name now belongs to a verified Minecraft account. Choose another Minecraft username.',
        })
      );
      return;
    }

    const password = msg.password;
    if (typeof password !== 'string' || !account.passwordHash || !verifyPasswordScrypt(password, account.passwordHash)) {
      const failStatus = recordFailedLogin(ip, account.id);
      if (failStatus.newlyLocked) {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account locked for 15 minutes due to 5 failed login attempts.',
          retryAfter: failStatus.retryAfter,
        });
      } else {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'wrong_password',
          message: 'Incorrect password.',
        });
      }
      return;
    }

    clearAccountFailedLogins(account.id);

    const { token: sessionToken, record: sessionRecord } = createSessionForAccount(
      account.id,
      session.pendingDevice || 'Minecraft'
    );

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        session: sessionToken,
      })
    );

    completeAuthentication(session, account, sessionRecord.token_hash);
    return;
  }

  if (type === 'auth_recover') {
    if (!session.helloReceived || !session.pendingUsername) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'You must send hello first' }));
      return;
    }

    const ip = session.ip || '127.0.0.1';
    const ipLock = checkIpLoginLock(ip);
    if (ipLock.locked) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Too many failed attempts from this IP address.',
          retryAfter: ipLock.retryAfter,
        })
      );
      return;
    }

    const username = session.pendingUsername;
    const account = getAccountByUsername(username);
    if (!account || !account.recoveryCodeHash) {
      recordFailedLogin(ip);
      sendDelayedAuthResult(session, {
        type: 'auth_result',
        ok: false,
        code: 'invalid',
        message: 'Invalid recovery code or account.',
      });
      return;
    }

    const accLock = checkAccountLock(account.id);
    if (accLock.locked) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account is temporarily locked.',
          retryAfter: accLock.retryAfter,
        })
      );
      return;
    }

    const normCode = normalizeRecoveryCode(msg.recoveryCode);
    if (!normCode || !verifyPasswordScrypt(normCode, account.recoveryCodeHash)) {
      const failStatus = recordFailedLogin(ip, account.id);
      if (failStatus.newlyLocked) {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account locked for 15 minutes due to 5 failed attempts.',
          retryAfter: failStatus.retryAfter,
        });
      } else {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'invalid',
          message: 'Invalid recovery code.',
        });
      }
      return;
    }

    const newPassword = msg.newPassword;
    if (!isStrongPassword(newPassword, account.username)) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'weak_password',
          message: 'Password must be 8-64 characters, not equal to your username, and not a common password.',
        })
      );
      return;
    }

    clearAccountFailedLogins(account.id);
    account.passwordHash = hashPasswordScrypt(newPassword);
    const { formatted: newRecoveryCode, normalized: newNormRecovery } = generateRecoveryCode();
    account.recoveryCodeHash = hashPasswordScrypt(newNormRecovery);
    account.type = 'offline';

    invalidateSessionsForAccount(account.id);

    const { token: sessionToken, record: sessionRecord } = createSessionForAccount(
      account.id,
      session.pendingDevice || 'Minecraft'
    );

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        session: sessionToken,
        recoveryCode: newRecoveryCode,
      })
    );

    completeAuthentication(session, account, sessionRecord.token_hash);
    return;
  }

  // Before authentication, accept only: hello, auth_premium, auth_register, auth_login, auth_recover, ping.
  // Everything else gets error {code:"invalid", message:"You must sign in first"}.
  if (!session.username || !session.accountId) {
    session.send(
      JSON.stringify({
        type: 'error',
        code: 'invalid',
        message: 'You must sign in first',
      })
    );
    return;
  }

  if (type === 'auth_set_password') {
    const account = accounts.get(session.accountId);
    if (!account || account.type === 'premium' || account.passwordHash) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'invalid',
          message: 'Account already has a password or is a premium account.',
        })
      );
      return;
    }

    const password = msg.password;
    if (!isStrongPassword(password, account.username)) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'weak_password',
          message: 'Password must be 8-64 characters, not equal to your username, and not a common password.',
        })
      );
      return;
    }

    account.passwordHash = hashPasswordScrypt(password);
    const { formatted: recoveryCode, normalized: normRecovery } = generateRecoveryCode();
    account.recoveryCodeHash = hashPasswordScrypt(normRecovery);
    account.type = 'offline';
    account.legacyTokenHash = null;

    const { token: sessionToken, record: sessionRecord } = createSessionForAccount(
      account.id,
      session.pendingDevice || 'Minecraft'
    );
    session.sessionTokenHash = sessionRecord.token_hash;
    saveStorage();

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        session: sessionToken,
        recoveryCode,
      })
    );
    return;
  }

  if (type === 'auth_change_password') {
    const account = accounts.get(session.accountId);
    if (!account || !account.passwordHash) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'invalid',
          message: 'Account does not have a password set.',
        })
      );
      return;
    }

    const ip = session.ip || '127.0.0.1';
    const accLock = checkAccountLock(account.id);
    if (accLock.locked) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account is temporarily locked.',
          retryAfter: accLock.retryAfter,
        })
      );
      return;
    }

    if (typeof msg.oldPassword !== 'string' || !verifyPasswordScrypt(msg.oldPassword, account.passwordHash)) {
      const failStatus = recordFailedLogin(ip, account.id);
      if (failStatus.newlyLocked) {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account locked for 15 minutes due to 5 failed attempts.',
          retryAfter: failStatus.retryAfter,
        });
      } else {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'wrong_password',
          message: 'Current password is incorrect.',
        });
      }
      return;
    }

    if (!isStrongPassword(msg.newPassword, account.username)) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'weak_password',
          message: 'New password must be 8-64 characters, not equal to your username, and not a common password.',
        })
      );
      return;
    }

    clearAccountFailedLogins(account.id);
    account.passwordHash = hashPasswordScrypt(msg.newPassword);
    invalidateSessionsForAccount(account.id, session.sessionTokenHash);

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        message: 'Password changed and other sessions invalidated.',
      })
    );
    return;
  }

  if (type === 'auth_new_recovery') {
    const account = accounts.get(session.accountId);
    if (!account || !account.passwordHash) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'invalid',
          message: 'Account does not have a password set.',
        })
      );
      return;
    }

    const ip = session.ip || '127.0.0.1';
    const accLock = checkAccountLock(account.id);
    if (accLock.locked) {
      session.send(
        JSON.stringify({
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account is temporarily locked.',
          retryAfter: accLock.retryAfter,
        })
      );
      return;
    }

    if (typeof msg.password !== 'string' || !verifyPasswordScrypt(msg.password, account.passwordHash)) {
      const failStatus = recordFailedLogin(ip, account.id);
      if (failStatus.newlyLocked) {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'locked',
          message: 'Account locked for 15 minutes due to 5 failed attempts.',
          retryAfter: failStatus.retryAfter,
        });
      } else {
        sendDelayedAuthResult(session, {
          type: 'auth_result',
          ok: false,
          code: 'wrong_password',
          message: 'Incorrect password.',
        });
      }
      return;
    }

    clearAccountFailedLogins(account.id);
    const { formatted: recoveryCode, normalized: normRecovery } = generateRecoveryCode();
    account.recoveryCodeHash = hashPasswordScrypt(normRecovery);
    saveStorage();

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        recoveryCode,
      })
    );
    return;
  }

  if (type === 'auth_logout') {
    if (session.sessionTokenHash) {
      sessions.delete(session.sessionTokenHash);
      session.sessionTokenHash = null;
      saveStorage();
    }

    if (session.username && session.accountId) {
      const canonicalUser = session.username;
      const lower = canonicalUser.toLowerCase();
      const accId = session.accountId;

      if (accountIdToClientId.get(accId) === session.id) accountIdToClientId.delete(accId);
      if (usernameToClientId.get(lower) === session.id) usernameToClientId.delete(lower);

      broadcastFriendUpdate(canonicalUser, false, null);
      endTrackingSessionsForUser(canonicalUser);
      stopHostSession(canonicalUser, 'host_offline');
    }

    session.accountId = null;
    session.username = null;

    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        message: 'Logged out.',
      })
    );
    return;
  }

  if (type === 'auth_logout_all') {
    invalidateSessionsForAccount(session.accountId, session.sessionTokenHash);
    session.send(
      JSON.stringify({
        type: 'auth_result',
        ok: true,
        message: 'All other sessions have been invalidated.',
      })
    );
    return;
  }

  if (type === 'presence') {
    if (typeof msg.invisible !== 'boolean') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'invisible must be boolean' }));
      return;
    }
    session.invisible = msg.invisible;
    session.server = typeof msg.server === 'string' ? msg.server : null;

    if (session.invisible) {
      broadcastFriendUpdate(session.username, false, null);
    } else {
      broadcastFriendUpdate(session.username, true, session.server);
    }
    return;
  }

  if (type === 'friend_request') {
    if (!isValidUsername(msg.to)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid recipient username' }));
      return;
    }
    const from = session.username;
    const fromId = session.accountId;
    const to = msg.to.trim();
    if (from.toLowerCase() === to.toLowerCase()) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Cannot friend yourself' }));
      return;
    }
    if (areFriends(fromId, to)) return;

    const toAcc = getAccountByUsername(to);
    const toKey = toAcc ? toAcc.id : to.toLowerCase();
    const reverseKey = `${toKey}:${fromId}`;

    if (pendingRequests.has(reverseKey)) {
      pendingRequests.delete(reverseKey);
      addFriendship(fromId, toKey);
      saveStorage();

      const canonicalTo = toAcc ? toAcc.username : to;
      const toSession = getSessionByUsername(canonicalTo);
      const isToOnline = Boolean(toSession && !toSession.invisible);
      const toServer = isToOnline ? toSession.server : null;

      const isFromOnline = !session.invisible;
      const fromServer = isFromOnline ? session.server : null;

      const fromAcc = accounts.get(fromId);

      const toAdded = {
        type: 'friend_added',
        username: canonicalTo,
        online: isToOnline,
        server: toServer,
        verified: Boolean(toAcc && toAcc.type === 'premium'),
      };
      if (toAcc && toAcc.avatar) toAdded.avatar = toAcc.avatar;
      session.send(JSON.stringify(toAdded));

      const toUpdate = {
        type: 'friend_update',
        username: canonicalTo,
        online: isToOnline,
        server: toServer,
        verified: Boolean(toAcc && toAcc.type === 'premium'),
      };
      if (toAcc && toAcc.avatar) toUpdate.avatar = toAcc.avatar;
      session.send(JSON.stringify(toUpdate));

      if (toSession) {
        const fromAdded = {
          type: 'friend_added',
          username: from,
          online: isFromOnline,
          server: fromServer,
          verified: Boolean(fromAcc && fromAcc.type === 'premium'),
        };
        if (fromAcc && fromAcc.avatar) fromAdded.avatar = fromAcc.avatar;
        toSession.send(JSON.stringify(fromAdded));

        const fromUpdate = {
          type: 'friend_update',
          username: from,
          online: isFromOnline,
          server: fromServer,
          verified: Boolean(fromAcc && fromAcc.type === 'premium'),
        };
        if (fromAcc && fromAcc.avatar) fromUpdate.avatar = fromAcc.avatar;
        toSession.send(JSON.stringify(fromUpdate));
      }
      return;
    }

    pendingRequests.add(`${fromId}:${toKey}`);
    saveStorage();
    sendToUser(to, { type: 'friend_request_in', from });
    return;
  }

  if (type === 'friend_accept') {
    if (!isValidUsername(msg.from)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid sender username' }));
      return;
    }
    const current = session.username;
    const currentId = session.accountId;
    const from = msg.from.trim();
    const fromAcc = getAccountByUsername(from);
    const fromKey = fromAcc ? fromAcc.id : from.toLowerCase();

    const k1 = `${fromKey}:${currentId}`;
    const k2 = `${from.toLowerCase()}:${current.toLowerCase()}`;
    if (!pendingRequests.has(k1) && !pendingRequests.has(k2)) return;

    pendingRequests.delete(k1);
    pendingRequests.delete(k2);
    addFriendship(currentId, fromKey);
    saveStorage();

    const canonicalFrom = fromAcc ? fromAcc.username : from;
    const fromSession = getSessionByUsername(canonicalFrom);
    const isFromOnline = Boolean(fromSession && !fromSession.invisible);
    const fromServer = isFromOnline ? fromSession.server : null;

    const isCurrentOnline = !session.invisible;
    const currentServer = isCurrentOnline ? session.server : null;

    const currentAcc = accounts.get(currentId);

    const fromAdded = {
      type: 'friend_added',
      username: canonicalFrom,
      online: isFromOnline,
      server: fromServer,
      verified: Boolean(fromAcc && fromAcc.type === 'premium'),
    };
    if (fromAcc && fromAcc.avatar) fromAdded.avatar = fromAcc.avatar;
    session.send(JSON.stringify(fromAdded));

    const fromUpdate = {
      type: 'friend_update',
      username: canonicalFrom,
      online: isFromOnline,
      server: fromServer,
      verified: Boolean(fromAcc && fromAcc.type === 'premium'),
    };
    if (fromAcc && fromAcc.avatar) fromUpdate.avatar = fromAcc.avatar;
    session.send(JSON.stringify(fromUpdate));

    if (fromSession) {
      const currentAdded = {
        type: 'friend_added',
        username: current,
        online: isCurrentOnline,
        server: currentServer,
        verified: Boolean(currentAcc && currentAcc.type === 'premium'),
      };
      if (currentAcc && currentAcc.avatar) currentAdded.avatar = currentAcc.avatar;
      fromSession.send(JSON.stringify(currentAdded));

      const currentUpdate = {
        type: 'friend_update',
        username: current,
        online: isCurrentOnline,
        server: currentServer,
        verified: Boolean(currentAcc && currentAcc.type === 'premium'),
      };
      if (currentAcc && currentAcc.avatar) currentUpdate.avatar = currentAcc.avatar;
      fromSession.send(JSON.stringify(currentUpdate));
    }
    return;
  }

  if (type === 'friend_decline') {
    if (typeof msg.from !== 'string') return;
    const fromAcc = getAccountByUsername(msg.from.trim());
    const fromKey = fromAcc ? fromAcc.id : msg.from.toLowerCase();
    pendingRequests.delete(`${fromKey}:${session.accountId}`);
    pendingRequests.delete(`${msg.from.toLowerCase()}:${session.username.toLowerCase()}`);
    saveStorage();
    return;
  }

  if (type === 'friend_remove') {
    if (typeof msg.username !== 'string') return;
    const target = msg.username.trim();
    const targetAcc = getAccountByUsername(target);
    const targetId = targetAcc ? targetAcc.id : null;
    const pairKeyId = targetId ? makeAccountPairKey(session.accountId, targetId) : null;
    const pairKeyName = makeFriendKey(session.username, target);

    if ((pairKeyId && friendships.has(pairKeyId)) || friendships.has(pairKeyName)) {
      if (pairKeyId) friendships.delete(pairKeyId);
      friendships.delete(pairKeyName);
      saveStorage();

      const canonicalTarget = targetAcc ? targetAcc.username : target;
      endTrackingBetween(session.username, canonicalTarget);

      const toRemoveInvites = [];
      for (const [k, inv] of activeInvites.entries()) {
        const match1 =
          (inv.fromAccountId === session.accountId || inv.from.toLowerCase() === session.username.toLowerCase()) &&
          ((targetId && inv.toAccountId === targetId) || inv.to.toLowerCase() === canonicalTarget.toLowerCase());
        const match2 =
          ((targetId && inv.fromAccountId === targetId) || inv.from.toLowerCase() === canonicalTarget.toLowerCase()) &&
          (inv.toAccountId === session.accountId || inv.to.toLowerCase() === session.username.toLowerCase());
        if (match1 || match2) {
          toRemoveInvites.push(k);
          sendToUser(inv.toAccountId || inv.to, {
            type: 'invite_cancelled',
            sid: inv.sid,
            from: inv.from,
            reason: 'revoked',
          });
        }
      }
      for (const k of toRemoveInvites) {
        activeInvites.delete(k);
      }

      session.send(JSON.stringify({ type: 'friend_removed', username: canonicalTarget }));
      sendToUser(canonicalTarget, { type: 'friend_removed', username: session.username });
      sendToUser(canonicalTarget, { type: 'friend_update', username: session.username, online: false, server: null });
    }
    return;
  }

  if (type === 'dm') {
    const id = typeof msg.id === 'string' ? msg.id : '';
    const to = typeof msg.to === 'string' ? msg.to.trim() : '';
    const text = typeof msg.text === 'string' ? msg.text : '';

    if (!id || !to) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'DM requires id and to' }));
      if (id) session.send(JSON.stringify({ type: 'dm_ack', id, status: 'failed' }));
      return;
    }
    if (!checkDmRateLimit(session)) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'Max 20 messages per 30s', id }));
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'failed' }));
      return;
    }
    if (!areFriends(session.accountId, to)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'failed' }));
      return;
    }
    if (text.length === 0 || text.length > MAX_DM_LENGTH) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'DM text must be 1-256 chars' }));
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'failed' }));
      return;
    }
    const hasReplyTo = msg.replyTo !== undefined;
    if (hasReplyTo && !isValidReplyTo(msg.replyTo)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid replyTo' }));
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'failed' }));
      return;
    }

    const now = Date.now();
    if (hasReplyTo && sendToUser(to, { type: 'dm_in', id, from: session.username, text, ts: now, replyTo: msg.replyTo })) {
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'delivered' }));
      return;
    }
    if (sendToUser(to, { type: 'dm_in', id, from: session.username, text, ts: now })) {
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'delivered' }));
      return;
    }

    const recipientAcc = getAccountByUsername(to);
    const toAccId = recipientAcc ? recipientAcc.id : to.toLowerCase();

    queuedDms = queuedDms.filter((dm) => dm.expiresAt > now);
    const count = queuedDms.filter(
      (dm) =>
        (dm.toAccountId === toAccId || dm.to.toLowerCase() === to.toLowerCase()) &&
        (dm.fromAccountId === session.accountId || dm.from.toLowerCase() === session.username.toLowerCase())
    ).length;

    if (count >= MAX_QUEUED_PER_FRIEND) {
      session.send(JSON.stringify({ type: 'dm_ack', id, status: 'failed' }));
      return;
    }

    queuedDms.push({
      id,
      fromAccountId: session.accountId,
      toAccountId: toAccId,
      from: session.username,
      to: recipientAcc ? recipientAcc.username : to,
      text,
      ts: now,
      expiresAt: now + SEVEN_DAYS_MS,
      ...(hasReplyTo ? { replyTo: msg.replyTo } : {}),
    });
    saveStorage();
    session.send(JSON.stringify({ type: 'dm_ack', id, status: 'queued' }));
    return;
  }

  if (type === 'dm_edit') {
    const id = typeof msg.id === 'string' ? msg.id : '';
    const to = typeof msg.to === 'string' ? msg.to.trim() : '';
    const text = typeof msg.text === 'string' ? msg.text : '';

    if (!id || id.length > 40 || !to) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'dm_edit requires id (1-40 chars) and to' }));
      if (id) session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'failed' }));
      return;
    }
    if (!checkDmRateLimit(session)) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'Max 20 messages per 30s', id }));
      session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'failed' }));
      return;
    }
    if (!areFriends(session.accountId, to)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'failed' }));
      return;
    }
    if (text.length === 0 || text.length > MAX_DM_LENGTH) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'DM text must be 1-256 chars' }));
      session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'failed' }));
      return;
    }

    const now = Date.now();
    const recipientAcc = getAccountByUsername(to);
    const toAccId = recipientAcc ? recipientAcc.id : to.toLowerCase();

    queuedDms = queuedDms.filter((dm) => dm.expiresAt > now);
    const queuedDm = queuedDms.find(
      (dm) =>
        dm.id === id &&
        (dm.toAccountId === toAccId || (dm.to && dm.to.toLowerCase() === to.toLowerCase())) &&
        (dm.fromAccountId === session.accountId || (dm.from && dm.from.toLowerCase() === session.username.toLowerCase()))
    );
    if (queuedDm) {
      queuedDm.text = text;
      saveStorage();
      session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'queued' }));
      return;
    }

    const targetSession = (recipientAcc && getSessionByAccountId(recipientAcc.id)) || getSessionByUsername(to);
    if (targetSession) {
      if (targetSession.caps && targetSession.caps.has('edit')) {
        targetSession.send(
          JSON.stringify({
            type: 'dm_edit_in',
            id,
            from: session.username,
            text,
            ts: now,
          })
        );
        session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'delivered' }));
      } else {
        session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'unsupported' }));
      }
      return;
    }

    queuedDmOps = queuedDmOps.filter((op) => op && op.expiresAt > now);
    const existingOpIdx = queuedDmOps.findIndex(
      (op) => op.id === id && op.fromAccountId === session.accountId && op.toAccountId === toAccId
    );
    if (existingOpIdx !== -1) {
      queuedDmOps.splice(existingOpIdx, 1);
    }
    let pairOpCount = queuedDmOps.filter(
      (op) => op.fromAccountId === session.accountId && op.toAccountId === toAccId
    ).length;
    while (pairOpCount >= MAX_QUEUED_OPS_PER_FRIEND) {
      const oldestIdx = queuedDmOps.findIndex(
        (op) => op.fromAccountId === session.accountId && op.toAccountId === toAccId
      );
      if (oldestIdx === -1) break;
      queuedDmOps.splice(oldestIdx, 1);
      pairOpCount--;
    }

    queuedDmOps.push({
      kind: 'edit',
      id,
      fromAccountId: session.accountId,
      toAccountId: toAccId,
      text,
      ts: now,
      expiresAt: now + SEVEN_DAYS_MS,
    });
    saveStorage();
    session.send(JSON.stringify({ type: 'dm_edit_ack', id, status: 'queued' }));
    return;
  }

  if (type === 'dm_delete') {
    const id = typeof msg.id === 'string' ? msg.id : '';
    const to = typeof msg.to === 'string' ? msg.to.trim() : '';

    if (!id || id.length > 40 || !to) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'dm_delete requires id (1-40 chars) and to' }));
      if (id) session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'failed' }));
      return;
    }
    if (!checkDmRateLimit(session)) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'Max 20 messages per 30s', id }));
      session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'failed' }));
      return;
    }
    if (!areFriends(session.accountId, to)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'failed' }));
      return;
    }

    const now = Date.now();
    const recipientAcc = getAccountByUsername(to);
    const toAccId = recipientAcc ? recipientAcc.id : to.toLowerCase();

    queuedDms = queuedDms.filter((dm) => dm.expiresAt > now);
    const queuedIdx = queuedDms.findIndex(
      (dm) =>
        dm.id === id &&
        (dm.toAccountId === toAccId || (dm.to && dm.to.toLowerCase() === to.toLowerCase())) &&
        (dm.fromAccountId === session.accountId || (dm.from && dm.from.toLowerCase() === session.username.toLowerCase()))
    );
    if (queuedIdx !== -1) {
      queuedDms.splice(queuedIdx, 1);
      queuedDmOps = queuedDmOps.filter(
        (op) => !(op && op.id === id && op.fromAccountId === session.accountId && op.toAccountId === toAccId)
      );
      saveStorage();
      session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'delivered' }));
      return;
    }

    const targetSession = (recipientAcc && getSessionByAccountId(recipientAcc.id)) || getSessionByUsername(to);
    if (targetSession) {
      if (targetSession.caps && targetSession.caps.has('edit')) {
        targetSession.send(
          JSON.stringify({
            type: 'dm_delete_in',
            id,
            from: session.username,
          })
        );
        session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'delivered' }));
      } else {
        session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'unsupported' }));
      }
      return;
    }

    queuedDmOps = queuedDmOps.filter((op) => op && op.expiresAt > now);
    const existingOpIdx = queuedDmOps.findIndex(
      (op) => op.id === id && op.fromAccountId === session.accountId && op.toAccountId === toAccId
    );
    if (existingOpIdx !== -1) {
      queuedDmOps.splice(existingOpIdx, 1);
    }
    let pairOpCount = queuedDmOps.filter(
      (op) => op.fromAccountId === session.accountId && op.toAccountId === toAccId
    ).length;
    while (pairOpCount >= MAX_QUEUED_OPS_PER_FRIEND) {
      const oldestIdx = queuedDmOps.findIndex(
        (op) => op.fromAccountId === session.accountId && op.toAccountId === toAccId
      );
      if (oldestIdx === -1) break;
      queuedDmOps.splice(oldestIdx, 1);
      pairOpCount--;
    }

    queuedDmOps.push({
      kind: 'delete',
      id,
      fromAccountId: session.accountId,
      toAccountId: toAccId,
      ts: now,
      expiresAt: now + SEVEN_DAYS_MS,
    });
    saveStorage();
    session.send(JSON.stringify({ type: 'dm_delete_ack', id, status: 'queued' }));
    return;
  }

  if (type === 'track_request') {
    const to = typeof msg.to === 'string' ? msg.to.trim() : '';
    if (!to) return;
    if (!areFriends(session.accountId, to)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      return;
    }
    pendingTrackRequests.add(`${session.username.toLowerCase()}:${to.toLowerCase()}`);
    sendToUser(to, { type: 'track_request_in', from: session.username });
    return;
  }

  if (type === 'track_accept') {
    const from = typeof msg.from === 'string' ? msg.from.trim() : '';
    if (!from) return;
    if (!areFriends(session.accountId, from)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      return;
    }
    const pendingKey = `${from.toLowerCase()}:${session.username.toLowerCase()}`;
    if (!pendingTrackRequests.has(pendingKey)) return;
    pendingTrackRequests.delete(pendingKey);

    const fromAcc = getAccountByUsername(from);
    const sessionKey = `${session.username.toLowerCase()}->${from.toLowerCase()}`;
    activeTrackSessions.set(sessionKey, {
      senderAccountId: session.accountId,
      viewerAccountId: fromAcc ? fromAcc.id : from.toLowerCase(),
      sender: session.username,
      viewer: fromAcc ? fromAcc.username : from,
      lastPosTime: Date.now(),
      posTimestamps: [],
    });

    sendToUser(from, { type: 'track_accepted', by: session.username });
    return;
  }

  if (type === 'track_decline') {
    const from = typeof msg.from === 'string' ? msg.from.trim() : '';
    if (!from) return;
    if (!areFriends(session.accountId, from)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      return;
    }
    pendingTrackRequests.delete(`${from.toLowerCase()}:${session.username.toLowerCase()}`);
    sendToUser(from, { type: 'track_declined', by: session.username });
    return;
  }

  if (type === 'track_stop') {
    const withUser = typeof msg.with === 'string' ? msg.with.trim() : '';
    if (!withUser) return;
    if (!areFriends(session.accountId, withUser)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Not accepted friends' }));
      return;
    }
    const direction =
      msg.direction === 'sharing' || msg.direction === 'viewing' ? msg.direction : 'both';
    if (direction === 'sharing') {
      const stopper = session.username;
      const lowerStopper = stopper.toLowerCase();
      const lowerOther = withUser.toLowerCase();
      const stopperAcc = getAccountByUsername(stopper);
      const otherAcc = getAccountByUsername(withUser);
      activeTrackSessions.delete(`${lowerStopper}->${lowerOther}`);
      if (stopperAcc && otherAcc) {
        activeTrackSessions.delete(`${stopperAcc.id}->${otherAcc.id}`);
      }
      sendToUser(withUser, { type: 'track_stopped', by: stopper, direction: 'viewing' });
      return;
    }
    if (direction === 'viewing') {
      const stopper = session.username;
      const lowerStopper = stopper.toLowerCase();
      const lowerOther = withUser.toLowerCase();
      const stopperAcc = getAccountByUsername(stopper);
      const otherAcc = getAccountByUsername(withUser);
      activeTrackSessions.delete(`${lowerOther}->${lowerStopper}`);
      if (stopperAcc && otherAcc) {
        activeTrackSessions.delete(`${otherAcc.id}->${stopperAcc.id}`);
      }
      sendToUser(withUser, { type: 'track_stopped', by: stopper, direction: 'sharing' });
      return;
    }
    endTrackingBetween(session.username, withUser);
    return;
  }

  if (type === 'track_pos') {
    const currentName = session.username;
    const withUser = typeof msg.with === 'string' ? msg.with.trim() : '';

    if (!isValidUsername(withUser)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid "with" username' }));
      return;
    }

    const { x, y, z, dim, health, maxHealth, server: serverVal } = msg;

    if (
      typeof x !== 'number' || !Number.isFinite(x) ||
      typeof y !== 'number' || !Number.isFinite(y) ||
      typeof z !== 'number' || !Number.isFinite(z) ||
      typeof dim !== 'string' || dim.length < 1 || dim.length > 64 ||
      typeof health !== 'number' || !Number.isFinite(health) || health < 0 || health > 10000 ||
      typeof maxHealth !== 'number' || !Number.isFinite(maxHealth) || maxHealth <= 0 || maxHealth > 10000 ||
      (serverVal !== null && serverVal !== undefined && (typeof serverVal !== 'string' || serverVal.length > 128))
    ) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid track_pos data types or bounds' }));
      return;
    }

    const sessionKey = `${currentName.toLowerCase()}->${withUser.toLowerCase()}`;
    const trackSession = activeTrackSessions.get(sessionKey);

    if (!trackSession) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'No active tracking session in that direction' }));
      return;
    }

    const now = Date.now();
    trackSession.posTimestamps = trackSession.posTimestamps.filter((t) => now - t < 1000);
    if (trackSession.posTimestamps.length >= TRACK_RATE_LIMIT_PER_SEC) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'Max 3 track_pos per second' }));
      return;
    }

    trackSession.posTimestamps.push(now);
    trackSession.lastPosTime = now;

    sendToUser(withUser, {
      type: 'track_pos_in',
      from: currentName,
      x,
      y,
      z,
      dim,
      health,
      maxHealth,
      server: serverVal ?? null,
      ts: now,
    });
    return;
  }

  if (type === 'profile') {
    const avatar = validateAvatar(msg.avatar);
    if (!avatar) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid avatar payload' }));
      return;
    }

    const currentName = session.username;
    const acc = accounts.get(session.accountId) || getAccountByUsername(currentName);
    if (!acc) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'User record not found' }));
      return;
    }

    const now = Date.now();
    if (acc.lastProfileTime && now - acc.lastProfileTime < PROFILE_RATE_LIMIT_MS) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'Profile update rate limit exceeded (max 1 per 10 seconds)' }));
      return;
    }

    acc.avatar = avatar;
    acc.lastProfileTime = now;
    saveStorage();

    const isOnline = !session.invisible;
    const currentServer = isOnline ? session.server : null;
    broadcastFriendUpdate(currentName, isOnline, currentServer);
    return;
  }

  if (type === 'host_start') {
    const { sid, world, mcVersion, address, players, maxPlayers, onlineMode, visibility, names } = msg;

    if (typeof sid !== 'string' || !/^[a-z0-9]{12}$/.test(sid)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'sid must be 12 characters [a-z0-9]' }));
      return;
    }
    if (typeof world !== 'string' || world.length < 1 || world.length > 32) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'world must be 1-32 characters' }));
      return;
    }
    if (typeof mcVersion !== 'string' || mcVersion.length < 1 || mcVersion.length > 16) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'mcVersion must be 1-16 characters' }));
      return;
    }
    if (!isValidHostAddress(address)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid host address format or suffix' }));
      return;
    }
    if (
      typeof players !== 'number' || !Number.isInteger(players) || players < 0 || players > 100 ||
      typeof maxPlayers !== 'number' || !Number.isInteger(maxPlayers) || maxPlayers < 0 || maxPlayers > 100
    ) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'players and maxPlayers must be integers 0-100' }));
      return;
    }
    if (typeof onlineMode !== 'boolean') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'onlineMode must be a boolean' }));
      return;
    }
    if (visibility !== 'invite' && visibility !== 'ask' && visibility !== 'hidden') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'visibility must be "invite", "ask", or "hidden"' }));
      return;
    }
    if (!Array.isArray(names) || names.length > 16 || !names.every(isValidUsername)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'names must be an array of at most 16 valid usernames' }));
      return;
    }

    const currentName = session.username;
    const currentId = session.accountId;
    const lowerHost = currentName.toLowerCase();

    if (hostUserToSid.has(lowerHost) || hostAccountToSid.has(currentId)) {
      stopHostSession(currentName, 'stopped');
    }

    const hostSession = {
      sid,
      hostAccountId: currentId,
      host: currentName,
      world,
      mcVersion,
      address,
      players,
      maxPlayers,
      onlineMode,
      visibility,
      names: [...names],
      createdAt: Date.now(),
      inviteTimestamps: [],
    };

    activeHostSessions.set(sid, hostSession);
    hostUserToSid.set(lowerHost, sid);
    hostAccountToSid.set(currentId, sid);

    broadcastHostingUpdate(currentName, getHostingInfo(hostSession));
    return;
  }

  if (type === 'host_update') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const currentName = session.username;
    const lowerHost = currentName.toLowerCase();

    const activeSid = hostUserToSid.get(lowerHost);
    if (!activeSid || activeSid !== sid) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const hostSession = activeHostSessions.get(sid);
    if (!hostSession) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const now = Date.now();
    if (hostSession.lastHostUpdateTime && now - hostSession.lastHostUpdateTime < HOST_UPDATE_RATE_LIMIT_MS) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'host_update rate limit exceeded (max 1 per 2 seconds)' }));
      return;
    }

    const { players, maxPlayers, visibility, names } = msg;
    if (
      typeof players !== 'number' || !Number.isInteger(players) || players < 0 || players > 100 ||
      typeof maxPlayers !== 'number' || !Number.isInteger(maxPlayers) || maxPlayers < 0 || maxPlayers > 100
    ) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'players and maxPlayers must be integers 0-100' }));
      return;
    }
    if (visibility !== 'invite' && visibility !== 'ask' && visibility !== 'hidden') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'visibility must be "invite", "ask", or "hidden"' }));
      return;
    }
    if (!Array.isArray(names) || names.length > 16 || !names.every(isValidUsername)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'names must be an array of at most 16 valid usernames' }));
      return;
    }

    const oldVisibility = hostSession.visibility;
    hostSession.players = players;
    hostSession.maxPlayers = maxPlayers;
    hostSession.names = [...names];
    hostSession.visibility = visibility;
    hostSession.lastHostUpdateTime = now;

    for (const inv of activeInvites.values()) {
      if (inv.sid === sid) {
        inv.players = players;
        inv.maxPlayers = maxPlayers;
      }
    }

    if (oldVisibility === 'ask' && visibility !== 'ask') {
      const friends = getFriendsOf(currentName);
      for (const f of friends) {
        if (!canUserSeeHosting(currentName, f)) {
          sendToUser(f, { type: 'hosting_update', username: currentName, hosting: null });
        }
      }
    }

    broadcastHostingUpdate(currentName, getHostingInfo(hostSession));
    return;
  }

  if (type === 'host_stop') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const currentName = session.username;
    const lowerHost = currentName.toLowerCase();

    const activeSid = hostUserToSid.get(lowerHost);
    if (!activeSid || activeSid !== sid) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    stopHostSession(currentName, 'stopped');
    return;
  }

  if (type === 'invite') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const currentName = session.username;
    const currentId = session.accountId;
    const lowerHost = currentName.toLowerCase();

    const activeSid = hostUserToSid.get(lowerHost);
    if (!activeSid || activeSid !== sid) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const hostSession = activeHostSessions.get(sid);
    if (!hostSession) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const now = Date.now();
    if (!hostSession.inviteTimestamps) hostSession.inviteTimestamps = [];
    hostSession.inviteTimestamps = hostSession.inviteTimestamps.filter((t) => now - t < INVITE_RATE_LIMIT_WINDOW_MS);
    if (hostSession.inviteTimestamps.length >= INVITE_RATE_LIMIT_COUNT) {
      session.send(JSON.stringify({ type: 'error', code: 'rate_limited', message: 'Invite rate limit exceeded (max 10 per minute)' }));
      return;
    }
    hostSession.inviteTimestamps.push(now);

    const to = msg.to;
    if (!Array.isArray(to) || to.length < 1 || to.length > 20) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'to must be an array of 1-20 usernames' }));
      return;
    }

    let ttl = 600;
    if (msg.ttl !== undefined) {
      if (typeof msg.ttl !== 'number' || !Number.isInteger(msg.ttl) || msg.ttl < 60 || msg.ttl > 1800) {
        session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'ttl must be an integer between 60 and 1800 seconds' }));
        return;
      }
      ttl = msg.ttl;
    }

    const expires = now + ttl * 1000;
    const results = [];

    for (const rawName of to) {
      const targetAcc = typeof rawName === 'string' ? getAccountByUsername(rawName) : undefined;
      if (typeof rawName !== 'string' || !isValidUsername(rawName) || !targetAcc) {
        results.push({ username: String(rawName), status: 'unknown' });
        continue;
      }

      const targetCanonical = targetAcc.username;
      if (!areFriends(currentId, targetAcc.id)) {
        results.push({ username: targetCanonical, status: 'not_friends' });
        continue;
      }

      const inviteKey = `${sid}:${targetCanonical.toLowerCase()}`;
      const inviteObj = {
        sid,
        fromAccountId: currentId,
        toAccountId: targetAcc.id,
        from: currentName,
        to: targetCanonical,
        world: hostSession.world,
        address: hostSession.address,
        mcVersion: hostSession.mcVersion,
        players: hostSession.players,
        maxPlayers: hostSession.maxPlayers,
        onlineMode: hostSession.onlineMode,
        expires,
      };
      activeInvites.set(inviteKey, inviteObj);

      const targetSession = getSessionByAccountId(targetAcc.id) || getSessionByUsername(targetCanonical);
      if (targetSession) {
        targetSession.send(
          JSON.stringify({
            type: 'invite_in',
            sid,
            from: currentName,
            world: hostSession.world,
            address: hostSession.address,
            mcVersion: hostSession.mcVersion,
            players: hostSession.players,
            maxPlayers: hostSession.maxPlayers,
            onlineMode: hostSession.onlineMode,
            expires,
          })
        );
        if (hostSession.visibility === 'invite') {
          targetSession.send(
            JSON.stringify({
              type: 'hosting_update',
              username: currentName,
              hosting: getHostingInfo(hostSession),
            })
          );
        }
        results.push({ username: targetCanonical, status: 'delivered' });
      } else {
        results.push({ username: targetCanonical, status: 'queued' });
      }
    }

    session.send(JSON.stringify({ type: 'invite_ack', sid, results }));
    return;
  }

  if (type === 'invite_revoke') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const currentName = session.username;
    const lowerHost = currentName.toLowerCase();

    const activeSid = hostUserToSid.get(lowerHost);
    if (!activeSid || activeSid !== sid) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const hostSession = activeHostSessions.get(sid);
    if (!hostSession) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const to = msg.to;
    if (typeof to !== 'string' || (to !== '*' && !isValidUsername(to))) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'to must be "*" or a valid username' }));
      return;
    }

    if (to === '*') {
      const keysToRemove = [];
      for (const [key, invite] of activeInvites.entries()) {
        if (invite.sid === sid) {
          keysToRemove.push(key);
          sendToUser(invite.toAccountId || invite.to, {
            type: 'invite_cancelled',
            sid,
            from: currentName,
            reason: 'revoked',
          });
          if (hostSession.visibility === 'invite') {
            sendToUser(invite.toAccountId || invite.to, {
              type: 'hosting_update',
              username: currentName,
              hosting: null,
            });
          }
        }
      }
      for (const k of keysToRemove) {
        activeInvites.delete(k);
      }
    } else {
      const inviteKey = `${sid}:${to.toLowerCase()}`;
      const invite = activeInvites.get(inviteKey);
      if (invite) {
        activeInvites.delete(inviteKey);
        sendToUser(invite.toAccountId || invite.to, {
          type: 'invite_cancelled',
          sid,
          from: currentName,
          reason: 'revoked',
        });
        if (hostSession.visibility === 'invite') {
          sendToUser(invite.toAccountId || invite.to, {
            type: 'hosting_update',
            username: currentName,
            hosting: null,
          });
        }
      }
    }
    return;
  }

  if (type === 'ask_join') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const host = typeof msg.host === 'string' ? msg.host.trim() : '';
    const currentName = session.username;

    if (!sid || !isValidUsername(host)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'sid and host must be valid' }));
      return;
    }
    if (!areFriends(currentName, host)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'Only accepted friends can ask to join' }));
      return;
    }

    const hostSid = hostUserToSid.get(host.toLowerCase());
    if (!hostSid || hostSid !== sid) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'Host does not have an active session with this sid' }));
      return;
    }

    const hostSession = activeHostSessions.get(sid);
    if (!hostSession) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'Host does not have an active session with this sid' }));
      return;
    }

    if (hostSession.visibility !== 'ask') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Session visibility is not "ask"' }));
      return;
    }

    sendToUser(host, {
      type: 'ask_join_in',
      sid,
      from: currentName,
    });
    return;
  }

  if (type === 'ask_reply') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const to = typeof msg.to === 'string' ? msg.to.trim() : '';
    const accept = msg.accept;
    const currentName = session.username;
    const currentId = session.accountId;
    const lowerHost = currentName.toLowerCase();

    const activeSid = hostUserToSid.get(lowerHost);
    if (!activeSid || activeSid !== sid) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    const hostSession = activeHostSessions.get(sid);
    if (!hostSession) {
      session.send(JSON.stringify({ type: 'error', code: 'no_session', message: 'No active hosting session with this sid' }));
      return;
    }

    if (!isValidUsername(to)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'Invalid recipient username' }));
      return;
    }
    if (typeof accept !== 'boolean') {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'accept must be a boolean' }));
      return;
    }

    const targetAcc = getAccountByUsername(to);
    const targetCanonical = targetAcc ? targetAcc.username : to;
    if (!areFriends(currentName, targetCanonical)) {
      session.send(JSON.stringify({ type: 'error', code: 'not_friends', message: 'User is not an accepted friend' }));
      return;
    }

    if (accept) {
      const now = Date.now();
      const expires = now + 600 * 1000;
      const inviteKey = `${sid}:${targetCanonical.toLowerCase()}`;
      const inviteObj = {
        sid,
        fromAccountId: currentId,
        toAccountId: targetAcc ? targetAcc.id : targetCanonical.toLowerCase(),
        from: currentName,
        to: targetCanonical,
        world: hostSession.world,
        address: hostSession.address,
        mcVersion: hostSession.mcVersion,
        players: hostSession.players,
        maxPlayers: hostSession.maxPlayers,
        onlineMode: hostSession.onlineMode,
        expires,
      };
      activeInvites.set(inviteKey, inviteObj);

      const targetSession = getSessionByUsername(targetCanonical);
      if (targetSession) {
        targetSession.send(
          JSON.stringify({
            type: 'invite_in',
            sid,
            from: currentName,
            world: hostSession.world,
            address: hostSession.address,
            mcVersion: hostSession.mcVersion,
            players: hostSession.players,
            maxPlayers: hostSession.maxPlayers,
            onlineMode: hostSession.onlineMode,
            expires,
          })
        );
        if (hostSession.visibility === 'invite') {
          targetSession.send(
            JSON.stringify({
              type: 'hosting_update',
              username: currentName,
              hosting: getHostingInfo(hostSession),
            })
          );
        }
      }
    } else {
      sendToUser(targetCanonical, {
        type: 'ask_declined',
        sid,
        by: currentName,
      });
    }
    return;
  }

  if (type === 'join_intent') {
    const sid = msg.sid;
    if (typeof sid !== 'string' || !/^[a-z0-9]{12}$/.test(sid)) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'sid must be 12 characters [a-z0-9]' }));
      return;
    }

    pruneExpiredIntents();
    joinIntents.push({
      username: session.username.toLowerCase(),
      sid,
      timestamp: Date.now(),
    });
    return;
  }

  if (type === 'verify_join') {
    const sid = typeof msg.sid === 'string' ? msg.sid : '';
    const name = typeof msg.name === 'string' ? msg.name.trim() : '';
    const currentName = session.username;
    const lowerHost = currentName.toLowerCase();

    if (!sid || !name) {
      session.send(JSON.stringify({ type: 'error', code: 'invalid', message: 'sid and name are required' }));
      return;
    }

    const activeSid = hostUserToSid.get(lowerHost);
    const isHost = Boolean(activeSid && activeSid === sid);

    pruneExpiredIntents();
    const now = Date.now();
    const lowerCheck = name.toLowerCase();

    const hasIntent = joinIntents.some(
      (intent) => intent.sid === sid && intent.username === lowerCheck && now - intent.timestamp <= JOIN_INTENT_TTL_MS
    );

    const ok = isHost && hasIntent;

    session.send(
      JSON.stringify({
        type: 'verify_result',
        sid,
        name,
        ok,
      })
    );
    return;
  }

  // Rule 10: Unknown message types must be ignored with a log line
  console.log(`[Relay] Ignored unknown message type: "${type}" from ${session.username || 'unauthenticated'}`);
}

// ============================================================================
// Admin backup tools (OPTIONAL - only active when the ADMIN_TOKEN env var is set)
//   GET  /admin          -> small phone-friendly page with Download / Restore buttons
//   GET  /admin/export   -> downloads the full database as JSON  (Bearer ADMIN_TOKEN)
//   POST /admin/import   -> restores a backup made by /admin/export (Bearer ADMIN_TOKEN)
// Nothing in the relay protocol or the existing handlers is changed by this block.
// ============================================================================
const ADMIN_MAX_BODY_BYTES = 5 * 1024 * 1024; // 5 MB
const ADMIN_RATE_LIMIT_COUNT = 10;
const ADMIN_RATE_LIMIT_WINDOW_MS = 60 * 1000;
const adminRateByIp = new Map(); // ip -> timestamps[]

const ADMIN_PAGE_HTML = [
  '<!doctype html><html><head><meta charset="utf-8">',
  '<meta name="viewport" content="width=device-width, initial-scale=1">',
  '<meta name="robots" content="noindex">',
  '<title>Relay backup</title>',
  '<style>',
  'body{font-family:system-ui,sans-serif;max-width:560px;margin:0 auto;padding:16px;background:#111;color:#eee}',
  'h1{font-size:20px}h2{font-size:16px;margin-top:24px}',
  'input,button{width:100%;box-sizing:border-box;font-size:16px;padding:12px;margin:6px 0;border-radius:8px;border:1px solid #444;background:#222;color:#eee}',
  'button{background:#3b82f6;border:0;font-weight:600}button:disabled{opacity:.5}',
  'pre{white-space:pre-wrap;word-break:break-word;background:#1b1b1b;padding:10px;border-radius:8px;min-height:40px}',
  'small{color:#aaa}',
  '</style></head><body>',
  '<h1>Relay backup</h1>',
  '<small>Enter your ADMIN_TOKEN. It is only sent to this server (never stored or put in a link).</small>',
  '<input id="t" type="password" placeholder="ADMIN_TOKEN" autocomplete="off">',
  '<h2>1. Download a backup (do this BEFORE every redeploy)</h2>',
  '<button id="e">Download backup</button>',
  '<h2>2. Restore a backup (do this AFTER the redeploy)</h2>',
  '<input id="f" type="file" accept=".json,application/json">',
  '<button id="i">Restore from file</button>',
  '<small>Restoring replaces ALL current data and disconnects everyone once.</small>',
  '<h2>3. Check where data is stored</h2>',
  '<button id="s">Check storage status</button>',
  '<pre id="o">Ready.</pre>',
  '<script>',
  '(function(){',
  'var o=document.getElementById("o");',
  'function say(m){o.textContent=m;}',
  'function tok(){return document.getElementById("t").value.trim();}',
  'document.getElementById("e").onclick=function(){',
  '  if(!tok()){say("Enter the token first.");return;}',
  '  say("Downloading... (if the server was asleep this can take a minute)");',
  '  fetch("/admin/export",{headers:{Authorization:"Bearer "+tok()}}).then(function(r){',
  '    if(!r.ok){return r.text().then(function(t){throw new Error("HTTP "+r.status+": "+t);});}',
  '    return r.blob();',
  '  }).then(function(b){',
  '    var a=document.createElement("a");a.href=URL.createObjectURL(b);',
  '    a.download="offline-friends-backup-"+Date.now()+".json";',
  '    document.body.appendChild(a);a.click();a.remove();',
  '    say("Backup downloaded ("+Math.round(b.size/1024)+" KB). Keep the file somewhere private.");',
  '  }).catch(function(e){say("Failed: "+e.message);});',
  '};',
  'document.getElementById("i").onclick=function(){',
  '  var f=document.getElementById("f").files[0];',
  '  if(!tok()){say("Enter the token first.");return;}',
  '  if(!f){say("Choose the backup file first.");return;}',
  '  if(!confirm("Restore will replace ALL current data and disconnect everyone. Continue?")){return;}',
  '  say("Reading file...");',
  '  var rd=new FileReader();',
  '  rd.onload=function(){',
  '    say("Uploading...");',
  '    fetch("/admin/import",{method:"POST",headers:{Authorization:"Bearer "+tok(),"Content-Type":"application/json"},body:rd.result})',
  '    .then(function(r){return r.text().then(function(t){say("HTTP "+r.status+": "+t);});})',
  '    .catch(function(e){say("Failed: "+e.message);});',
  '  };',
  '  rd.onerror=function(){say("Could not read the file.");};',
  '  rd.readAsText(f);',
  '};',
  'document.getElementById("s").onclick=function(){',
  '  if(!tok()){say("Enter the token first.");return;}',
  '  say("Checking...");',
  '  fetch("/admin/status",{headers:{Authorization:"Bearer "+tok()}})',
  '  .then(function(r){return r.text().then(function(t){say("HTTP "+r.status+": "+t);});})',
  '  .catch(function(e){say("Failed: "+e.message);});',
  '};',
  '})();',
  '</script></body></html>',
].join('\n');

function adminClientIp(req) {
  const forwarded = req.headers['x-forwarded-for'];
  return (
    (typeof forwarded === 'string' ? forwarded.split(',')[0].trim() : null) ||
    req.socket.remoteAddress ||
    '127.0.0.1'
  );
}

function adminRateAllowed(ip) {
  const now = Date.now();
  const list = (adminRateByIp.get(ip) || []).filter((t) => now - t < ADMIN_RATE_LIMIT_WINDOW_MS);
  if (list.length >= ADMIN_RATE_LIMIT_COUNT) {
    adminRateByIp.set(ip, list);
    return false;
  }
  list.push(now);
  adminRateByIp.set(ip, list);
  return true;
}

// Returns 403 when admin tools are disabled, 401 when the token is wrong, 200 when OK.
function adminAuthStatus(req) {
  const expected = process.env.ADMIN_TOKEN;
  if (typeof expected !== 'string' || expected.trim().length === 0) return 403;
  const header = req.headers['authorization'];
  if (typeof header !== 'string') return 401;
  const m = /^Bearer\s+(.+)$/i.exec(header.trim());
  if (!m) return 401;
  const a = crypto.createHash('sha256').update(m[1].trim()).digest();
  const b = crypto.createHash('sha256').update(expected.trim()).digest();
  return crypto.timingSafeEqual(a, b) ? 200 : 401;
}

function adminSendJson(res, status, obj) {
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
  });
  res.end(JSON.stringify(obj));
}

// Same shape that saveStorageImmediate() writes to relay_data.json
function buildBackupSnapshot() {
  const now = Date.now();
  return {
    schemaVersion: 2,
    accounts: Object.fromEntries(accounts.entries()),
    sessions: Array.from(sessions.values()).filter((s) => s.expires_at > now),
    friendships: Array.from(friendships),
    pendingRequests: Array.from(pendingRequests),
    blocks: Array.from(blocks),
    groups: Object.fromEntries(groups.entries()),
    queuedDms,
    queuedDmOps,
  };
}

function isPlainObject(v) {
  return v !== null && typeof v === 'object' && !Array.isArray(v);
}

// Returns an error string, or null when the backup looks valid.
function validateBackupSnapshot(data) {
  if (!isPlainObject(data)) return 'Backup must be a JSON object';
  if (data.schemaVersion !== 2) return 'schemaVersion must be 2';
  if (!isPlainObject(data.accounts)) return 'accounts must be an object';
  const accountEntries = Object.entries(data.accounts);
  if (accountEntries.length > 50000) return 'Too many accounts';

  const seenNames = new Set();
  const seenUuids = new Set();
  const optionalString = (v) => v === undefined || v === null || typeof v === 'string';
  for (const [key, a] of accountEntries) {
    if (!isPlainObject(a)) return 'Malformed account ' + key;
    if (typeof a.id !== 'string' || a.id.length === 0 || a.id.length > 64 || a.id !== key) {
      return 'Invalid account id for key ' + key;
    }
    if (!isValidUsername(a.username)) return 'Invalid username on account ' + key;
    if (a.type !== 'premium' && a.type !== 'offline' && a.type !== 'legacy') {
      return 'Invalid account type on account ' + key;
    }
    if (!optionalString(a.passwordHash) || !optionalString(a.recoveryCodeHash) || !optionalString(a.legacyTokenHash)) {
      return 'Invalid credential field on account ' + key;
    }
    if (a.uuid !== undefined && a.uuid !== null) {
      if (typeof a.uuid !== 'string' || !/^[0-9a-f]{32}$/.test(a.uuid)) return 'Invalid uuid on account ' + key;
      if (seenUuids.has(a.uuid)) return 'Duplicate uuid on account ' + key;
      seenUuids.add(a.uuid);
    }
    const lower = a.username.toLowerCase();
    if (seenNames.has(lower)) return 'Duplicate username ' + a.username;
    seenNames.add(lower);
  }

  if (!Array.isArray(data.sessions) || data.sessions.length > 200000) return 'sessions must be an array';
  for (const s of data.sessions) {
    if (
      !isPlainObject(s) ||
      typeof s.account_id !== 'string' ||
      !Object.prototype.hasOwnProperty.call(data.accounts, s.account_id) ||
      typeof s.token_hash !== 'string' ||
      s.token_hash.length === 0 ||
      typeof s.expires_at !== 'number'
    ) {
      return 'Invalid session entry';
    }
  }

  for (const field of ['friendships', 'pendingRequests', 'blocks']) {
    const arr = data[field];
    if (!Array.isArray(arr) || arr.length > 500000) return field + ' must be an array';
    for (const entry of arr) {
      if (typeof entry !== 'string' || entry.length === 0 || entry.length > 200 || entry.indexOf(':') === -1) {
        return 'Invalid entry in ' + field;
      }
    }
  }

  if (data.groups !== undefined && !isPlainObject(data.groups)) return 'groups must be an object';
  if (!Array.isArray(data.queuedDms) || data.queuedDms.length > 500000) return 'queuedDms must be an array';
  for (const dm of data.queuedDms) {
    if (!isPlainObject(dm) || typeof dm.id !== 'string' || typeof dm.text !== 'string' || typeof dm.ts !== 'number') {
      return 'Invalid queued DM entry';
    }
    if (dm.replyTo !== undefined && !isValidReplyTo(dm.replyTo)) {
      return 'Invalid replyTo in queued DM entry';
    }
  }
  if (data.queuedDmOps !== undefined) {
    if (!Array.isArray(data.queuedDmOps) || data.queuedDmOps.length > 500000) return 'queuedDmOps must be an array';
    for (const op of data.queuedDmOps) {
      if (
        !isPlainObject(op) ||
        (op.kind !== 'edit' && op.kind !== 'delete') ||
        typeof op.id !== 'string' ||
        op.id.length === 0 ||
        op.id.length > 40 ||
        typeof op.fromAccountId !== 'string' ||
        typeof op.toAccountId !== 'string' ||
        typeof op.ts !== 'number' ||
        typeof op.expiresAt !== 'number' ||
        (op.kind === 'edit' && (typeof op.text !== 'string' || op.text.length === 0 || op.text.length > MAX_DM_LENGTH))
      ) {
        return 'Invalid queued DM op entry';
      }
    }
  }
  return null;
}

// Replaces ALL persistent data with the given (already validated) backup.
function applyBackupSnapshot(data) {
  // Keep a copy of the current database file, just in case.
  try {
    if (fs.existsSync(DATA_FILE)) {
      fs.copyFileSync(DATA_FILE, `${DATA_FILE}.pre-import-${Date.now()}`);
    }
  } catch (err) {
    console.error('[Admin] Could not copy the current database before import:', err.message);
  }

  const tmp = `${DATA_FILE}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(data, null, 2), 'utf8');
  fs.renameSync(tmp, DATA_FILE);

  // Disconnect everyone once so they sign in again against the restored data.
  accountIdToClientId.clear();
  usernameToClientId.clear();
  for (const s of Array.from(activeClients.values())) {
    try {
      s.close();
    } catch {
      // ignore
    }
  }

  // Reset in-memory state, then reload it from the file we just wrote.
  accounts.clear();
  usernameToAccountId.clear();
  uuidToAccountId.clear();
  sessions.clear();
  friendships.clear();
  pendingRequests.clear();
  blocks.clear();
  groups.clear();
  queuedDms = [];
  queuedDmOps = [];

  // Live, in-memory-only state that referred to the old data.
  activeHostSessions.clear();
  hostAccountToSid.clear();
  hostUserToSid.clear();
  activeInvites.clear();
  joinIntents = [];
  activeTrackSessions.clear();
  pendingTrackRequests.clear();
  accountFailedLogins.clear();
  accountLockedUntil.clear();
  ipFailedLogins.clear();
  ipPremiumAttempts.clear();

  loadStorage();
  markPostgresDirty();
  console.log(
    `[Admin] Backup restored: ${accounts.size} accounts, ${sessions.size} sessions, ${friendships.size} friendships, ${queuedDms.length} queued DMs.`
  );
  return {
    accounts: accounts.size,
    sessions: sessions.size,
    friendships: friendships.size,
    queuedDms: queuedDms.length,
  };
}

// Returns true when the request was an admin request and has been answered.
function handleAdminHttp(req, res, url) {
  const p = url.pathname;
  if (p !== '/admin' && p !== '/admin/export' && p !== '/admin/import' && p !== '/admin/status') return false;

  if (p === '/admin') {
    res.writeHead(200, {
      'Content-Type': 'text/html; charset=utf-8',
      'Cache-Control': 'no-store',
      'Content-Security-Policy': "default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; connect-src 'self'",
    });
    res.end(ADMIN_PAGE_HTML);
    return true;
  }

  const ip = adminClientIp(req);
  if (!adminRateAllowed(ip)) {
    adminSendJson(res, 429, { ok: false, error: 'Too many requests. Wait a minute and try again.' });
    return true;
  }

  const auth = adminAuthStatus(req);
  if (auth === 403) {
    adminSendJson(res, 403, { ok: false, error: 'Admin tools are disabled (ADMIN_TOKEN is not set).' });
    return true;
  }
  if (auth !== 200) {
    adminSendJson(res, 401, { ok: false, error: 'Wrong or missing token.' });
    return true;
  }

  if (p === '/admin/status' && req.method === 'GET') {
    adminSendJson(res, 200, Object.assign({ ok: true }, pgStatusForAdmin()));
    return true;
  }

  if (p === '/admin/export' && req.method === 'GET') {
    // Make sure the file on disk and the response match the live state.
    res.writeHead(200, {
      'Content-Type': 'application/json; charset=utf-8',
      'Content-Disposition': `attachment; filename="offline-friends-backup-${Date.now()}.json"`,
      'Cache-Control': 'no-store',
    });
    res.end(JSON.stringify(buildBackupSnapshot(), null, 2));
    return true;
  }

  if (p === '/admin/import' && req.method === 'POST') {
    let body = '';
    let size = 0;
    let aborted = false;
    req.on('data', (chunk) => {
      if (aborted) return;
      size += chunk.length;
      if (size > ADMIN_MAX_BODY_BYTES) {
        aborted = true;
        adminSendJson(res, 413, { ok: false, error: 'File too large (max 5 MB).' });
        req.destroy();
        return;
      }
      body += chunk.toString('utf8');
    });
    req.on('end', async () => {
      if (aborted) return;
      let parsed;
      try {
        parsed = JSON.parse(body);
      } catch {
        adminSendJson(res, 400, { ok: false, error: 'The file is not valid JSON.' });
        return;
      }
      const problem = validateBackupSnapshot(parsed);
      if (problem) {
        adminSendJson(res, 400, { ok: false, error: 'Backup rejected, nothing was changed: ' + problem });
        return;
      }
      try {
        const counts = applyBackupSnapshot(parsed);
        let database = 'not used';
        if (pgActive()) {
          pgDirty = true;
          database = (await pgSaveNow(true)) ? 'saved to Postgres' : 'will retry saving to Postgres';
        }
        adminSendJson(res, 200, { ok: true, restored: counts, database });
      } catch (err) {
        console.error('[Admin] Import failed:', err);
        adminSendJson(res, 500, { ok: false, error: 'Import failed on the server. Check the Render logs.' });
      }
    });
    return true;
  }

  adminSendJson(res, 405, { ok: false, error: 'Method not allowed.' });
  return true;
}

// ============================================================================
// Optional Postgres (Neon) persistence - active ONLY when DATABASE_URL is set.
// The relay keeps working exactly as before: the same state is still written to
// relay_data.json, and (when DATABASE_URL is set) the same snapshot is also stored
// in ONE Postgres row, so it survives Render redeploys, restarts and spin-downs.
// ============================================================================
const PG_TABLE = 'relay_kv';
const PG_STATE_KEY = 'relay_state_v2';
const PG_SAVE_DEBOUNCE_MS = Math.max(1000, parseInt(process.env.PG_SAVE_DEBOUNCE_MS || '30000', 10) || 30000);
const PG_RETRY_MS = 60 * 1000;
const PG_STARTUP_TIMEOUT_MS = 20 * 1000;
const PG_SHUTDOWN_TIMEOUT_MS = 8 * 1000;

let pgPool = null; // set only while Postgres is configured and reachable at startup
let pgWritesAllowed = false; // true only after the saved state was loaded (or the table was confirmed empty)
let pgStartupTimedOut = false;
let pgDirty = false;
let pgSaving = false;
let pgSaveTimer = null;
let pgRetryTimer = null;
let pgLastSavedHash = null;
let pgLastSavedAt = null;
let pgLastError = null;
let pgShuttingDown = false;

function pgSanitize(text) {
  let out = String(text || '');
  const url = process.env.DATABASE_URL;
  if (url) {
    out = out.split(url).join('[hidden]');
    try {
      const pw = new URL(url).password;
      if (pw) out = out.split(pw).join('[hidden]').split(encodeURIComponent(pw)).join('[hidden]');
    } catch {
      // ignore
    }
  }
  return out.replace(/postgres(ql)?:\/\/\S+/gi, '[hidden]').slice(0, 240);
}

function pgLogError(context, err) {
  pgLastError = `${context}: ${pgSanitize(err && err.message ? err.message : err)}`;
  console.error('[Postgres] ' + pgLastError);
}

function pgActive() {
  return Boolean(pgPool && pgWritesAllowed);
}

async function pgSaveNow(force) {
  if (!pgActive()) return false;
  if (pgSaving) {
    pgDirty = true;
    return false;
  }
  pgSaving = true;
  try {
    const json = JSON.stringify(buildBackupSnapshot());
    const hash = crypto.createHash('sha256').update(json).digest('hex');
    if (!force && hash === pgLastSavedHash) {
      pgDirty = false;
      return true;
    }
    pgDirty = false;
    await pgPool.query(
      `INSERT INTO ${PG_TABLE} (key, value, updated_at) VALUES ($1, $2::jsonb, now())
       ON CONFLICT (key) DO UPDATE SET value = EXCLUDED.value, updated_at = now()`,
      [PG_STATE_KEY, json]
    );
    pgLastSavedHash = hash;
    pgLastSavedAt = Date.now();
    pgLastError = null;
    return true;
  } catch (err) {
    pgDirty = true;
    pgLogError('save failed (will retry)', err);
    schedulePgRetry();
    return false;
  } finally {
    pgSaving = false;
  }
}

function schedulePgRetry() {
  if (pgRetryTimer || pgShuttingDown) return;
  pgRetryTimer = setTimeout(() => {
    pgRetryTimer = null;
    if (pgDirty) pgSaveNow(false);
  }, PG_RETRY_MS);
}

// Called after every normal save. Saves to Postgres at most once per debounce window.
function markPostgresDirty() {
  if (!pgActive()) return;
  pgDirty = true;
  if (pgSaveTimer || pgShuttingDown) return;
  pgSaveTimer = setTimeout(() => {
    pgSaveTimer = null;
    pgSaveNow(false);
  }, PG_SAVE_DEBOUNCE_MS);
}

// Hook into the existing save function without editing it.
const saveStorageImmediateOriginal = saveStorageImmediate;
saveStorageImmediate = function saveStorageImmediateWithPostgres() {
  saveStorageImmediateOriginal();
  markPostgresDirty();
};

async function initPostgresPersistence() {
  const url = process.env.DATABASE_URL;
  if (!url || !url.trim()) {
    console.log('[Postgres] DATABASE_URL is not set - using the local file only (data is lost on a Render redeploy).');
    return;
  }

  let Pool;
  try {
    ({ Pool } = require('pg'));
  } catch {
    pgLastError = 'The "pg" package is not installed (add it to package.json dependencies).';
    console.error('[Postgres] ' + pgLastError + ' Continuing with the local file only.');
    return;
  }

  let pool = null;
  try {
    pool = new Pool({
      connectionString: url.trim(),
      max: 3,
      idleTimeoutMillis: 30000,
      connectionTimeoutMillis: 15000,
    });
    pool.on('error', (err) => pgLogError('connection error', err));

    await pool.query(
      `CREATE TABLE IF NOT EXISTS ${PG_TABLE} (
         key text PRIMARY KEY,
         value jsonb NOT NULL,
         updated_at timestamptz NOT NULL DEFAULT now()
       )`
    );
    const res = await pool.query(`SELECT value FROM ${PG_TABLE} WHERE key = $1`, [PG_STATE_KEY]);

    if (pgStartupTimedOut) {
      console.error('[Postgres] Startup took too long; Postgres will NOT be used in this run.');
      await pool.end().catch(() => {});
      return;
    }

    if (res.rows.length > 0) {
      const snapshot = res.rows[0].value;
      const problem = validateBackupSnapshot(snapshot);
      if (problem) {
        // Never overwrite a database we cannot understand.
        pgLastError = 'The stored database snapshot looks invalid (' + problem + '). Postgres writes are DISABLED to protect it.';
        console.error('[Postgres] ' + pgLastError);
        await pool.end().catch(() => {});
        return;
      }
      pgPool = pool;
      applyBackupSnapshot(snapshot); // writes relay_data.json and reloads everything in memory
      pgLastSavedHash = crypto.createHash('sha256').update(JSON.stringify(buildBackupSnapshot())).digest('hex');
      pgLastSavedAt = Date.now();
      pgWritesAllowed = true;
      console.log(
        `[Postgres] Loaded saved state from the database: ${accounts.size} accounts, ${friendships.size} friendships, ${queuedDms.length} queued DMs.`
      );
    } else {
      pgPool = pool;
      pgWritesAllowed = true;
      if (accounts.size > 0) {
        console.log('[Postgres] The database is empty; copying the current local data into it.');
        await pgSaveNow(true);
      } else {
        console.log('[Postgres] The database is empty and there is no local data yet. It will fill as people use the relay.');
      }
    }
    pgLastError = null;
  } catch (err) {
    // Could not read the saved state: do NOT write to the database in this run,
    // otherwise an empty fresh state could overwrite good data.
    pgWritesAllowed = false;
    pgPool = null;
    pgLogError('startup failed - Postgres writes are DISABLED for this run', err);
    if (pool) await pool.end().catch(() => {});
  }
}

async function pgShutdownFlush(signal) {
  if (pgShuttingDown) return;
  pgShuttingDown = true;
  console.log(`[Relay] ${signal} received, saving before exit...`);
  try {
    if (pgSaveTimer) {
      clearTimeout(pgSaveTimer);
      pgSaveTimer = null;
    }
    if (pgActive()) {
      const deadline = Date.now() + PG_SHUTDOWN_TIMEOUT_MS;
      while (pgSaving && Date.now() < deadline) {
        await new Promise((r) => setTimeout(r, 100));
      }
      await Promise.race([pgSaveNow(false), new Promise((r) => setTimeout(r, PG_SHUTDOWN_TIMEOUT_MS))]);
    }
  } catch (err) {
    console.error('[Relay] Error during shutdown save:', pgSanitize(err && err.message));
  }
  process.exit(0);
}
process.on('SIGTERM', () => {
  pgShutdownFlush('SIGTERM');
});
process.on('SIGINT', () => {
  pgShutdownFlush('SIGINT');
});

function pgStatusForAdmin() {
  const configured = Boolean(process.env.DATABASE_URL && process.env.DATABASE_URL.trim());
  return {
    storage: pgActive() ? 'postgres' : configured ? 'file only (database NOT active - see lastError)' : 'file only',
    postgres: {
      configured,
      active: pgActive(),
      lastSavedAt: pgLastSavedAt ? new Date(pgLastSavedAt).toISOString() : null,
      pendingChanges: pgDirty,
      lastError: pgLastError,
    },
    counts: {
      accounts: accounts.size,
      friendships: friendships.size,
      sessions: sessions.size,
      queuedDms: queuedDms.length,
      queuedDmOps: queuedDmOps.length,
    },
    uptimeSeconds: Math.round(process.uptime()),
  };
}

async function startRelay() {
  await Promise.race([
    initPostgresPersistence(),
    new Promise((resolve) =>
      setTimeout(() => {
        pgStartupTimedOut = true;
        resolve();
      }, PG_STARTUP_TIMEOUT_MS)
    ),
  ]);
  // State may have been replaced by the database, so apply the optional admin reset again.
  applyAdminResetFromEnv();
  server.listen(PORT, '0.0.0.0', () => {
    console.log(`Offline Friends Relay listening on port ${PORT} (/ws and /health)`);
  });
}

// ============================================================================
// Klipy GIF HTTP Proxy (OPTIONAL - active ONLY when KLIPY_API_KEY is set)
//   GET /api/gifs/trending?page=1&limit=18
//   GET /api/gifs/search?q=<query>&page=1&limit=18
// Keeps KLIPY_API_KEY strictly server-side; never logs the key or full URL.
// ============================================================================
const GIF_RATE_LIMIT_COUNT = 30;
const GIF_RATE_LIMIT_WINDOW_MS = 60 * 1000;
const GIF_UPSTREAM_TIMEOUT_MS = 5000;
const gifRateByIp = new Map(); // ip -> timestamps[]

function gifRateAllowed(ip) {
  const now = Date.now();
  const list = (gifRateByIp.get(ip) || []).filter((t) => now - t < GIF_RATE_LIMIT_WINDOW_MS);
  if (list.length >= GIF_RATE_LIMIT_COUNT) {
    gifRateByIp.set(ip, list);
    return false;
  }
  list.push(now);
  gifRateByIp.set(ip, list);
  return true;
}

function gifSendJson(res, status, obj, cacheControl) {
  if (res.headersSent) return;
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': cacheControl || 'no-store',
  });
  res.end(JSON.stringify(obj));
}

function gifParseIntParam(raw, defaultValue, min, max) {
  if (raw === null || raw === undefined || raw === '') return defaultValue;
  if (!/^\d+$/.test(raw)) return null;
  const n = parseInt(raw, 10);
  if (!Number.isInteger(n) || n < min || n > max) return null;
  return n;
}

function isValidGifUrl(value) {
  if (typeof value !== 'string' || value.length === 0 || value.length > 1024) return false;
  try {
    const parsed = new URL(value);
    return parsed.protocol === 'https:' && parsed.pathname.toLowerCase().endsWith('.gif');
  } catch {
    return false;
  }
}

function gifNormalizeTier(container, tier) {
  if (!isPlainObject(container)) return null;
  const tierObj = container[tier];
  if (!isPlainObject(tierObj)) return null;
  const gifObj = isPlainObject(tierObj.gif) ? tierObj.gif : null;
  if (!gifObj || !isValidGifUrl(gifObj.url)) return null;
  const width =
    typeof gifObj.width === 'number' && Number.isFinite(gifObj.width) && gifObj.width > 0
      ? Math.round(gifObj.width)
      : 0;
  const height =
    typeof gifObj.height === 'number' && Number.isFinite(gifObj.height) && gifObj.height > 0
      ? Math.round(gifObj.height)
      : 0;
  return { url: gifObj.url, width, height };
}

function normalizeKlipyItems(payload) {
  let rawItems = [];
  if (payload && isPlainObject(payload.data) && Array.isArray(payload.data.data)) {
    rawItems = payload.data.data;
  } else if (payload && Array.isArray(payload.data)) {
    rawItems = payload.data;
  }

  const items = [];
  for (const item of rawItems) {
    if (!isPlainObject(item)) continue;
    const filesObj = isPlainObject(item.file) ? item.file : isPlainObject(item.files) ? item.files : null;
    if (!filesObj) continue;

    const xs = gifNormalizeTier(filesObj, 'xs');
    const sm = gifNormalizeTier(filesObj, 'sm');
    const md = gifNormalizeTier(filesObj, 'md');
    const hd = gifNormalizeTier(filesObj, 'hd');

    const preview = xs || sm || md || hd;
    const full = sm || md || hd || xs;
    if (!preview || !full) continue;

    const rawId =
      item.slug !== undefined && item.slug !== null && String(item.slug).trim().length > 0
        ? String(item.slug).trim()
        : item.id !== undefined && item.id !== null
          ? String(item.id).trim()
          : '';
    if (!rawId) continue;

    const title = typeof item.title === 'string' ? item.title.trim().slice(0, 40) : '';
    const width = full.width || preview.width || 0;
    const height = full.height || preview.height || 0;

    items.push({
      id: rawId,
      title,
      previewUrl: preview.url,
      gifUrl: full.url,
      preview_url: preview.url,
      gif_url: full.url,
      width,
      height,
    });
  }
  return items;
}

function handleKlipyHttp(req, res, url) {
  const p = url.pathname;
  if (p !== '/api/gifs/trending' && p !== '/api/gifs/search') return false;

  if (req.method !== 'GET') {
    gifSendJson(res, 405, { ok: false, error: 'Method not allowed.' });
    return true;
  }

  const apiKey = typeof process.env.KLIPY_API_KEY === 'string' ? process.env.KLIPY_API_KEY.trim() : '';
  if (!apiKey) {
    gifSendJson(res, 503, { ok: false, error: 'GIF search is not configured on this relay.' });
    return true;
  }

  const ip = adminClientIp(req);
  if (!gifRateAllowed(ip)) {
    gifSendJson(res, 429, { ok: false, error: 'Too many GIF requests. Wait a moment.' });
    return true;
  }

  const page = gifParseIntParam(url.searchParams.get('page'), 1, 1, 20);
  if (page === null) {
    gifSendJson(res, 400, { ok: false, error: 'Invalid page parameter (must be integer 1-20).' });
    return true;
  }

  const limit = gifParseIntParam(url.searchParams.get('limit'), 18, 1, 24);
  if (limit === null) {
    gifSendJson(res, 400, { ok: false, error: 'Invalid limit parameter (must be integer 1-24).' });
    return true;
  }

  let upstreamUrl;
  if (p === '/api/gifs/trending') {
    upstreamUrl =
      `https://api.klipy.com/api/v1/${encodeURIComponent(apiKey)}/gifs/trending` +
      `?page=${page}&per_page=${limit}&customer_id=offlinefriends&content_filter=medium`;
  } else {
    const rawQ = url.searchParams.get('q');
    const q = typeof rawQ === 'string' ? rawQ.trim() : '';
    if (q.length < 1 || q.length > 64) {
      gifSendJson(res, 400, { ok: false, error: 'Invalid query parameter q (must be 1-64 chars).' });
      return true;
    }
    upstreamUrl =
      `https://api.klipy.com/api/v1/${encodeURIComponent(apiKey)}/gifs/search` +
      `?q=${encodeURIComponent(q)}&page=${page}&per_page=${limit}&customer_id=offlinefriends&content_filter=medium`;
  }

  const controller = new AbortController();
  const timeout = setTimeout(() => controller.abort(), GIF_UPSTREAM_TIMEOUT_MS);

  fetch(upstreamUrl, {
    method: 'GET',
    headers: { Accept: 'application/json' },
    signal: controller.signal,
  })
    .then(async (upstreamRes) => {
      if (!upstreamRes.ok) {
        gifSendJson(res, 502, { ok: false, error: 'Could not reach Klipy right now.' });
        return;
      }
      let data;
      try {
        data = await upstreamRes.json();
      } catch {
        gifSendJson(res, 502, { ok: false, error: 'Could not reach Klipy right now.' });
        return;
      }
      const items = normalizeKlipyItems(data);
      gifSendJson(res, 200, { ok: true, items, data: items }, 'public, max-age=60');
    })
    .catch(() => {
      gifSendJson(res, 502, { ok: false, error: 'Could not reach Klipy right now.' });
    })
    .finally(() => {
      clearTimeout(timeout);
    });

  return true;
}

// Initialize storage & check admin reset env var
loadStorage();
applyAdminResetFromEnv();

const server = http.createServer((req, res) => {
  const url = new URL(req.url || '/', `http://${req.headers.host || 'localhost'}`);
  if (url.pathname === '/health') {
    res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('ok');
    return;
  }
  if (handleAdminHttp(req, res, url)) return;
  if (handleKlipyHttp(req, res, url)) return;
  res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Offline Friends Relay Server is running. Connect via WebSocket at /ws or check /health');
});

const wss = new WebSocketServer({ noServer: true });

server.on('upgrade', (request, socket, head) => {
  const url = new URL(request.url || '/', `http://${request.headers.host || 'localhost'}`);
  if (url.pathname === '/ws') {
    wss.handleUpgrade(request, socket, head, (ws) => {
      wss.emit('connection', ws, request);
    });
  } else {
    socket.destroy();
  }
});

wss.on('connection', (ws, req) => {
  const id = crypto.randomBytes(6).toString('hex');
  const forwarded = req.headers['x-forwarded-for'];
  const ip =
    (typeof forwarded === 'string' ? forwarded.split(',')[0].trim() : null) ||
    req.socket.remoteAddress ||
    '127.0.0.1';

  const session = {
    id,
    ip,
    accountId: null,
    username: null,
    sessionTokenHash: null,
    invisible: false,
    server: null,
    lastActive: Date.now(),
    dmTimestamps: [],
    caps: new Set(),
    helloReceived: false,
    pendingUsername: null,
    pendingUuid: null,
    pendingDevice: 'Minecraft',
    pendingInvisible: false,
    pendingServer: null,
    pendingChallenge: null,
    send: (data) => {
      if (ws.readyState === WebSocket.OPEN) ws.send(data);
    },
    close: () => {
      if (ws.readyState === WebSocket.OPEN) ws.close();
    },
  };

  activeClients.set(id, session);

  ws.on('message', (data) => {
    handleMessage(session, data.toString());
  });

  const cleanup = () => {
    if (!activeClients.has(id)) return;
    activeClients.delete(id);
    if (session.username && session.accountId) {
      const canonicalUser = session.username;
      const lower = canonicalUser.toLowerCase();
      const accId = session.accountId;

      const isCurrentActive =
        accountIdToClientId.get(accId) === id || usernameToClientId.get(lower) === id;

      if (accountIdToClientId.get(accId) === id) accountIdToClientId.delete(accId);
      if (usernameToClientId.get(lower) === id) usernameToClientId.delete(lower);

      if (isCurrentActive) {
        broadcastFriendUpdate(canonicalUser, false, null);
        endTrackingSessionsForUser(canonicalUser);
        stopHostSession(canonicalUser, 'host_offline');
      }
    }
  };

  ws.on('close', cleanup);
  ws.on('error', cleanup);
});

// Drop silent clients after 75 seconds
setInterval(() => {
  const now = Date.now();
  for (const [id, session] of activeClients.entries()) {
    if (now - session.lastActive > CLIENT_TIMEOUT_MS) {
      session.close();
      activeClients.delete(id);
      if (session.username && session.accountId) {
        const canonicalUser = session.username;
        const lower = canonicalUser.toLowerCase();
        const accId = session.accountId;
        const isCurrentActive =
          accountIdToClientId.get(accId) === id || usernameToClientId.get(lower) === id;
        if (accountIdToClientId.get(accId) === id) accountIdToClientId.delete(accId);
        if (usernameToClientId.get(lower) === id) usernameToClientId.delete(lower);
        if (isCurrentActive) {
          broadcastFriendUpdate(canonicalUser, false, null);
          endTrackingSessionsForUser(canonicalUser);
          stopHostSession(canonicalUser, 'host_offline');
        }
      }
    }
  }
}, 10000);

// Prune inactive tracking sessions, expired invites, join intents, and sessions every 5 seconds
setInterval(() => {
  pruneExpiredTrackSessions();
  pruneExpiredInvites();
  pruneExpiredIntents();
  pruneExpiredSessions();
  pruneExpiredQueuedDmOps();
}, 5000);

startRelay();
