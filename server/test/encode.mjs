// Account images from fields, the inverses of market.js's decoders: the tests' fake chain.
import { key, BOUNTY_SIZE, CONFIG_SIZE, RECEIPT_SIZE, TREASURY_SIZE, BOUNTY_RENT, OPEN, SOL, V1, V2 } from "../../web/src/market.js";

const k = (v) => (v == null ? new Uint8Array(32) : key(v));
const image = (size, magic, fill) => { const b = new Uint8Array(size), d = new DataView(b.buffer); b.set(new TextEncoder().encode(magic)); fill(b, d, (o, v) => b.set(k(v), o)); return b; };

/** A v2 bounty; with `v1: true` a superseded program's (448 bytes, no receipts). */
export const encodeBounty = (f) => image(f.v1 ? V1.BOUNTY_SIZE : BOUNTY_SIZE, f.v1 ? V1.BOUNTY_MAGIC : "LPMBNTY2", (b, d, put) => {
  b[8] = f.state ?? OPEN; b[9] = f.kind ?? SOL; b[10] = f.vaultBump ?? 0; d.setUint32(12, f.submissions ?? 0, true);
  if (!f.v1) { d.setBigUint64(448, BigInt(f.receipts ?? 0), true); d.setBigUint64(456, BigInt(f.contributed ?? 0), true); }
  put(16, f.config); put(48, f.sponsor); put(80, f.refundOwner ?? f.sponsor); put(112, f.vault); put(144, f.feeVault);
  d.setBigUint64(176, BigInt(f.base ?? BOUNTY_RENT), true); d.setBigUint64(184, BigInt(f.expiry), true);
  d.setBigUint64(192, BigInt(f.grace ?? 0), true); d.setBigUint64(200, BigInt(f.delay ?? 0), true);
  put(208, f.programId); put(240, f.buildHash); put(272, f.statementHash); put(304, f.envHash);
  put(336, f.winner); put(368, f.commitment); put(400, f.verdictHash);
  d.setBigUint64(432, BigInt(f.awardTime ?? 0), true); d.setUint32(440, f.awardIndex ?? 0, true);
});
export const encodeReceipt = (f) => image(RECEIPT_SIZE, "LPMRCPT1", (b, d, put) => { put(8, f.bounty); put(40, f.contributor); d.setBigUint64(72, BigInt(f.amount), true); });
/** A config of today (v3); with `v1: true` or `v2: true` a superseded program's. */
export const encodeConfig = (f) => image(f.v1 ? V1.CONFIG_SIZE : f.v2 ? V2.CONFIG_SIZE : CONFIG_SIZE, f.v1 ? V1.CONFIG_MAGIC : f.v2 ? V2.CONFIG_MAGIC : "LPMCONF3", (b, d, put) => {
  if (!f.v1) { d.setBigUint64(200, BigInt(f.minSol ?? 0), true); d.setBigUint64(208, BigInt(f.minLean ?? 0), true); d.setBigUint64(216, BigInt(f.term ?? 7776000), true); }
  put(8, f.admin); put(40, f.checker); put(72, f.feeVault); put(104, f.leanMint); b[136] = f.leanDecimals ?? 6;
  d.setBigUint64(144, BigInt(f.delay), true); d.setBigUint64(152, BigInt(f.grace), true);
  put(160, f.nextChecker); d.setBigUint64(192, BigInt(f.nextFrom ?? 0), true);
  if (!f.v1 && !f.v2) { b[137] = f.canonBump ?? 255; put(224, f.nextAdmin); d.setBigUint64(256, BigInt(f.adminFrom ?? 0), true); put(264, f.canonBase); d.setUint32(140, Number(f.hold ?? 0), true); }
});
export const encodeTreasury = (f) => image(TREASURY_SIZE, "LPMTRSY1", (b, d, put) => {
  for (const [o, v] of [[8, f.admin], [40, f.buybackAuthority], [72, f.marketProgram], [104, f.ammProgram], [136, f.pool], [168, f.wsol], [200, f.leanAcct], [232, f.leanMint], [304, f.marketConfig]]) put(o, v);
  b[264] = f.authBump ?? 255; b[265] = f.leanDecimals ?? 6;
  d.setBigUint64(272, BigInt(f.base), true); d.setBigUint64(280, BigInt(f.maxIn), true); d.setBigUint64(288, BigInt(f.interval), true); d.setBigUint64(296, BigInt(f.lastBuyback ?? 0), true);
});
