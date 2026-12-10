//! Adversarial tests against the built market.so / treasury.so (DESIGN.md §10).
//! Reuses the main harness (Chain, Market, Bounty, post_*, award, submit, contribute, ...).
//! Run: REDTEAM=1 cargo run --release --manifest-path tests/Cargo.toml   (prints lines prefixed "RT").

use super::*;
use super::vaults::{contribute, lean_wallet, canonical, post_canonical_sol_ix, refund_contribution_ix};

fn st(c: &Chain, b: &Address) -> u8 { c.data(b)[8] }
fn u64at(c: &Chain, b: &Address, o: usize) -> u64 { u64::from_le_bytes(c.data(b)[o..o + 8].try_into().unwrap()) }
fn gone(c: &Chain, a: &Address) -> bool { c.lamports(a) == 0 }

/// Token-2022 CloseAccount (tag 9): account (w), destination (w), owner (s).
fn close_ix(account: &Address, dest: &Address, owner: &Address) -> Instruction {
    Instruction { program_id: TOKEN_2022,
        accounts: vec![meta(*account, false, true), meta(*dest, false, true), meta(*owner, true, false)],
        data: vec![9] }
}

// --------------------------------------------------------------------------------------------
// VERIFY: a config change by the admin does NOT alter the terms of already-open bounties.
// --------------------------------------------------------------------------------------------
fn f2_existing_terms_frozen(r: &mut Report, c: &mut Chain) {
    let m = market(c, None); // DELAY=2d, GRACE=7d
    let t = c.now();
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, t + DAY, SOL).unwrap();
    let sp = b.sponsor.pubkey();
    // the bounty's stored terms
    let (exp0, grace0, delay0) = (u64at(c, &b.key, 184), u64at(c, &b.key, 192), u64at(c, &b.key, 200));

    // admin slashes grace/delay/term to 1 second for FUTURE bounties
    c.send(&[set_config_ix(c, &m.admin.pubkey(), &m.config, &m.admin.pubkey(), &m.checker.pubkey(), &m.fee_vault, DELAY, 1)], &[&m.admin]).unwrap();
    r.check("RT-F2 the open bounty's stored delay/grace/expiry are unchanged by SetConfig",
        u64at(c, &b.key, 184) == exp0 && u64at(c, &b.key, 192) == grace0 && u64at(c, &b.key, 200) == delay0
            && grace0 == GRACE && delay0 == DELAY, String::new());

    // 2s past expiry: the admin's new 1s grace would make it refundable, but the bounty keeps its own 7d grace
    c.set_now(t + DAY + 2);
    r.refused("RT-F2 not refundable yet: the bounty uses its own 7-day grace, not the admin's new 1s",
        c.send(&[refund_sol_ix(c, &b.key, &sp, false)], &[]), &custom(4));
    c.set_now(t + DAY + GRACE + 1);
    r.ok("RT-F2 refundable only after the bounty's own expiry + grace", c.send(&[refund_sol_ix(c, &b.key, &sp, false)], &[]));
}

// --------------------------------------------------------------------------------------------
// COVERAGE: receipt binding — a receipt of bounty A cannot be used against bounty B,
// and a receipt cannot be refunded twice.
// --------------------------------------------------------------------------------------------
fn f3_receipt_binding(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let (wa, wb) = (c.wallet(), c.wallet());
    let ba = post_sol(c, &m, wa, t + DAY, SOL).unwrap();
    let bb = post_sol(c, &m, wb, t + DAY, SOL).unwrap();
    let alice = c.wallet();
    let ra = contribute(c, &m, &ba, &alice, None, 5 * SOL).unwrap();
    c.set_now(t + DAY + GRACE + 1);
    // settle A's receipt against B
    r.refused("RT-F3 a receipt of bounty A cannot be settled against bounty B",
        c.send(&[refund_contribution_ix(c, &bb.key, &ra, &alice.pubkey())], &[]), &custom(19));
    // legitimate refund, then a second attempt
    r.ok("RT-F3 the receipt refunds once against its own bounty", c.send(&[refund_contribution_ix(c, &ba.key, &ra, &alice.pubkey())], &[]));
    r.refused("RT-F3 a second refund of the same receipt is refused (zeroed / gone)",
        c.send(&[refund_contribution_ix(c, &ba.key, &ra, &alice.pubkey())], &[]), "");
}

// --------------------------------------------------------------------------------------------
// COVERAGE: canonical re-use — a stale receipt cannot survive to a re-posted canonical vault,
// because the bounty account cannot be closed while a receipt names it.
// --------------------------------------------------------------------------------------------
fn f4_canonical_reuse(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let hashes = [[0xA1u8; 32], [0xB2; 32], [0xC3; 32], [0xD4; 32]];
    let (addr, _bump) = canonical(c, &m.config, 0, &hashes);
    let sponsor = c.wallet();
    // rent to the canonical address, then Post (program allocates it)
    c.send(&[c.transfer(&sponsor.pubkey(), &addr, rent(BOUNTY)), post_canonical_sol_ix(c, &sponsor.pubkey(), &m.config, &hashes)], &[&sponsor]).unwrap();
    let b = Bounty { key: addr, sponsor, vault: Address::default(), vault_auth: Address::default(), bump: 0, refund_to: addr, refund_owner: addr };
    let alice = c.wallet();
    let ra = contribute(c, &m, &b, &alice, None, 3 * SOL).unwrap();
    c.set_now(t + TERM + GRACE + 1); // canonical expiry = post + term
    // sponsor's part first (-> REFUNDING); the bounty cannot close while the receipt is live
    c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), false)], &[]).unwrap();
    r.check("RT-F4 while a receipt names the canonical vault it stays on chain (not closed, cannot be re-posted)",
        !gone(c, &addr) && u64at(c, &addr, 448) == 1, String::new());
    r.refused("RT-F4 re-posting the canonical vault while it still exists is refused (magic present)",
        { let w = c.wallet(); let ix = post_canonical_sol_ix(c, &w.pubkey(), &m.config, &hashes); c.send(&[ix], &[&w]).map(|_| vec![]) }, "AccountAlreadyInitialized");
    // only after the receipt is settled and the close can the address be reused
    { let ix = refund_contribution_ix(c, &addr, &ra, &alice.pubkey()); c.send(&[ix], &[]).unwrap(); }
    c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), false)], &[]).unwrap();
    r.check("RT-F4 after the last receipt is settled the close deletes the record (no stale receipt can remain, re-post is a fresh allocation)",
        gone(c, &addr), String::new());
}

pub fn run(r: &mut Report, c: &mut Chain) {
    println!("\n==================== RED TEAM ====================");
    // (F1, the $LEAN payee lock, is fixed: its scenario with the opposite outcome is vaults.rs reachable_tests)
    f2_existing_terms_frozen(r, c);
    f3_receipt_binding(r, c);
    f4_canonical_reuse(r, c);
    println!("==================== END RED TEAM ====================\n");
}
