# INV-52: checking a compact execution witness

[Chain 221](domino-attack-221-inv52-1head-stride-locality-and-jump-lb.md) proposes cutting a busy segment into blocks. What must a checker verify when a cut falls exactly on a return to the segment?

[INV52Replay.lean](../lean/INV52Replay.lean) proves a characterization for the one-head model. The file uses Lean 4.19.0 with its default prelude. Run from the repository root:

```sh
lean -DwarningAsError=true lean/INV52Replay.lean
```

## Contract

Fix a nonempty cyclic RAM of S 64-bit words, a positive segment length L dividing S, a shift in [0,L), a program, an initial control and initial RAM. Instructions move the head before the effect. An entry records the time, post-move address and incoming registers. The last effect has no lookahead move.

The input witness contains the first entry for nonempty code, an entry at every ownership change, a terminal control, and an ordered list of internal snapshots for each segment. Each snapshot contains control **and** the L local words. The segment and local ordinal follow from the list and cap. An empty program has no visits, unchanged control and unchanged RAM.

The main theorem, `INV52.Schedule.exact_blocks`, says that block checking accepts a proposed witness and final memory exactly when all three conditions hold:

1. The cap is positive.
2. The witness equals the canonical projection of the flat execution.
3. The claimed final RAM equals the result of that execution, including untouched segments.

The checker builds queues using only the program, initial control, layout and sparse ledger. The expanded control trace occurs on the specification side. The equivalence also covers malformed typed ledgers. In particular, an unconsumed suffix forces rejection.

## A cut at a return

Take S = 8, L = 2, shift 0, cap 1, RAM initially equal to the addresses, and one zero register. Store 9 at address 1, jump and load from 4, then jump and load from 1. Both jump operands use the same register, so the immediate selects the address.

Segment 0 must resume with address 1, register 4 and local RAM [0,9]. The final load returns 9. Replacing the register in both the return entry and the cut would pass a comparison confined to those two values. The outgoing segment checks the entire handoff against its computed result.

## Proof guide

All names below are under `INV52`.

- `SubSlabs.checked_iff` relates deterministic replay to a unique list of internal states at a fixed partition.
- `GlobalRAM.prefix_inv` reconstructs every memory prefix with lookahead into the actual suffix.
- `Compact.exact_witness` proves the sparse-ledger characterization by local scans. `Compact.cut_count` gives zero cuts on an empty segment and floor((N−1)/cap) for N positive active steps.
- `Schedule.schedule_iff` removes idle scans by joint induction. It does not assume an ordered ledger. The separate `skip_ordered` shortcut requires strictly increasing future timestamps. Dropping stale records blindly would erase evidence of an error.
- `Schedule.cut_link` checks the physical snapshot at a due boundary. The logical chain state also tracks the local ordinal and remaining cut list. Those are verifier bookkeeping.
- `Schedule.block_iff` combines scheduling with the partition theorem.

## Snapshot memory budget

Write T for program length and K for the number of internal snapshots across all segments. Each effect belongs to exactly one segment (`Budget.total_jobs`). Charging cap effects per internal cut gives K · cap ≤ T (`Budget.snapshot_budget`).

With P > 0, S/L = P² and T ≤ P · cap, `Budget.memory_budget` gives K ≤ P and K · L ≤ S/P. This counts only the local RAM words in snapshots. Control fields, ledger entries and the terminal record cost extra.

Choose a positive cap at least ceil(T/P). Rounding down can break the bound. With S = 9, L = 1, P = 3 and five effects in one segment, cap = 1 needs four cuts. The RAM component then costs four words, exceeding S/P = 3. With cap = 2 it costs two.

## Scope

The cap bounds active effects per block. Routing, return linkage, storage and witness access have separate costs. Crossings can be linear in program length. The formal model uses classical reasoning, and its equivalence does not certify the Python implementation, a time bound for a branch, or a 3-SAT lower bound.
