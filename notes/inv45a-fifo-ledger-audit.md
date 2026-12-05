# INV-45A: causal message accounting does not imply FIFO

The [reference execution](../audits/domino_chain212_inv45_multicore_numa_interconnect_traffic_lb.py)
uses FIFO queues keyed by (source, destination). The original branch checker
checked send and receive times and matched outgoing payloads, but did not check
that receives on a channel consume sends in order.

| Ledger | Receive at t=2 | Receive at t=3 | Claimed final r0 | Original verifier | Patched |
| --- | --- | --- | --- | --- | --- |
| True FIFO execution | 11 from t=0 | 22 from t=1 | 22 | Accept | Accept |
| Swapped pairing | 22 from t=1 | 11 from t=0 | 11 | Accept | Reject |

Both ledgers have the same sends and payloads, and every send is strictly earlier
than its paired receive. The receivers overwrite r0 with each result, so the
incorrect pairing changes the final state. This is a failure of the original
prototype's soundness for its declared FIFO semantics, not a causal cycle.

In receive order, require strictly increasing send times **per source** at each
receiver. Different channels stay independent. The change adds one comparison
and one last-send bookkeeping entry per receiving source (no witness fields).
The [Lean proof](../lean/Inv45FifoLedger.lean) checks that a timestamp-ordered
permutation of actual sends is unique: under exact per-channel accounting,
the additional check forces the true ordered sends and hence their payloads.
It proves the channel-ordering lemma, not the Python integration or the
asymptotic lower bound. The existing causal-induction lemma assumes the
source/send-time map used for its reference trajectory; it does not establish
that an arbitrary timestamp ledger selects the FIFO map.

This matters for [INV-53](domino-attack-221-inv52-1head-stride-locality-and-jump-lb.md)
if the new verifier inherits FIFO channels. If it defines different channel
semantics, it needs to state and verify those instead. Separately, the branch
prototype still scans and sorts the full ledger to extract local records;
the reported local program steps do not include that work.

Checks at upstream base `33e94a056031fc22967346cd5bc6ea477d7ba07d`:

```sh
lean -DwarningAsError=true lean/Inv45FifoLedger.lean
python3 audits/domino_chain212_inv45_multicore_numa_interconnect_traffic_lb.py
```

The existing audit retains 60/60 honest traces and rejects its original
300/300 negative fixtures. New regressions cover the causal same-channel swap
and a valid receive sequence going backwards in send time across distinct
channels. Lean uses repository-pinned 4.19.0; no admitted proofs or custom axioms.
