# INV-53. Finite packet capacity on the ring

Fix each value version and its target list before choosing a cyclic segment offset.
For a version with m remote target slots, charge ceil(m/b) packets of b slots
each. Repetitions consume slots. Deduplicate within each list first to charge
distinct addresses. Versions cannot pool slots. A capacity of one gives a
per-target charge. Once b covers every list we recover one charge per split
version. This is a cost model. No lower bound on communication, machines or
3-SAT follows.

## The best offset can return

On a ring of six words with segment width two, take source zero for each of
three versions with targets [1,2,3,4], [5,2,3] and [1,2].

| b | offset 0 | offset 1 |
|---|---|---|
| 1 | 7 | 8 |
| 2 | 5 | 4 |
| 3 | 3 | 4 |
| 4 or more | 3 | 3 |

In fact [Capped.realize](../lean/INV53Capped.lean) realizes any prescribed
integer differences cost(0) − cost(1) at b=1,...,n on any even S ≥ n+3, with
ties thereafter. The lists have distinct in-range targets within each version.
For m from n down to 1, append fresh versions with common targets 2,...,m+1.
Add either S−1 or 1 as the remaining target. Each copy changes the gap at b=m
by +1 or −1, respectively, leaving all larger capacities unchanged.

## All offsets for one capacity

Let L divide S and 0 < 2L ≤ S. Compute the counts at zero. For each slot
with circular distance strictly between zero and L, orient the shorter arc
from u to v. The split indicator changes by +1 on entering offset (u+1) mod L
and −1 on entering (v+1) mod L. All other indicators are constant. Ignore events
at zero. At each update replace one version's old charge with its new charge.
Read the total after all events at that offset.

[Sweep.all_prices](../lean/INV53Sweep.lean) proves the functional recurrence
equals recomputation from segment owners for every positive capacity, including
empty lists and repeated slots. Transition r to r+1 uses bucket r in Lean.
[The Python audit](../audits/inv53_capacity.py) indexes events by destination
offset instead. Its sparse implementation uses O(L + groups + slots) word
operations and storage with unit-cost arithmetic. The Lean definition specifies
buckets extensionally. The sparse representation and cost bound are outside
the Lean proof. The audit checks all single-source subsets through S=10
against explicit partitions and all ternary gap vectors through length eight.
