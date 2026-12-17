# INV-52 · Scoring every shift of a fixed cyclic trace

[Chain 221](domino-attack-221-inv52-1head-stride-locality-and-jump-lb.md) uses a
spatial shift to limit crossings. The same shift changes segment loads.
For example, on four cells with width two, heads [0,1] and a one-effect
cap, shift 0 has no crossing and one internal cut. Shift 1 has one crossing
and no cut. With weights 1 and 2, shift 1 costs less but exceeds the
floor of the mean crossing count. The choice depends on the constraint.

Run the standalone [Lean model](../lean/INV52ShiftGrid.lean) and the
[finite regression](../audits/inv52_all_shifts.py) from the repository root.

```sh
lean -DwarningAsError=true lean/INV52ShiftGrid.lean
python3 -B audits/inv52_all_shifts.py
```

## Contract

Take T effect-time addresses in [0,S), fixed before choosing the shift.
Assume S and L positive, L dividing S, and block cap C positive.
For each r in [0,L), classify h by floor(((h+S-r) mod S)/L).

* X counts changes between consecutive owners. There is no charge for
  entering the initial segment.
* For each segment with N visits, add floor(max(N−1,0)/C) to K.
  A cut occurs only before another effect.
* For S ≥ 2L, summing X over all shifts gives the sum of min(L,d) over
  consecutive pairs, where d is the shorter circular distance. A pair at
  distance d < L is separated precisely at the d arrival residues along
  the short arc. For S=L every X is zero. See `JointShift.crossings` and
  `singleBank`. The related line-grid separation probability is classical
  ([Rahimi and Recht, §4](https://papers.neurips.cc/paper/3182-random-features-for-large-scale-kernel-machines.pdf#page=4)).

## Computing the columns

Orient the short arc from a. Set u = a mod L + 1 and v = u + min(L,d).
For each pair with S > L, the indicator of changing owners at r is

    1 + [r ≥ u] − [r ≥ min(L,v)] − [r ≥ max(0,v−L)].

Two nonnegative difference arrays receive the four marks. Their prefix
sums yield X. For K, increment the histogram at h and h+S. Slide a
width-L window over the S starts in that doubled histogram. The window
at start L·j+r counts visits to segment j of shift r. Charge it to K(r)
before removing the outgoing cell and adding the incoming one.

`FastGrid.exact_grid` proves both columns equal direct enumeration.
`FastGrid.selects` proves equality of three choices, breaking remaining
ties by smallest shift. The keys are (X,K), (αX+βK,X), or the latter
restricted to X ≤ floor(mean X). The weights are natural numbers.

## Accounting

The grid counts T histogram iterations, max(T−1,0) marking iterations,
L prefix steps and S window steps. `FastGrid.footprint` counts 2S+4L+3
logical cells in the five arrays. `linear_grid` bounds their sum with
the iteration count by 2T+8S+3. Selection adds a linear pass over L
entries, plus a sum for the constrained rule.

This gives O(T+S) counter work with constant-time indexed reads, writes
and arithmetic on counters wide enough for all intermediate values.
The formal bound counts model iterations and logical cells. Lean heap
allocation, persistent array copying, bit complexity, trace generation,
witness serialization and replay are outside this bound. The Python
comparison checks finite cases only. No SAT lower bound follows here.
