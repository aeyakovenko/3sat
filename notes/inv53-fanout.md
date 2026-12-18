# INV-53 · When one broadcast serves a group

[Chain 221](domino-attack-221-inv52-1head-stride-locality-and-jump-lb.md) asks how to account for cross-head synchronization. Consider the narrower question of counting one event for each group that crosses a segment boundary. This is the [cut-net objective](https://sandialabs.github.io/Zoltan/ug_html/ug_alg_phg.html) over a restricted family of cyclic partitions.

Let L > 0 divide S with S ≥ 2L. At offset r in 0,…,L−1 the owner of x is ((x−r) mod S) div L. A group consists of a source x and a list of targets. Its charge is one if any target has a different owner. Charge separately for distinct versions of a value. One broadcast must be able to serve every remote recipient of that version.

Take shortest signed displacements from x to each target, breaking antipodal ties clockwise. Let l and h be the largest counterclockwise and clockwise lengths, each clipped at L, with empty maxima zero. In a segment where x has local coordinate p, all targets fit precisely when l ≤ p and p+h < L. Thus the bad offsets form the residues of x−l+1 through x−l+min(L,l+h), inclusive, modulo L.

[The Lean proof](../lean/INV53Fanout.lean) establishes this compression pointwise in INV53.Fanout.reduce. INV53.Fanout.aggregate proves that the sum of charges across all L shifts is the sum of min(L,l+h) over groups. The [Python audit](../audits/inv53_fanout.py) checks the difference-array implementation against explicit partitions. It tests every source and target subset for 2 ≤ S ≤ 10 and every allowed L. Empty targets, wraparound, antipodes and saturation are included.

On S=4, L=2, take groups 0→[1,1,1], 1→[2], 3→[0]. Charging each request gives [2,3]. Charging each split group gives [2,1]. The choice reverses. A count alone cannot tell whether the first three requests carry the same value.

The grouping is public and fixed before choosing the offset. Actual communication can depend on side information, message order, the network and changes to values. No lower bound for RAM computations or SAT follows.
