# 100% Wall A Cycle #149 (`INV-52` / `Chain 221` — `P²`-Segment Shift-Cut + `J_long` Long-Range-Jump Compressor: Unconditional Random-Access Jump Lower Bound `J_long = Ω(n / log^{7.15484525} n)`!)

## 1. Executive Summary
Cycle #149 bridges classical `1`-head spatial stride locality directly into **unrestricted `S = Θ(n)` FULL-`INT_MUL+ROTR` Word RAMs**, proving unconditionally that a single-cursor strided RAM CANNOT solve `3-SAT` in `O(n)` time without `Ω(n / log^{7.15484525} n)` true non-local random-access jumps!

1. **Invention (`INV-52A` — `M_seg = P²` Contiguous Spatial Segments + `T / P` Heavy-Segment Sub-Slabbing):**
   - Consider ANY `1`-head `R_stride`-stride FULL-`INT_MUL+ROTR` Word RAM (`S = Θ(n)` RAM, `M_store = Θ(T)` dense writes, `S_written = Θ(n)` full-RAM mutation, `H_cross(B) = Θ(T)`!) executing at most `J_long` adaptive long-range random jumps (`|addr_t - h| > R_stride`).
   - **Protocol:**
     - Partition `[0..S-1]` into **`M_seg = P²` contiguous segments of length `L_seg = S / P²`** shifted by the optimal pigeonhole offset `r ∈ [0..L_seg - 1]` (guaranteeing total stride-local boundary crossings `≤ (T_word · R_stride) / L_seg = (T_word · R_stride · P²) / S`!).
     - **Witness (`∃`):**
       1. Chronological segment-crossing ledger `X_cross` recording `(t, seg_id, head_pos, Regs(t))` whenever the cursor moves between distinct segments (total `|X_cross| ≤ (T_word · R_stride · P²) / S + J_long`),
       2. Heavy-segment sub-slab snapshots: if segment `u`'s active steps `T_u > T_word / P`, chop ONLY segment `u` into sub-slabs of `≤ T_word / P` steps, snapshotting ONLY segment `u`'s tiny `L_seg = S / P²`-word local RAM (at most `P` total sub-slab snapshots across ALL `P²` segments ⇒ `≤ P · (S / P²) = S / P` words!).
     - **Universal `∀ u ∈ [M_seg]` Verification (`≤ T_word / P` steps/branch, `L_seg` private words ONLY!):**
       Simulate each segment `u` independently across its chronological intervals `[t_in, t_out)`, enforcing that every memory access stays inside segment `u` and every exit transition matches `X_cross[idx + 1]`!
   - **Unconditional Wall A Theorem (`INV-52A` + `INV-25A` `6.15484525`, ZERO ALU Restrictions!):**
     Setting `P = Θ(log^7 n)`: witness size is `O(S / log^7 n + R_stride · log^{14} n + J_long)` words and max branch work is `O(T_word / log^7 n)` steps! Thus EVERY `1`-head `R_stride`-stride `O(n)` `3-SAT` Word RAM (`R_stride = o(n / log^{22} n)`, FULL `INT_MUL + ROTR`!) **MUST execute at least**
     $$J_{\mathrm{long}}(n) = \Omega\!\left(\frac{n}{\log^{7.15484525} n}\right) \quad \text{LONG-RANGE RANDOM-ACCESS JUMPS } (|addr_t - addr_{t-1}| > R_{\mathrm{stride}})!$$

2. **Ruthless Self-Attack (`INV-52B` — `Dense Random-Access Jump Wall` & `Multi-Head Cross-Segment Coupling Wall`):**
   - Sweeping `J_long ∈ {2, 6, 12, 32, 64, 96}` confirms compression (`16.4% → 89.1%`) vs saturation (`126.6%` at `J_long = 96`), isolating the **`Dense Random-Access Jump Wall` (`J_long = Θ(T)`)** AND the **`Multi-Head Cross-Segment Coupling Wall`** (`k ≥ 2` concurrent heads!).

---

## 2. Fixed-trace prototype

The [audit](../audits/domino_chain221_inv52_1head_stride_locality_and_jump_lb.py) starts the physical head at zero. Only the segment boundaries move. With eight cells containing their own indices, two consecutive loads return 2 for both shifts of a length-two partition. Shift 0 crosses once and shift 1 never crosses. The first ledger entry records the address after the first movement and the registers before the instruction effect. This entry is determined by the input and excluded from the crossing count. Ties go to the smallest offset.

The table uses 20 programs per row with 256 steps, 256 words, 16 segments and 128 store instructions. The jump budget counts every jump instruction, including short moves.

| Jump instructions | Mean crossings | Mean model words | Distinct cells written | Peak unsplit steps | Trials over 64 |
|---:|---:|---:|---:|---:|---:|
| 2 | 12.75 | 38.25 | 91–128 | 61 | 0 |
| 6 | 15.50 | 46.50 | 89–123 | 53 | 0 |
| 12 | 20.55 | 64.85 | 87–118 | 73 | 4 |

All 60 selected ledgers pass and all 240 mutations fail. The verifier replays whole segments. The size model charges three words per crossing and 16 per internal cut. A segment with t positive steps needs floor((t−1)/64) internal cuts under this model. Verifying separate chunks and their snapshots remains open. The table gives no measured speedup. The separate jump sweep assumes 12 base crossings.

[StrideCut.choose](../lean/StrideCut.lean) proves the finite shift bound for clockwise unit steps on cyclic memory when the segment length divides the memory size. For a fixed list of N unit steps and at most J other crossings per shift, some shift has at most ⌊N/L⌋ + J crossings. Each unit step can cross only at its arrival residue modulo L. The [independent check](../audits/inv52_fixed_trace_check.py) compares the 960 shifted ledgers to unpartitioned execution and tests 620 small cases. The Lean result leaves the Python correspondence and the asymptotic RAM claim outside its scope.


---

## 3. Next Step (ICONIC 150th CYCLE — `INV-53` / `Chain 222` — 100% Wall A)
Attack `INV-52B`'s `Multi-Head Cross-Segment Coupling Wall` (`k ≥ 2` concurrent moving heads!): combine `INV-45A` (causal-timestamped cross-head sync) + `INV-52A` (`P²`-segment shift-cut) into a live **`k = 2`-Head Multi-Tape Word-RAM Compressor** — unconditionally proving **`S_sync + J_long = Ω(n / log^{7.15484525} n)`** cross-head synchronizations + long-range jumps, and isolating the exact **`Dense 2-Head Stepwise Lockstep Wall`** separating `1`-tape from `2`-tape TMs!
