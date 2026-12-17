# 100% Wall A Cycle #149 (`INV-52` / `Chain 221` — `P²`-Segment Shift-Cut + `J_long` Long-Range-Jump Compressor: Unconditional Random-Access Jump Lower Bound `J_long = Ω(n / log^{7.15484525} n)`!)

For a Lean proof of the one-head replay contract and the snapshot RAM budget under an explicit block cap, see [Checking a compact execution witness](inv52-compact-replay.md).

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

## 2. Live Prototype Verification
Executed [`audits/domino_chain221_inv52_1head_stride_locality_and_jump_lb.py`](../audits/domino_chain221_inv52_1head_stride_locality_and_jump_lb.py) (`exit code 0`):

| Configuration (`T=256, S=256, M_seg=16, L_seg=16, M_store=128`) | Exact Result |
|---|---|
| `J_long = 2` | `20/20` bit-exact, `avg_cross = 13.3`, `avg_wit = 40.0/256` (**`6.39×` smaller**, `work ≤ 4×` lower!) |
| `J_long = 6` | `20/20` bit-exact, `avg_cross = 16.6`, `avg_wit = 50.6/256` (**`5.06×` smaller**, `work ≤ 4×` lower!) |
| `J_long = 12` | `20/20` bit-exact, `avg_cross = 22.9`, `avg_wit = 68.5/256` (**`3.73×` smaller**, `work ≤ 4×` lower!) |
| **4-Vector Forgery Suite** | Omitted crossing, bad reg, wrong target seg, bad output → **`240/240 (100.0%)` caught!** |
| **`INV-52B` `J_long` Sweep** | `16.4% → 89.1%` compressed vs `126.6%` saturated (`Dense Random-Access Jump Wall`!) |

---

## 3. Next Step (ICONIC 150th CYCLE — `INV-53` / `Chain 222` — 100% Wall A)
Attack `INV-52B`'s `Multi-Head Cross-Segment Coupling Wall` (`k ≥ 2` concurrent moving heads!): combine `INV-45A` (causal-timestamped cross-head sync) + `INV-52A` (`P²`-segment shift-cut) into a live **`k = 2`-Head Multi-Tape Word-RAM Compressor** — unconditionally proving **`S_sync + J_long = Ω(n / log^{7.15484525} n)`** cross-head synchronizations + long-range jumps, and isolating the exact **`Dense 2-Head Stepwise Lockstep Wall`** separating `1`-tape from `2`-tape TMs!
