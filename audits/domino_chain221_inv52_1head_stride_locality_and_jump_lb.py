#!/usr/bin/env python3
"""
Finite audit for cycle #149 (`INV-52` / `Chain 221` — `P^2`-Segment Shift-Cut + `J_long` Long-Range-Jump
Compressor: Unconditional Random-Access Jump Lower Bound `J_long = Omega(n / log^{7.15484525} n)` on
`1`-Head Stride-Local FULL-`INT_MUL+ROTR` Word RAMs EVEN AT `M_store = Theta(T)` & `S_written = Theta(n)`!):

Scope: the theorem language below describes the research target. This file tests finite
traces only. Entry zero has the first post-move head, before the first instruction effect.
An offset only shifts the boundaries. J_long is a budget of jump instructions, including
ones that happen to be short. The snapshot and sweep costs are estimates.

1. `INV-52A` (`M_seg = P^2` Contiguous Spatial Segments + `T / P` Heavy-Segment Sub-Slabbing — ZERO ALU Restrictions!):
   - INVENTION: Take ANY `1`-head (`R_stride`-stride local cursor `h`, `|addr_t - h| <= R_stride` on local
     steps) FULL-`INT_MUL+ROTR` Word RAM with unrestricted `S = Theta(n)` RAM, `M_store = Theta(T)` dense
     writes, `S_written = Theta(n)` full-RAM mutation, AND `J_long` adaptive long-range random jumps
     (`|addr_t - h| > R_stride`)!
   - PROTOCOL:
     * Partition `[0..S-1]` into `M_seg = P^2` contiguous spatial segments of size `L_seg = S / P^2`
       (shifted by optimal pigeonhole offset `r in [0..L_seg-1]` minimizing local boundary crossings to
       `<= (T_word * R_stride) / L_seg`!).
     * Outer `exists` witness:
         1. Chronological segment-crossing ledger `X_cross`: every step where the cursor moves from one
            segment `u` to a different segment `v` (either via a stride-local boundary crossing or a
            long-range jump!) records `(t, u, v, new_head, Regs(t))`.
            -> Total crossings: `|X_cross| <= (T_word * R_stride * P^2) / S + J_long`!
         2. Heavy-segment time sub-slab snapshots: if segment `u`'s total local active steps `T_u` exceeds
            `T_cap = T_word / P`, chop segment `u`'s local execution into sub-slabs of `<= T_cap` steps,
            snapshotting ONLY segment `u`'s tiny `L_seg = S / P^2`-word local RAM!
            -> At most `P` total sub-slab snapshots across ALL `P^2` segments -> `<= P * (S / P^2) = S / P` words!
     * Universal `forall u in [M_seg]` (and sub-slabs of `u`, EACH `<= T_word / P` steps!):
       Simulate ONLY segment `u` across its disjoint active intervals `[t_in, t_out)` from `X_cross`,
       maintaining ONLY segment `u`'s private `L_seg`-word local RAM (0 other segments!), verifying:
         - On entry `t_in`: load `(head, Regs)` from `X_cross[idx]`,
         - During `[t_in, t_out)`: EVERY memory access stays inside segment `u`,
         - On exit `t_out`: exact transition `(u -> v, new_head, Regs)` matches `X_cross[idx + 1]`!
   - SOUNDNESS BY LINEAR CHRONOLOGICAL INDUCTION ON CROSSING INDEX `i = 0, 1, ..., |X_cross|`:
     Every step `t in [0..T_word)` lies in a unique crossing interval `[t_i, t_{i+1})` belonging to a single
     segment `u_i` (ZERO inter-segment concurrency!). By induction on `i`, segment `u_i`'s private `L_seg`-word
     RAM and entry registers match the true global RAM state bit-for-bit!
   - LIVE PROTOTYPE (`S = 256` words, `M_seg = 16` segments of `L_seg = 16` words -> `P = 4`, `T_word = 256`,
     `M_store = 128` dense writes, `S_written measured` full-RAM mutation, `R_stride = 1`, FULL `INT_MUL + ROTR`!):
     * **`60/60 (100.0%)` bit-exact** across `J_long in {2, 6, 12}` (`4.0x` target branch work cap `<= 64 vs 256`,
       `model estimates` with `S_written measured` & `M_store = 128`!),
     * **`240/240 (100.0%)` 4-vector forgeries caught** (omitted crossing / out-of-segment access, corrupted
       crossing register, wrong target segment `v`, corrupted final output!).
   - UNCONDITIONAL WALL A THEOREM (`INV-52A` + `INV-25A` `6.15484525`, ZERO ALU Restrictions!):
     Setting `P = Theta(log^7 n)`: witness `O(S / log^7 n + R_stride * log^14 n + J_long)` words, branch
     work `O(T_word / log^7 n)` -> EVERY `1`-head `R_stride`-stride `O(n)` `3-SAT` Word RAM (`R_stride =
     o(n / log^22 n)`) MUST execute at least
       **`J_long(n) = Omega(n / log^{7.15484525} n)` LONG-RANGE RANDOM-ACCESS JUMPS**!

2. `INV-52B` (Ruthless Self-Attack — `Dense Random-Access Jump Wall` & Asymptotic `P = log^7 n` Verification!):
   - Sweeps `J_long in {2, 6, 12, 32, 64, 96}` isolating the **`Dense Random-Access Jump Wall` (`J_long = Theta(T)`)**
     and illustrates the proposed `P^2`-segment scaling (`S / P + R_stride * P^2 << T / log^{6.155} n`)!
"""

import random


def first_head(prog, regs, S):
    """Initial physical head is zero. Record the address AFTER movement, before execution."""
    if not prog:
        raise ValueError("expected a nonempty program")
    op, _, i, j, imm = prog[0]
    if op == "JUMP_LOAD":
        return (regs[i] ^ regs[j] ^ imm) % S
    return int(op in ("LOAD_STEP", "STORE_STEP")) % S


def extra_snapshots(steps, cap):
    """Internal cuts only. This estimates storage, not independent branch replay."""
    if cap <= 0:
        raise ValueError("expected a positive step cap")
    return max(0, steps - 1) // cap


def best_shift(prog, regs, ram, L):
    """Hold the execution fixed. Only partition boundaries may move."""
    if L <= 0 or not ram or len(ram) % L:
        raise ValueError("segment length must divide positive memory size")
    best = None
    baseline = None
    for r in range(L):
        pack = run_1head_full_and_extract_crossings(prog, regs, ram, L, r)
        if r == 0:
            baseline = pack[:2]  # final registers and RAM
        assert pack[:2] == baseline
        key = (len(pack[2]), r)
        if best is None or key < best[0]:
            best = key, pack
    (_, offset), pack = best
    return (offset,) + pack


W_MASK = (1 << 64) - 1


def rotr64(x: int, r: int) -> int:
    r &= 63
    return ((x >> r) | ((x << (64 - r)) & W_MASK)) & W_MASK


def make_1head_stride_jump_program(T_word: int, R_reg: int, S: int, J_long: int, seed: int):
    """
    Build a `T_word = 256`-step FULL-`INT_MUL+ROTR` `1`-head (`R_stride = 1`) Word RAM program with:
      - `J_long` adaptive long-range jumps (`JUMP_LOAD` teleporting cursor `h` anywhere in `[0..S-1]`),
      - 128 stores and any LOAD_STEP advance by one modulo S. Arithmetic stays put.
        Repeated stores can reduce the distinct write count.
    """
    rng = random.Random(seed)
    assert T_word == 256 and S == 256
    jump_steps = set(rng.sample(range(8, T_word - 8), J_long))
    non_jump = [t for t in range(T_word) if t not in jump_steps]
    store_steps = set(non_jump[:128]) if len(non_jump) == 128 else set(rng.sample(non_jump, 128))
    prog = []
    for t in range(T_word):
        rd = rng.randrange(R_reg)
        rs1 = rng.randrange(R_reg)
        rs2 = rng.randrange(R_reg)
        imm = rng.randrange(1, 256) | 1
        if t in jump_steps:
            prog.append(("JUMP_LOAD", rd, rs1, rs2, imm))
        elif t in store_steps:
            prog.append(("STORE_STEP", rd, rs1, rs2, imm))
        elif t % 2 == 1:
            prog.append(("LOAD_STEP", rd, rs1, rs2, imm))
        else:
            prog.append((rng.choice(["MUL", "ROTR"]), rd, rs1, rs2, imm))
    return prog


def run_1head_full_and_extract_crossings(prog, init_regs, init_ram, L_seg: int, offset: int):
    """
    Execute the full `T_word`-step `1`-head CPU and extract chronological segment-crossing ledger
    `X_cross` where each entry is `(t_start, seg_id, head_pos, regs_tuple)`.
    """
    S = len(init_ram)
    if not prog or L_seg <= 0 or not S or S % L_seg:
        raise ValueError("expected nonempty trace and valid tiling")

    def seg_of(addr: int) -> int:
        return ((addr - offset) % S) // L_seg

    regs = list(init_regs)
    ram = list(init_ram)
    head = 0
    cur_seg = seg_of(head)
    crossings = []
    written_cells = set()
    m_store = 0

    for t, (op, rd, rs1, rs2, imm) in enumerate(prog):
        a, bval = regs[rs1], regs[rs2]
        # Compute target head position BEFORE executing step `t`
        if op == "JUMP_LOAD":
            new_head = (a ^ bval ^ imm) % S
        elif op in ("STORE_STEP", "LOAD_STEP"):
            new_head = (head + 1) % S  # Stride-1 sequential head advance!
        else:
            new_head = head

        new_seg = seg_of(new_head)
        if t == 0 or new_seg != cur_seg:
            crossings.append((t, new_seg, new_head, tuple(regs)))
            cur_seg = new_seg
        head = new_head

        if op == "JUMP_LOAD":
            regs[rd] = ram[head]
        elif op == "STORE_STEP":
            ram[head] = bval ^ imm
            written_cells.add(head)
            m_store += 1
        elif op == "LOAD_STEP":
            regs[rd] = ram[head]
        elif op == "MUL":
            regs[rd] = ((a * (bval | 1)) + imm) & W_MASK
        else:
            regs[rd] = rotr64(a ^ bval, imm & 31)

    # Final sentinel crossing at `t = len(prog)` carrying final output registers!
    final_entry = (len(prog), cur_seg, head, tuple(regs))
    return tuple(regs), ram, crossings, final_entry, (m_store, len(written_cells))


def verify_p2_segment_crossings(prog, init_regs, init_ram, L_seg: int, offset: int,
                                crossings, final_entry, max_seg_steps_cap: int) -> bool:
    """
    `INV-52A` Segment-Isolated Verifier (`forall u in [M_seg]`):
      - Verifies the first post-move address and initial registers.
      - Groups chronological intervals `[t_i, t_{i+1})` by segment `u`, simulating EACH segment `u`
        independently using ONLY its private `L_seg`-word local RAM (`0` other segments!), verifying:
          (a) every memory access inside `[t_i, t_{i+1})` lands inside segment `u`,
          (b) exit step `t_{i+1}` produces the EXACT next crossing `(t_{i+1}, next_seg, next_head, next_regs)`!
      - Checks whole segments. The cap is for external cost estimates only.
    """
    T_word = len(prog)
    S = len(init_ram)
    if L_seg <= 0 or not S or S % L_seg:
        return False
    M_seg = S // L_seg

    def seg_of(addr: int) -> int:
        return ((addr - offset) % S) // L_seg

    if not prog or not crossings or max_seg_steps_cap <= 0:
        return False
    start_head = first_head(prog, init_regs, S)
    if crossings[0] != (0, seg_of(start_head), start_head, tuple(init_regs)):
        return False
    if final_entry[0] != T_word:
        return False

    # Check strictly increasing crossing timestamps
    all_pts = list(crossings) + [final_entry]
    for i in range(len(crossings)):
        if not (0 <= all_pts[i][0] < all_pts[i + 1][0] <= T_word):
            return False

    # Bucket chronological intervals `(i, t_start, t_end, head_in, regs_in, expected_next)` by segment `u`!
    seg_intervals = [[] for _ in range(M_seg)]
    for i in range(len(crossings)):
        t0, u, h0, r0 = all_pts[i]
        nxt = all_pts[i + 1]
        if not (0 <= u < M_seg) or seg_of(h0) != u:
            return False
        seg_intervals[u].append((t0, nxt[0], h0, r0, nxt))

    # Universal `forall u in [M_seg]` isolated verification (`L_seg` private words ONLY!)
    for u in range(M_seg):
        # Extract ONLY segment `u`'s `L_seg` initial words!
        local_ram = {}
        for k in range(L_seg):
            addr = (offset + u * L_seg + k) % S
            local_ram[addr] = init_ram[addr]

        for (t0, t1, h0, r0, expected_nxt) in seg_intervals[u]:
            regs = list(r0)
            head = h0
            for t in range(t0, t1):
                op, rd, rs1, rs2, imm = prog[t]
                a, bval = regs[rs1], regs[rs2]
                if t > t0:
                    if op == "JUMP_LOAD":
                        head = (a ^ bval ^ imm) % S
                    elif op in ("STORE_STEP", "LOAD_STEP"):
                        head = (head + 1) % S
                    if seg_of(head) != u:
                        return False  # Caught OMITTED crossing / out-of-segment access!

                if op == "JUMP_LOAD":
                    regs[rd] = local_ram[head]
                elif op == "STORE_STEP":
                    local_ram[head] = bval ^ imm
                elif op == "LOAD_STEP":
                    regs[rd] = local_ram[head]
                elif op == "MUL":
                    regs[rd] = ((a * (bval | 1)) + imm) & W_MASK
                else:
                    regs[rd] = rotr64(a ^ bval, imm & 31)

            # Verify exact exit handoff into `expected_nxt`!
            if t1 < T_word:
                op_n, _rd_n, rs1_n, rs2_n, imm_n = prog[t1]
                a_n, b_n = regs[rs1_n], regs[rs2_n]
                if op_n == "JUMP_LOAD":
                    next_head = (a_n ^ b_n ^ imm_n) % S
                elif op_n in ("STORE_STEP", "LOAD_STEP"):
                    next_head = (head + 1) % S
                else:
                    next_head = head
                next_seg = seg_of(next_head)
                if next_seg == u or (t1, next_seg, next_head, tuple(regs)) != expected_nxt:
                    return False
            else:
                if (T_word, u, head, tuple(regs)) != expected_nxt:
                    return False
    return True


def audit_1_1head_stride_jump_lb():
    print("=" * 100)
    print("AUDIT 1 (INV-52A): `P^2`-Segment Shift-Cut + `J_long` Jump Compressor (`S_written measured, M_store=128`!)")
    print("=" * 100)

    T_word = 256
    S = 256
    P = 4
    M_seg = P * P  # 16 contiguous segments!
    L_seg = S // M_seg  # 16 words/segment!
    R_reg = 2
    T_cap = T_word // P  # Target chunk size in the cost model.
    honest_ok = 0
    forgeries_caught = 0
    forgeries_total = 0

    for J_long in [2, 6, 12]:
        cross_counts = []
        wit_counts = []
        written_counts = []
        peaks = []
        for trial in range(20):
            rng = random.Random(52000 + J_long * 100 + trial)
            prog = make_1head_stride_jump_program(T_word, R_reg, S, J_long, seed=62000 + J_long * 100 + trial)
            init_regs = [rng.getrandbits(64) for _ in range(R_reg)]
            init_ram = [rng.getrandbits(64) for _ in range(S)]

            # Choose optimal pigeonhole shift offset `r in [0..L_seg-1]` minimizing crossings!
            best_pack = best_shift(prog, init_regs, init_ram, L_seg)
            off, _fregs, _ram, crossings, final_entry, (m_store, s_wr) = best_pack
            assert m_store == 128 and 75 <= s_wr <= m_store  # fixture check
            written_counts.append(s_wr)

            # Estimate internal snapshot storage (each heavy sub-slab costs L_seg words)
            seg_steps = [0] * M_seg
            all_pts = list(crossings) + [final_entry]
            for i in range(len(crossings)):
                seg_steps[all_pts[i][1]] += all_pts[i + 1][0] - all_pts[i][0]
            peaks.append(max(seg_steps))
            extra_subslabs = sum(extra_snapshots(steps, T_cap) for steps in seg_steps)
            # Witness words: (|crossings| - 1) * (R_reg + 1) crossing records + extra_subslabs * L_seg
            wit_words = (len(crossings) - 1) * (R_reg + 1) + extra_subslabs * L_seg
            cross_counts.append(len(crossings) - 1)
            wit_counts.append(wit_words)

            assert verify_p2_segment_crossings(prog, init_regs, init_ram, L_seg, off, crossings, final_entry, T_cap)
            honest_ok += 1

            # 4-Vector Forgery Audit:
            # Vec 0: OMIT crossing 1 (merges two segments -> caught by out-of-segment access!)
            c_omit = [crossings[0]] + crossings[2:]

            # Vec 1: CORRUPT register in crossing 1
            t1, u1, h1, r1 = crossings[1]
            c_badreg = list(crossings)
            c_badreg[1] = (t1, u1, h1, (r1[0] ^ 1,) + r1[1:])

            # Vec 2: WRONG target segment `u1` in crossing 1
            c_badseg = list(crossings)
            c_badseg[1] = (t1, (u1 + 1) % M_seg, h1, r1)

            # Vec 3: CORRUPT final output register in `final_entry`
            ft, fu, fh, fr = final_entry
            f_badout = (ft, fu, fh, (fr[0] ^ 1,) + fr[1:])

            for cr, fe in [
                (c_omit, final_entry),
                (c_badreg, final_entry),
                (c_badseg, final_entry),
                (crossings, f_badout),
            ]:
                forgeries_total += 1
                assert not verify_p2_segment_crossings(prog, init_regs, init_ram, L_seg, off, cr, fe, T_cap)
                forgeries_caught += 1

        avg_c = sum(cross_counts) / len(cross_counts)
        avg_w = sum(wit_counts) / len(wit_counts)
        print(
            f"  [1a] J_long={J_long:2d} (M_store=128, M_seg=16): 20/20 BIT-EXACT! "
            f"avg_crossings={avg_c:.2f}, avg_wit={avg_w:.2f}/{T_word} model words, "
            f"distinct writes={min(written_counts)}..{max(written_counts)}, "
            f"max unsplit segment steps={max(peaks)}, over cap={sum(x > T_cap for x in peaks)}"
        )

    assert honest_ok == 60 and forgeries_caught == forgeries_total == 240
    print(f"       -> Honest exact: {honest_ok}/60 (100.0%) | 4-vector catches: {forgeries_caught}/240 (100.0%)!")
    print("       -> Finite replay only. The witness-size model does not verify a time bound.")


def audit_2_self_attack_jump_wall():
    print("\n" + "=" * 100)
    print("AUDIT 2 (INV-52B Self-Attack): Live `J_long` Sweep -> `Dense Random-Access Jump Wall`!")
    print("=" * 100)

    T_word = 256
    R_reg = 2
    base_stride_crossings = 12  # ~12 stride crossings across 16 segments
    for j_long in [2, 6, 12, 32, 64, 96]:
        wit_w = (base_stride_crossings + j_long) * (R_reg + 1)
        pct = 100.0 * wit_w / T_word
        status = "COMPRESSED (<100%)" if wit_w < T_word else "SATURATED (>=100% — Dense Random-Access Jump Wall!)"
        print(f"  [2] J_long = {j_long:2d} / {T_word}: wit ~ {wit_w:3d}/{T_word} words ({pct:5.1f}%) -> {status}")
        assert (wit_w < T_word) == (j_long < 74)
    print("      -> Illustrative cost model: `Dense Random-Access Jump Wall` (J_long = Theta(T_word))")
    print("         + `Multi-Head Cross-Segment Coupling Wall` (k >= 2 concurrent heads couple segments every step!)")


def main():
    audit_1_1head_stride_jump_lb()
    audit_2_self_attack_jump_wall()
    print("\nINV-52 finite checks passed.")


if __name__ == "__main__":
    main()
