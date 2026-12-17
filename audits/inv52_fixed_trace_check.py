"""Check each INV-52 ledger against one execution with no partition parameter."""

from itertools import product
import random

import domino_chain221_inv52_1head_stride_locality_and_jump_lb as audit


def execute(prog, init_regs, init_ram):
    regs, ram = list(init_regs), list(init_ram)
    head = 0
    trace = []
    for t, (op, rd, i, j, imm) in enumerate(prog):
        a, b = regs[i], regs[j]
        if op == "JUMP_LOAD":
            head = (a ^ b ^ imm) % len(ram)
        elif op in ("LOAD_STEP", "STORE_STEP"):
            head = (head + 1) % len(ram)
        trace.append((t, head, tuple(regs)))
        if op == "STORE_STEP":
            ram[head] = b ^ imm
        elif op in ("LOAD_STEP", "JUMP_LOAD"):
            regs[rd] = ram[head]
        elif op == "MUL":
            regs[rd] = (a * (b | 1) + imm) % (1 << 64)
        elif op == "ROTR":
            n = imm % 32
            value = a ^ b
            regs[rd] = (value >> n) + ((value % (1 << n)) << (64 - n))
        else:
            raise ValueError(op)
    return trace, tuple(regs), ram


def check_shifts(prog, regs, ram, length):
    trace, output, memory = execute(prog, regs, ram)
    size = len(ram)
    costs = []
    for offset in range(length):
        # Fill each cyclic segment explicitly, independently of seg_of.
        owner = {}
        for u, start in enumerate(range(offset, offset + size, length)):
            for cell in range(start, start + length):
                owner[cell % size] = u

        ledger = []
        for t, head, state in trace:
            if not ledger or owner[head] != ledger[-1][1]:
                ledger.append((t, owner[head], head, state))
        last = trace[-1][1]
        final = (len(trace), owner[last], last, output)
        args = prog, regs, ram, length, offset
        run = audit.run_1head_full_and_extract_crossings(*args)
        assert run[:4] == (output, memory, ledger, final)
        assert audit.verify_p2_segment_crossings(*args, ledger, final, 64)
        costs.append(len(ledger) - 1)

    # The initial ledger entry is free. Only later movements can cross.
    unit = sum(op[0] in ("LOAD_STEP", "STORE_STEP") for op in prog[1:])
    jumps = sum(op[0] == "JUMP_LOAD" for op in prog[1:])
    assert sum(costs) <= unit + length * jumps
    chosen = audit.best_shift(prog, regs, ram, length)
    assert chosen[0] == costs.index(min(costs))
    assert len(chosen[3]) - 1 == min(costs)
    return costs


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this audit")
    ram = list(range(8))
    load = ("LOAD_STEP", 0, 0, 0, 1)
    assert check_shifts([load, load], [0], ram, 2) == [1, 0]
    assert [audit.extra_snapshots(t, 64) for t in (0, 64, 65, 128, 129)] == [0, 0, 1, 1, 2]

    # A matching handoff inside one segment is not a crossing.
    prog = [("MUL", 0, 0, 0, 1)] * 2
    args = prog, [0], ram, 2, 0
    _, _, ledger, final, _ = audit.run_1head_full_and_extract_crossings(*args)
    split = ledger + [(1, 0, 0, (1,))]
    assert not audit.verify_p2_segment_crossings(*args, split, final, 64)

    ops = [(op, 0, 0, 1, 3) for op in ("LOAD_STEP", "STORE_STEP", "JUMP_LOAD", "MUL", "ROTR")]
    small = 0
    for n in (1, 2, 3):
        for prog in product(ops, repeat=n):
            for length in (1, 2, 4, 8):
                check_shifts(prog, [5, 8], ram, length)
                small += 1

    shifts = 0
    for jumps in (2, 6, 12):
        for trial in range(20):
            seed = 100 * jumps + trial
            rng = random.Random(52000 + seed)
            regs = [rng.getrandbits(64) for _ in range(2)]
            ram = [rng.getrandbits(64) for _ in range(256)]
            prog = audit.make_1head_stride_jump_program(256, 2, 256, jumps, 62000 + seed)
            shifts += len(check_shifts(prog, regs, ram, 16))
    print(f"PASS: {small} small cases and {shifts} seeded shifts")


if __name__ == "__main__":
    main()
