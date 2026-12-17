/-
INV-52 / Chain 221: checking a segmented one-head Word RAM execution.

Main result: INV52.Schedule.exact_blocks. The input is a program, an initial
state, a claimed final memory and a compact witness. The checker does not
receive the expanded trace. The equivalence is for the mathematical model.

Sections in dependency order:
  SubSlabs   deterministic partial runs and unique internal cuts
  GlobalRAM  64-bit effects, one head and shifted cyclic memory
  Compact    sparse control ledger and segment-local snapshots
  Schedule   one queue per segment and bounded blocks of active effects
  Budget     total cuts and the RAM component of their storage

The snapshot includes control as well as local memory. The cap bounds
effects per block. It does not pay for routing or witness access.
-/
set_option autoImplicit false

namespace INV52

namespace SubSlabs

structure Control (S R : Nat) where
  time : Nat
  head : Fin S
  regs : Fin R → BitVec 64

structure Snapshot (S L R : Nat) where
  control : Control S R
  memory : Fin L → BitVec 64

variable {S L R : Nat}

/-- On a return, the crossing ledger supplies control, never segment RAM. -/
noncomputable def resume (s : Snapshot S L R) (entry : Control S R) : Snapshot S L R :=
  { s with control := entry }

theorem resume_preserves (s : Snapshot S L R) (entry : Control S R) :
    (resume s entry).control = entry ∧ (resume s entry).memory = s.memory :=
  ⟨rfl, rfl⟩

variable {State Event : Type} (step : State → Event → Option State)

def run (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step s e).bind (fun t => run t es)

theorem append (a b : List Event) (s : State) :
    run step s (a ++ b) = (run step s a).bind (fun t => run step t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, run]
    cases step s e with
    | none => rfl
    | some t => exact ih t

/-- There is one supplied state per INTERNAL cut. The final result is separate. -/
def chain (s target : State) : List (List Event) → List State → Prop
  | [], cuts => cuts = [] ∧ s = target
  | [b], cuts => cuts = [] ∧ run step s b = some target
  | _ :: _ :: _, [] => False
  | b :: c :: bs, t :: ts =>
    run step s b = some t ∧ chain t target (c :: bs) ts

theorem compose (parts : List (List Event)) (s target : State) :
    (∃ cuts, chain step s target parts cuts) ↔
      run step s parts.flatten = some target := by
  induction parts generalizing s with
  | nil => simp [chain, run]
  | cons b bs ih =>
    cases bs with
    | nil => simp [chain]
    | cons c cs =>
      rw [List.flatten_cons, append]
      constructor
      · rintro ⟨cuts, ok⟩
        cases cuts with
        | nil => exact False.elim ok
        | cons t ts =>
          have h : run step s b = some t ∧ chain step t target (c :: cs) ts := ok
          rw [h.1]
          exact (ih t).mp ⟨ts, h.2⟩
      · cases h : run step s b with
        | none => simp
        | some t =>
          intro ok
          obtain ⟨ts, rest⟩ := (ih t).mpr ok
          exact ⟨t :: ts, h, rest⟩

theorem unique (parts : List (List Event)) (s target : State) (a b : List State)
    (ha : chain step s target parts a) (hb : chain step s target parts b) : a = b := by
  induction parts generalizing s a b with
  | nil => exact ha.1.trans hb.1.symm
  | cons x xs ih =>
    cases xs with
    | nil => exact ha.1.trans hb.1.symm
    | cons y ys =>
      cases a with
      | nil => exact False.elim ha
      | cons u us =>
        cases b with
        | nil => exact False.elim hb
        | cons v vs =>
          rw [chain] at ha hb
          have e : u = v := Option.some.inj (ha.1.symm.trans hb.1)
          subst v
          exact congrArg (List.cons u) (ih u us vs ha.2 hb.2)

def partition (cap : Nat) (events : List Event) (parts : List (List Event)) : Prop :=
  0 < cap ∧ parts.flatten = events ∧
    ∀ b ∈ parts, 0 < b.length ∧ b.length ≤ cap

/-- No acceptance of a failed run. A successful run determines all interior states. -/
theorem checked_iff (cap : Nat) (events : List Event) (parts : List (List Event))
    (hp : partition cap events parts) (s target : State) :
    (∃ cuts, chain step s target parts cuts ∧
      ∀ other, chain step s target parts other → other = cuts) ↔ run step s events = some target := by
  rw [← hp.2.1, ← compose]
  constructor
  · rintro ⟨cuts, ok, _⟩
    exact ⟨cuts, ok⟩
  · rintro ⟨cuts, ok⟩
    exact ⟨cuts, ok, fun other h => unique step parts s target other cuts h ok⟩
theorem cut_count (parts : List (List Event)) (s target : State) (cuts : List State)
    (ok : chain step s target parts cuts) : cuts.length = parts.length - 1 := by
  induction parts generalizing s cuts with
  | nil => rw [chain] at ok; rw [ok.1]; rfl
  | cons b bs ih =>
    cases bs with
    | nil => rw [chain] at ok; rw [ok.1]; rfl
    | cons c cs =>
      cases cuts with
      | nil => exact False.elim ok
      | cons t ts =>
        rw [chain] at ok
        have h := ih t ts ok.2
        simp only [List.length_cons] at h ⊢
        omega
end SubSlabs

namespace GlobalRAM
open SubSlabs
noncomputable section
open Classical

abbrev Word := BitVec 64
abbrev Bank (S L : Nat) := Fin (S / L)
abbrev RAM (S : Nat) := Fin S → Word
abbrev Slices (S L : Nat) := Bank S L → RAM L

structure Layout (S L : Nat) where
  size : 0 < S
  width : 0 < L
  tiles : L ∣ S
  shift : Fin L

variable {S L R : Nat}
namespace Layout
variable (a : Layout S L)
theorem small : a.shift.val < S :=
  Nat.lt_of_lt_of_le a.shift.isLt (Nat.le_of_dvd a.size a.tiles)

noncomputable def back (h : Fin S) : Fin S :=
  ⟨(h.val + S - a.shift.val) % S, Nat.mod_lt _ a.size⟩

noncomputable def forward (z : Fin S) : Fin S :=
  ⟨(z.val + a.shift.val) % S, Nat.mod_lt _ a.size⟩

theorem forward_back (h : Fin S) : a.forward (a.back h) = h := by
  apply Fin.ext
  change ((h.val + S - a.shift.val) % S + a.shift.val) % S = h.val
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by have := a.small; omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt h.isLt]

theorem back_forward (z : Fin S) : a.back (a.forward z) = z := by
  apply Fin.ext
  change ((z.val + a.shift.val) % S + S - a.shift.val) % S = z.val
  have hs := a.small
  by_cases h : z.val + a.shift.val < S
  · rw [Nat.mod_eq_of_lt h, show z.val + a.shift.val + S - a.shift.val = z.val + S by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
  · rw [Nat.mod_eq_sub_mod (show z.val + a.shift.val ≥ S by omega), Nat.mod_eq_of_lt (show z.val + a.shift.val - S < S by omega),
        show z.val + a.shift.val - S + S - a.shift.val = z.val by omega, Nat.mod_eq_of_lt z.isLt]

noncomputable def owner (h : Fin S) : Bank S L :=
  ⟨(a.back h).val / L, (Nat.div_lt_iff_lt_mul a.width).mpr (by
    rw [Nat.div_mul_cancel a.tiles]; exact (a.back h).isLt)⟩
noncomputable def index (h : Fin S) : Fin L :=
  ⟨(a.back h).val % L, Nat.mod_lt _ a.width⟩

noncomputable def addr (u : Bank S L) (i : Fin L) : Fin S :=
  a.forward ⟨i.val + L*u.val, by
    have hu := Nat.mul_le_mul_left L u.isLt
    rw [Nat.mul_div_cancel' a.tiles, Nat.mul_succ] at hu
    omega⟩

theorem addr_at (h : Fin S) : a.addr (a.owner h) (a.index h) = h := by
  unfold addr
  refine Eq.trans (congrArg a.forward (Fin.ext ?_)) (a.forward_back h)
  exact Nat.mod_add_div (a.back h).val L

theorem at_addr (u : Bank S L) (i : Fin L) :
    a.owner (a.addr u i) = u ∧ a.index (a.addr u i) = i := by
  unfold owner index addr
  simp only [a.back_forward]
  constructor
  · apply Fin.ext
    change (i.val + L*u.val) / L = u.val
    rw [Nat.add_mul_div_left _ _ a.width, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  · apply Fin.ext
    change (i.val + L*u.val) % L = i.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

noncomputable def join (b : Slices S L) : RAM S := fun h => b (a.owner h) (a.index h)
noncomputable def splitRAM (m : RAM S) : Slices S L := fun u i => m (a.addr u i)
theorem join_split (m : RAM S) : a.join (a.splitRAM m) = m := by
  funext h; exact congrArg m (a.addr_at h)
theorem split_join (b : Slices S L) : a.splitRAM (a.join b) = b := by
  funext u i
  unfold splitRAM join
  rw [(a.at_addr u i).1, (a.at_addr u i).2]
end Layout

noncomputable def put {n : Nat} {A : Type} (v : Fin n → A) (i : Fin n) (x : A) : Fin n → A :=
  fun j => if j = i then x else v j

variable (a : Layout S L)
noncomputable def update (b : Slices S L) (h : Fin S) (x : Word) : Slices S L :=
  put b (a.owner h) (put (b (a.owner h)) (a.index h) x)

theorem join_update (b : Slices S L) (h : Fin S) (x : Word) :
    a.join (update a b h x) = put (a.join b) h x := by
  funext j
  by_cases e : j = h
  · subst j; simp [Layout.join, update, put]
  by_cases u : a.owner j = a.owner h
  · have i : a.index j ≠ a.index h := by
      intro he
      apply e
      calc
        j = a.addr (a.owner j) (a.index j) := (a.addr_at j).symm
        _ = a.addr (a.owner h) (a.index h) := by rw [u, he]
        _ = h := a.addr_at h
    simp [Layout.join, update, put, e, u, i]
  · simp [Layout.join, update, put, e, u]

/-- Opcodes 0 LOAD_STEP, 1 STORE_STEP, 2 JUMP_LOAD, 3 MUL, 4 ROTR. -/
abbrev Kind := Fin 5

structure Op (R : Nat) where
  kind : Kind
  dst : Fin R
  i : Fin R
  j : Fin R
  imm : Word

/-- Move before the effect. At the end of the program there is no next move. -/
noncomputable def move (c : Control S R) (next : Option (Op R)) : Control S R :=
  match next with
  | none => c
  | some op =>
    let h := if op.kind = 2 then (c.regs op.i ^^^ c.regs op.j ^^^ op.imm).toNat
             else if op.kind = 0 ∨ op.kind = 1 then c.head.val + 1
             else c.head.val
    { c with head := ⟨h % S, Nat.mod_lt _ (Nat.zero_lt_of_lt c.head.isLt)⟩ }

/-- The only shared primitive: one addressed word in, one addressed word out. -/
noncomputable def effect (c : Control S R) (op : Op R) (next : Option (Op R)) (x : Word) :
    Control S R × Word :=
  let p := c.regs op.i
  let q := c.regs op.j
  let pair :=
    if op.kind = 0 ∨ op.kind = 2 then (put c.regs op.dst x, x)
    else if op.kind = 1 then (c.regs, q ^^^ op.imm)
    else if op.kind = 3 then (put c.regs op.dst (p * (q ||| 1) + op.imm), x)
    else (put c.regs op.dst ((p ^^^ q).rotateRight (op.imm.toNat % 32)), x)
  (move ⟨c.time+1,c.head,pair.1⟩ next, pair.2)

abbrev Row (S R : Nat) := Op R × Control S R
noncomputable def flatStep (c : Control S R) (m : RAM S) (op : Op R) (next : Option (Op R)) :
    Control S R × RAM S :=
  let p := effect c op next (m c.head)
  (p.1, put m c.head p.2)

/-- Independent flat execution from a post-move control. No layout or witness. -/
noncomputable def drive (c : Control S R) (m : RAM S) : List (Op R) → List (Row S R) × RAM S
  | [] => ([],m)
  | op :: tail =>
    let p := flatStep c m op tail.head?
    let rest := drive p.1 p.2 tail
    ((op,p.1) :: rest.1, rest.2)

structure Ticket (S R : Nat) where
  entry : Control S R
  op : Op R
  next : Option (Op R)
  claim : Control S R

noncomputable def code (rows : List (Row S R)) := rows.map Prod.fst

/-- The caller pins code. Each claim is shared with the next chronological entry. -/
noncomputable def timeline (c : Control S R) : List (Row S R) → List (Ticket S R)
  | [] => []
  | (op,d) :: tail => ⟨c,op,(code tail).head?,d⟩ :: timeline d tail

noncomputable def jobs (u : Bank S L) (c : Control S R) (rows : List (Row S R)) :=
  (timeline c rows).filter (fun e => decide (a.owner e.entry.head = u))

/-- A ticket has an authenticated position only through the full set of checks. -/
noncomputable def replay (b : RAM L) (e : Ticket S R) : Option (RAM L) :=
  let i := a.index e.entry.head
  let p := effect e.entry e.op e.next (b i)
  if p.1 = e.claim then some (put b i p.2) else none

noncomputable def Good (c : Control S R) (rows : List (Row S R)) (b z : Slices S L) : Prop :=
  ∀ u, run (replay a) (b u) (jobs a u c rows) = some (z u)

theorem good_cons (c d : Control S R) (op : Op R) (tail : List (Row S R))
    (b z : Slices S L) :
    Good a c ((op,d)::tail) b z ↔
      let p := effect c op (code tail).head? (a.join b c.head)
      p.1 = d ∧ Good a d tail (update a b c.head p.2) z := by
  dsimp only
  let u := a.owner c.head
  have own : jobs a u c ((op,d)::tail) =
      ⟨c,op,(code tail).head?,d⟩ :: jobs a u d tail := by
    simp [jobs, timeline, u]
  have away (v : Bank S L) (hv : v ≠ u) :
      jobs a v c ((op,d)::tail) = jobs a v d tail := by
    simp [jobs, timeline, show a.owner c.head ≠ v from Ne.symm hv]
  constructor
  · intro h
    have hu := h u
    rw [own, run] at hu
    by_cases e : (effect c op (code tail).head? (a.join b c.head)).1 = d
    · refine ⟨e, ?_⟩
      intro v
      by_cases hv : v = u
      · subst v
        unfold Layout.join at e
        simpa [replay, u, update, put, e] using hu
      · have oth := h v
        rw [away v hv] at oth
        simpa [update, put, show v ≠ a.owner c.head from hv] using oth
    · unfold Layout.join at e
      simp [replay,u,e] at hu
  · rintro ⟨e, h⟩ v
    have hv := h v
    by_cases eq : v = u
    · subst v
      rw [own, run]
      unfold Layout.join at e
      simpa [replay, u, update, put, e] using hv
    · rw [away v eq]
      simpa [update, put, show v ≠ a.owner c.head from eq] using hv

/-- Soundness AND completeness, including all unvisited cells. -/
theorem global_iff (c : Control S R) (rows : List (Row S R)) (b z : Slices S L) :
    Good a c rows b z ↔ drive c (a.join b) (code rows) = (rows, a.join z) := by
  induction rows generalizing c b with
  | nil =>
    have eq : a.join b = a.join z ↔ b = z := by
      constructor
      · intro h; simpa only [a.split_join] using congrArg a.splitRAM h
      · intro h; rw [h]
    simp [Good, jobs, timeline, run, code, drive, eq, funext_iff]
  | cons hd tail ih =>
    obtain ⟨op,d⟩ := hd
    rw [good_cons]
    dsimp only
    rw [ih, join_update]
    change _ ↔ drive c (a.join b) (op :: code tail) = _
    rw [drive]
    simp only [flatStep, Prod.mk.injEq, List.cons.injEq, true_and]
    generalize effect c op (code tail).head? (a.join b c.head) = p
    by_cases h : p.1 = d
    · subst d; simp [Prod.ext_iff]
    · simp [h]

/-- Compose the d1 chains for arbitrary legal cuts within each projected list. -/
noncomputable def Checked (cap : Nat) (c : Control S R) (rows : List (Row S R))
    (blocks : Bank S L → List (List (Ticket S R))) (b z : Slices S L) : Prop :=
  ∀ u, partition cap (jobs a u c rows) (blocks u) ∧
    ∃ cuts, chain (replay a) (b u) (z u) (blocks u) cuts

theorem verified_machine (cap : Nat) (c : Control S R) (prog : List (Op R))
    (rows : List (Row S R)) (pin : code rows = prog)
    (blocks : Bank S L → List (List (Ticket S R))) (m final : RAM S) :
    Checked a cap (move c prog.head?) rows blocks (a.splitRAM m) (a.splitRAM final) ↔
      (∀ u, partition cap (jobs a u (move c prog.head?) rows) (blocks u)) ∧
      drive (move c prog.head?) m prog = (rows,final) := by
  subst prog
  have h := global_iff a (move c (code rows).head?) rows (a.splitRAM m) (a.splitRAM final)
  rw [a.join_split,a.join_split] at h
  rw [← h]
  constructor
  · intro hc
    refine ⟨fun u => (hc u).1, fun u => ?_⟩
    have hh := (compose _ _ _ _).mp (hc u).2
    rw [(hc u).1.2.1] at hh
    exact hh
  · rintro ⟨hp, hg⟩ u
    refine ⟨hp u, (compose _ _ _ _).mpr ?_⟩
    rw [(hp u).2.1]
    exact hg u

/-- Count every effect exactly once, without assuming a partition of physical time. -/
theorem jobs_cons (u : Bank S L) (c d : Control S R) (op : Op R) (tail : List (Row S R)) :
    (jobs a u c ((op,d)::tail)).length =
      (if a.owner c.head = u then 1 else 0) + (jobs a u d tail).length := by
  by_cases h : a.owner c.head = u <;> simp [jobs, timeline, h, Nat.add_comm]

/-- Stop the flat machine after k effects, retaining lookahead into the real suffix. -/
noncomputable def pause (c : Control S R) (m : RAM S) : Nat → List (Op R) → Control S R × RAM S
  | 0, _ => (c,m)
  | _+1, [] => (c,m)
  | k+1, op :: tail =>
    let p := flatStep c m op tail.head?
    pause p.1 p.2 k tail

/-- Project a global prefix; do not truncate the program before computing moves. -/
noncomputable def seen (u : Bank S L) (k : Nat) (c : Control S R) (rows : List (Row S R)) :=
  ((timeline c rows).take k).filter (fun e => decide (a.owner e.entry.head = u))

theorem prefix_inv (k : Nat) (c : Control S R) (rows : List (Row S R)) (b z : Slices S L)
    (ok : Good a c rows b z) :
    ∃ d mid, pause c (a.join b) k (code rows) = (d, a.join mid) ∧
     (∀ u, run (replay a) (b u) (seen a u k c rows) = some (mid u)) ∧
     Good a d (rows.drop k) mid z := by
  induction k generalizing c rows b with
  | zero =>
    exact ⟨c,b,rfl,fun u => by simp [seen,run],ok⟩
  | succ k ih =>
    cases rows with
    | nil => exact ⟨c,b,rfl,fun u => by simp [seen,timeline,run],ok⟩
    | cons hd tail =>
      obtain ⟨op,d⟩ := hd
      have step := (good_cons a c d op tail b z).mp ok
      dsimp only at step
      obtain ⟨x,mid,flat,seenMid,rest⟩ := ih d tail _ step.2
      rw [join_update] at flat
      refine ⟨x,mid,?_,?_,rest⟩
      · change pause c (a.join b) (k+1) (op :: code tail) = _
        simp only [pause, flatStep, step.1]
        exact flat
      · intro u
        have su := seenMid u
        have eq := step.1
        unfold Layout.join at eq
        by_cases e : a.owner c.head = u
        · subst u
          simpa [seen, timeline, run, replay, eq, update, put, Layout.join] using su
        · simpa [seen, timeline, e, update, put, Ne.symm e] using su

theorem generated_code (c : Control S R) (m : RAM S) (prog : List (Op R)) :
    code (drive c m prog).1 = prog := by
  induction prog generalizing c m with
  | nil => rfl
  | cons op tail ih =>
    simp only [drive, code, List.map_cons]
    exact congrArg (List.cons op) (ih _ _)

/-- Existence and uniqueness of the entire expanded control diary for a fixed target. -/
theorem diary_iff (c : Control S R) (m final : RAM S) (prog : List (Op R)) :
    (∃ rows, (code rows = prog ∧ Good a c rows (a.splitRAM m) (a.splitRAM final)) ∧
      ∀ other, code other = prog → Good a c other (a.splitRAM m) (a.splitRAM final) →
       other = rows) ↔ (drive c m prog).2 = final := by
  have sound (rows : List (Row S R)) (h : code rows = prog)
      (g : Good a c rows (a.splitRAM m) (a.splitRAM final)) :
      drive c m prog = (rows,final) := by
    simpa only [a.join_split,h] using (global_iff a _ _ _ _).mp g
  constructor
  · rintro ⟨rows,⟨h,g⟩,_⟩
    rw [sound rows h g]
  · intro he
    refine ⟨(drive c m prog).1, ⟨generated_code _ _ _,?_⟩, ?_⟩
    · rw [global_iff,a.join_split,a.join_split,generated_code,← he]
    · intro other h g
      exact (congrArg Prod.fst (sound other h g)).symm
end
end GlobalRAM

namespace Compact
open SubSlabs GlobalRAM
noncomputable section
open Classical

abbrev Ctrl (S R : Nat) := Control S R
abbrev Cuts (S L R : Nat) := Bank S L → List (Snapshot S L R)

structure CompactWitness (S L R : Nat) where
  ledger : List (Ctrl S R)
  terminal : Ctrl S R
  cuts : Cuts S L R

variable {S L R : Nat} (a : Layout S L)
noncomputable def home (c : Ctrl S R) := a.owner c.head
noncomputable def view (u : Bank S L) (c : Ctrl S R) : Option (Ctrl S R) :=
  if u = home a c then some c else none

/-- At most the first pending crossing can enter on this tick. -/
noncomputable def readAt (t : Nat) (xs : List (Ctrl S R)) : Option (Ctrl S R) × List (Ctrl S R) :=
  match xs with
  | [] => (none,[])
  | y :: ys => if y.time = t then (some y,ys) else (none,xs)

noncomputable def fits (c d : Ctrl S R) : Option (Ctrl S R) → Prop
  | none => home a d = home a c
  | some e => e = d ∧ home a d ≠ home a c

noncomputable def arrive (u : Bank S L) (msg : Option (Ctrl S R)) :=
  msg.bind (view a u)

theorem idle (u : Bank S L) (c d : Ctrl S R) (msg : Option (Ctrl S R))
    (off : u ≠ home a c) (ok : fits a c d msg) :
    arrive a u msg = view a u d := by
  cases msg with
  | none =>
    change home a d = home a c at ok
    simp [arrive,view,ok,off]
  | some e =>
    simp only [fits] at ok
    simp [arrive,ok.1]

noncomputable def due (cap k : Nat) : Prop := 0 < k ∧ k % cap = 0

/-- A cut is read BEFORE this effect, after a possible return. -/
noncomputable def link (cap k : Nat) (c : Ctrl S R) (b : RAM L)
    (xs : List (Snapshot S L R)) : Prop :=
  due cap k → xs.head? = some ⟨c,b⟩

noncomputable def debit (cap k : Nat) (xs : List (Snapshot S L R)) :=
  if due cap k then xs.tail else xs

/-- Private replay in chronological coordinates. Idle ticks perform no RAM effect.
    The last call checks the terminal at the active bank and exhaustion everywhere. -/
noncomputable def scan (cap : Nat) (u : Bank S L) (terminal : Ctrl S R) (final : RAM L) :
    List (Op R) → Nat → List (Ctrl S R) → Option (Ctrl S R) →
    RAM L → Nat → List (Snapshot S L R) → Prop
  | [], _, led, ctrl, b, _, xs =>
    led = [] ∧ (∀ d, ctrl = some d → d = terminal) ∧ b = final ∧ xs = []
  | op :: tail, t, led, ctrl, b, k, xs =>
    let info := readAt (t+1) led
    match ctrl with
    | none => scan cap u terminal final tail (t+1) info.2 (arrive a u info.1) b k xs
    | some c =>
      let i := a.index c.head
      let p := effect c op tail.head? (b i)
      link cap k c b xs ∧ fits a c p.1 info.1 ∧
        scan cap u terminal final tail (t+1) info.2 (view a u p.1)
          (put b i p.2) (k+1) (debit cap k xs)

abbrev Clock (S L : Nat) := Bank S L → Nat
noncomputable def tick (u : Bank S L) (k : Clock S L) : Clock S L :=
  put k u (k u + 1)
noncomputable def pay (cap : Nat) (u : Bank S L) (k : Clock S L)
    (xs : Cuts S L R) : Cuts S L R :=
  put xs u (debit cap (k u) (xs u))

noncomputable def All (cap : Nat) (c : Ctrl S R) (p : List (Op R))
    (b z : Slices S L) (k : Clock S L) (led : List (Ctrl S R)) (endC : Ctrl S R)
    (xs : Cuts S L R) : Prop :=
  ∀ u, scan a cap u endC (z u) p c.time led (view a u c) (b u) (k u) (xs u)

/-- One inserted initial control for nonempty code. An empty program has no visits. -/
noncomputable def CompactChecked (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m final : RAM S) (w : CompactWitness S L R) : Prop :=
  let c := move init prog.head?
  0 < cap ∧ (prog ≠ [] → w.ledger.head? = some c) ∧
    All a cap c prog (a.splitRAM m) (a.splitRAM final) (fun _ => 0)
      (if prog = [] then w.ledger else w.ledger.tail) w.terminal w.cuts

theorem time_step (c : Ctrl S R) (o : Op R) (n : Option (Op R)) (v : Word) :
    (effect c o n v).1.time = c.time + 1 := by
  cases n <;> rfl

theorem advance (cap : Nat) (c : Ctrl S R) (op : Op R) (tail : List (Op R))
    (b z : Slices S L) (k : Clock S L) (led : List (Ctrl S R)) (e : Ctrl S R)
    (xs : Cuts S L R) :
    All a cap c (op :: tail) b z k led e xs ↔
      let u := home a c
      let p := effect c op tail.head? (a.join b c.head)
      let info := readAt (c.time+1) led
      link cap (k u) c (b u) (xs u) ∧ fits a c p.1 info.1 ∧
      All a cap p.1 tail (update a b c.head p.2) z (tick u k) info.2 e (pay cap u k xs) := by
  dsimp only
  let u := home a c
  let p := effect c op tail.head? (a.join b c.head)
  let info := readAt (c.time+1) led
  have tm : p.1.time = c.time+1 := time_step _ _ _ _
  have live : scan a cap u e (z u) (op :: tail) c.time led (view a u c) (b u) (k u) (xs u) ↔
      link cap (k u) c (b u) (xs u) ∧ fits a c p.1 info.1 ∧
      scan a cap u e (z u) tail p.1.time info.2 (view a u p.1)
        (update a b c.head p.2 u) (tick u k u) (pay cap u k xs u) := by
    rw [tm]
    have vu : view a u c = some c := if_pos rfl
    rw [vu,scan]
    simp [u,home,p,info,Layout.join,update,tick,pay,put]
  have away (v : Bank S L) (off : v ≠ u) (ok : fits a c p.1 info.1) :
      scan a cap v e (z v) (op :: tail) c.time led (view a v c) (b v) (k v) (xs v) ↔
      scan a cap v e (z v) tail p.1.time info.2 (view a v p.1)
        (update a b c.head p.2 v) (tick u k v) (pay cap u k xs v) := by
    have vv : view a v c = none := if_neg off
    rw [vv,scan,tm,← idle a v c p.1 info.1 off ok]
    simp [info,update,tick,pay,put,off,show v ≠ a.owner c.head from off]
  constructor
  · intro h
    obtain ⟨cut,valid,next⟩ := live.mp (h u)
    refine ⟨cut,valid,fun v => ?_⟩
    by_cases hv : v = u
    · subst v; exact next
    · exact (away v hv valid).mp (h v)
  · rintro ⟨cut,valid,next⟩ v
    by_cases hv : v = u
    · subst v; exact live.mpr ⟨cut,valid,next u⟩
    · exact (away v hv valid).mpr (next v)

/- Canonical projections. Only the proof and the producer use expanded rows. -/
noncomputable def emit (c d : Ctrl S R) (ys : List (Ctrl S R)) :=
  if home a d = home a c then ys else d :: ys

noncomputable def changes (c : Ctrl S R) : List (Row S R) → List (Ctrl S R)
  | [] => []
  | (_,d) :: rest => emit a c d (changes d rest)

noncomputable def finish (c : Ctrl S R) : List (Row S R) → Ctrl S R
  | [] => c
  | (_,d) :: rest => finish d rest

noncomputable def push (cap : Nat) (u : Bank S L) (k : Clock S L)
    (c : Ctrl S R) (b : RAM L) (ys : Cuts S L R) : Cuts S L R :=
  if due cap (k u) then put ys u (⟨c,b⟩ :: ys u) else ys

noncomputable def snapshots (cap : Nat) (c : Ctrl S R) (b : Slices S L) (k : Clock S L) :
    List (Row S R) → Cuts S L R
  | [] => fun _ => []
  | (op,d) :: rest =>
    let u := home a c
    let x := (effect c op (code rest).head? (a.join b c.head)).2
    push cap u k c (b u)
      (snapshots cap d (update a b c.head x) (tick u k) rest)

noncomputable def project (cap : Nat) (c : Ctrl S R) (b : Slices S L)
    (rows : List (Row S R)) : CompactWitness S L R :=
  ⟨if rows = [] then [] else c :: changes a c rows, finish c rows,
   snapshots a cap c b (fun _ => 0) rows⟩

noncomputable def ProjectsTo (cap : Nat) (c : Ctrl S R) (m : RAM S)
    (rows : List (Row S R)) (w : CompactWitness S L R) : Prop :=
  w = project a cap c (a.splitRAM m) rows

theorem cut_iff (cap : Nat) (u : Bank S L) (k : Clock S L)
    (c : Ctrl S R) (b : RAM L) (xs ys : Cuts S L R) :
    (link cap (k u) c b (xs u) ∧ pay cap u k xs = ys) ↔
      xs = push cap u k c b ys := by
  by_cases h : due cap (k u)
  · rw [push,if_pos h]
    constructor
    · rintro ⟨hl,rfl⟩
      funext v
      by_cases hv : v = u
      · subst v
        have hx := hl h
        simp [pay, put, debit,h]
        cases hh : xs u <;> simp [hh] at hx
        simp [hx]
      · simp [put,pay,hv]
    · rintro rfl
      constructor
      · simp [link,put]
      · funext v
        by_cases hv : v = u
        · subst v; simp [pay,put,debit,h]
        · simp [pay,put,hv]
  · have no : pay cap u k xs = xs := by
      funext v
      by_cases hv : v = u
      · subst v; simp [pay,put,debit,h]
      · simp [pay,put,hv]
    simp [link,h,no,push]

theorem future (c : Ctrl S R) (m : RAM S) (prog : List (Op R)) :
    ∀ y ∈ changes a c (drive c m prog).1, c.time < y.time := by
  induction prog generalizing c m with
  | nil => simp [drive,changes]
  | cons op tail ih =>
    let d := flatStep c m op tail.head?
    have he : d.1.time = c.time + 1 := time_step _ _ _ _
    change ∀ y ∈ emit a c d.1 (changes a d.1 (drive d.1 d.2 tail).1), _
    intro y hy
    unfold emit at hy
    have late (h : y ∈ changes a d.1 (drive d.1 d.2 tail).1) : c.time < y.time := by
      have := ih d.1 d.2 y h
      omega
    split at hy
    · exact late hy
    · rcases List.mem_cons.mp hy with rfl|h
      · omega
      · exact late h

theorem read_iff (c d : Ctrl S R) (xs ys : List (Ctrl S R))
    (tm : d.time = c.time+1) (late : ∀ y ∈ ys, d.time < y.time) :
    (fits a c d (readAt (c.time+1) xs).1 ∧ (readAt (c.time+1) xs).2 = ys) ↔
      xs = emit a c d ys := by
  have no : readAt (c.time+1) ys = (none,ys) := by
    cases ys with
    | nil => rfl
    | cons y tail =>
      have := late y (by simp)
      simp [readAt,show y.time ≠ c.time+1 by omega]
  constructor
  · cases xs with
    | nil => simp [readAt,fits,emit]; intro h eq; simp [h,← eq]
    | cons x rest =>
      by_cases hx : x.time = c.time + 1
      · simp only [readAt,if_pos hx,fits]
        rintro ⟨⟨rfl,hn⟩,rfl⟩; simp [emit,hn]
      · simp only [readAt,if_neg hx,fits]
        rintro ⟨h,rfl⟩; simp [emit,h]
  · rintro rfl
    by_cases h : home a d = home a c
    · simp only [emit,if_pos h,no,fits]; exact ⟨h,True.intro⟩
    · simp [emit,h,readAt,tm,fits]

theorem done (cap : Nat) (c : Ctrl S R) (b z : Slices S L) (k : Clock S L)
    (led : List (Ctrl S R)) (e : Ctrl S R) (xs : Cuts S L R) :
    All a cap c [] b z k led e xs ↔
      led = [] ∧ e = c ∧ xs = (fun _ => []) ∧ a.join b = a.join z := by
  constructor
  · intro h
    have live := h (home a c)
    rw [scan] at live
    refine ⟨live.1,(live.2.1 c (if_pos rfl)).symm,?_,?_⟩
    · funext u; have hh := h u; rw [scan] at hh; exact hh.2.2.2
    · apply congrArg a.join
      funext u; have hh := h u; rw [scan] at hh; exact hh.2.2.1
  · rintro ⟨rfl,he,rfl,h⟩ u
    subst e
    have bz : b = z := by simpa only [a.split_join] using congrArg a.splitRAM h
    subst z
    by_cases hv : u = home a c <;> simp [scan,view,hv]

/-- Characterization for every suffix, including clocks inside a partially filled slab. -/
theorem residual (cap : Nat) (c : Ctrl S R) (prog : List (Op R))
    (b z : Slices S L) (k : Clock S L) (led : List (Ctrl S R)) (e : Ctrl S R)
    (xs : Cuts S L R) :
    All a cap c prog b z k led e xs ↔
      let ans := drive c (a.join b) prog
      led = changes a c ans.1 ∧ e = finish c ans.1 ∧
      xs = snapshots a cap c b k ans.1 ∧ ans.2 = a.join z := by
  induction prog generalizing c b k led xs with
  | nil => simpa only [drive,changes,finish,snapshots] using done a cap c b z k led e xs
  | cons op tail ih =>
    rw [advance]
    dsimp only
    rw [ih,join_update,drive]
    let u := home a c
    let p := effect c op tail.head? (a.join b c.head)
    let mem := put (a.join b) c.head p.2
    let ans := drive p.1 mem tail
    have hc := cut_iff cap u k c (b u) xs (snapshots a cap p.1 (update a b c.head p.2) (tick u k) ans.1)
    have hr := read_iff a c p.1 led (changes a p.1 ans.1)
      (time_step _ _ _ _) (future a p.1 mem tail)
    simp only [flatStep,changes,finish,snapshots,generated_code]
    constructor
    · rintro ⟨cut,fit,after,term,cuts,memok⟩
      exact ⟨hr.mp ⟨fit,after⟩,term,hc.mp ⟨cut,cuts⟩,memok⟩
    · rintro ⟨ledger,term,cs,memok⟩
      obtain ⟨fit,after⟩ := hr.mpr ledger
      obtain ⟨cut,cuts⟩ := hc.mpr cs
      exact ⟨cut,fit,after,term,cuts,memok⟩

theorem witness_eq (x y : CompactWitness S L R) :
    x = y ↔ x.ledger = y.ledger ∧ x.terminal = y.terminal ∧ x.cuts = y.cuts := by
  cases x; cases y; simp

theorem exact_witness (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m final : RAM S) (w : CompactWitness S L R) :
    CompactChecked a cap init prog m final w ↔
      let c := move init prog.head?
      let ans := drive c m prog
      0 < cap ∧ ProjectsTo a cap c m ans.1 w ∧ ans.2 = final := by
  unfold CompactChecked ProjectsTo
  dsimp only
  rw [residual,a.join_split,a.join_split,witness_eq]
  cases prog with
  | nil => simp [project,drive,changes,and_assoc]
  | cons op tail =>
    have ne : (drive (move init (some op)) m (op::tail)).1 ≠ [] := by simp [drive]
    simp only [project,List.head?_cons, ne, if_neg, List.cons_ne_nil, not_false_eq_true,
      true_implies,and_assoc]
    cases hw : w.ledger <;> simp [and_assoc]

theorem soundness (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m final : RAM S) (w : CompactWitness S L R)
    (valid : CompactChecked a cap init prog m final w) :
    let c := move init prog.head?
    ∃ rows, code rows = prog ∧ Good a c rows (a.splitRAM m) (a.splitRAM final) ∧
      ProjectsTo a cap c m rows w ∧ drive c m prog = (rows,final) := by
  let c := move init prog.head?
  have h := (exact_witness a cap init prog m final w).mp valid
  refine ⟨(drive c m prog).1, generated_code _ _ _, ?_, h.2.1, ?_⟩
  · rw [global_iff,a.join_split,a.join_split,generated_code]
    exact Prod.ext rfl h.2.2
  · exact Prod.ext rfl h.2.2

theorem completeness (cap : Nat) (pos : 0 < cap) (init : Ctrl S R)
    (prog : List (Op R)) (m final : RAM S) (rows : List (Row S R))
    (run : drive (move init prog.head?) m prog = (rows,final)) :
    ∃ w, CompactChecked a cap init prog m final w ∧
       ProjectsTo a cap (move init prog.head?) m rows w := by
  refine ⟨project a cap (move init prog.head?) (a.splitRAM m) rows, ?_, rfl⟩
  rw [exact_witness]
  dsimp only
  rw [run]
  exact ⟨pos,rfl,rfl⟩

theorem unique (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m x y : RAM S) (w v : CompactWitness S L R)
    (h : CompactChecked a cap init prog m x w)
    (g : CompactChecked a cap init prog m y v) : w = v ∧ x = y := by
  rw [exact_witness] at h g
  exact ⟨h.2.1.trans g.2.1.symm,h.2.2.symm.trans g.2.2⟩

/-- The incoming control, including a resume, and all words must match.
    Once linked the suffix can be evaluated from the supplied cut alone. -/
theorem restart (cap k : Nat) (cut : due cap k) (u : Bank S L)
    (e c : Ctrl S R) (z b : RAM L) (op : Op R) (tail : List (Op R)) (t : Nat)
    (led : List (Ctrl S R)) (q : Snapshot S L R) (qs : List (Snapshot S L R)) :
    scan a cap u e z (op::tail) t led (some c) b k (q::qs) ↔
      q = ⟨c,b⟩ ∧
      scan a cap u e z (op::tail) t led (some q.control) q.memory k (q::qs) := by
  constructor
  · intro h
    have eq : q = ⟨c,b⟩ := by
      have hl := h
      rw [scan] at hl
      exact Option.some.inj (hl.1 cut)
    exact ⟨eq,by subst q; exact h⟩
  · rintro ⟨rfl,h⟩; exact h

noncomputable def charge (cap n : Nat) := (n-1)/cap

theorem charge_step (cap k : Nat) :
    charge cap (k+1) = charge cap k + if due cap k then 1 else 0 := by
  cases k with
  | zero => simp [charge,due]
  | succ k =>
    simp only [charge,Nat.add_sub_cancel,due,Nat.succ_pos,true_and]
    exact (Nat.succ_div (a:=k) (b:=cap)).trans (by simp only [Nat.dvd_iff_mod_eq_zero])

theorem snapshot_cost (cap : Nat) (u : Bank S L) (c : Ctrl S R) (b : Slices S L)
    (k : Clock S L) (rows : List (Row S R)) :
    (snapshots a cap c b k rows u).length + charge cap (k u) =
      charge cap (k u + (jobs a u c rows).length) := by
  induction rows generalizing c b k with
  | nil => simp [snapshots,jobs,timeline]
  | cons hd tail ih =>
    obtain ⟨op,d⟩ := hd
    let x := (effect c op (code tail).head? (a.join b c.head)).2
    have hh := ih d (update a b c.head x) (tick (home a c) k)
    rw [snapshots,jobs_cons]
    by_cases e : u = home a c
    · subst u
      have kt : tick (home a c) k (home a c) = k (home a c)+1 := if_pos rfl
      rw [kt,charge_step, Nat.add_assoc] at hh
      rw [if_pos (show a.owner c.head = home a c from rfl)]
      unfold push
      split
      next h =>
        rw [if_pos h] at hh
        simp only [put,if_pos rfl,List.length_cons]
        change (_ + 1) + _ = _
        rw [← Nat.add_assoc,Nat.add_right_comm] at hh
        exact hh
      next h =>
        rw [if_neg h,Nat.add_zero] at hh
        exact hh
    · have kt : tick (home a c) k u = k u := if_neg e
      rw [kt] at hh
      rw [if_neg (show a.owner c.head ≠ u from Ne.symm e),Nat.zero_add]
      unfold push
      split
      · simp only [put,if_neg e]; exact hh
      · exact hh

theorem cut_count (cap : Nat) (c : Ctrl S R) (m : RAM S) (rows : List (Row S R))
    (w : CompactWitness S L R) (pr : ProjectsTo a cap c m rows w) (u : Bank S L) :
    (w.cuts u).length = ((jobs a u c rows).length - 1) / cap := by
  unfold ProjectsTo at pr
  subst w
  simpa [charge,project] using snapshot_cost a cap u c (a.splitRAM m) (fun _ => 0) rows
end
end Compact

namespace Schedule
open GlobalRAM Compact SubSlabs
noncomputable section
open Classical
variable {S L R : Nat} (a : Layout S L)

noncomputable def restAt (t : Nat) (led : List (Ctrl S R)) : Nat → List (Ctrl S R)
  | 0 => led
  | n+1 => restAt (t+1) (readAt (t+1) led).2 n

noncomputable def Quiet (u : Bank S L) (t d : Nat) (led : List (Ctrl S R)) : Prop :=
  ∀ y ∈ led, t < y.time → y.time ≤ t+d → home a y ≠ u

theorem quiet_step (u : Bank S L) (t d : Nat) (led : List (Ctrl S R))
    (h : Quiet a u t (d+1) led) :
    arrive a u (readAt (t+1) led).1 = none ∧
    Quiet a u (t+1) d (readAt (t+1) led).2 := by
  cases led with
  | nil => simp [readAt,arrive,Quiet]
  | cons y ys =>
    by_cases ht : y.time = t+1
    · have ho := h y (by simp) (by omega) (by omega)
      simp only [readAt, if_pos ht]
      refine ⟨by simp [arrive,view,Ne.symm ho], ?_⟩
      intro z hz lo hi
      exact h z (List.mem_cons_of_mem y hz) (by omega) (by omega)
    · simp only [readAt, if_neg ht]
      refine ⟨rfl,?_⟩
      intro z hz lo hi
      exact h z hz (by omega) (by omega)

/-- Arbitrary ledger. Consume only what readAt would actually consume. -/
theorem skip_idle (cap : Nat) (u : Bank S L) (e : Ctrl S R) (z : RAM L)
    (p q : List (Op R)) (t : Nat) (led : List (Ctrl S R))
    (b : RAM L) (k : Nat) (xs : List (Snapshot S L R))
    (h : Quiet a u t p.length led) :
    scan a cap u e z (p ++ q) t led none b k xs ↔
    scan a cap u e z q (t+p.length) (restAt t led p.length) none b k xs := by
  induction p generalizing t led with
  | nil => simp [restAt]
  | cons op p ih =>
    obtain ⟨ha,hq⟩ := quiet_step a u t p.length led h
    rw [List.cons_append,scan,ha,List.length_cons,restAt,
        show t+(p.length+1) = t+1+p.length by omega]
    exact ih _ _ hq

noncomputable def Ordered (t : Nat) : List (Ctrl S R) → Prop
  | [] => True
  | y :: ys => t < y.time ∧ Ordered y.time ys

theorem ordered_rest (d t : Nat) (led : List (Ctrl S R)) (h : Ordered t led) :
    restAt t led d = led.dropWhile (fun y => decide (y.time ≤ t+d)) := by
  induction d generalizing t led with
  | zero =>
    cases led with
    | nil => rfl
    | cons y ys =>
      rw [Ordered] at h
      simp [restAt,List.dropWhile, Nat.not_le.mpr h.1]
  | succ d ih =>
    rw [restAt, show t+(d+1) = t+1+d by omega]
    cases led with
    | nil => exact ih _ _ (by trivial)
    | cons y ys =>
      rw [Ordered] at h
      by_cases ht : y.time = t+1
      · have ho : Ordered (t+1) ys := ht ▸ h.2
        simp [readAt,ht,List.dropWhile,ih (t+1) ys ho]
      · have ho : Ordered (t+1) (y::ys) := by rw [Ordered]; exact ⟨by omega,h.2⟩
        rw [readAt,if_neg ht]
        exact ih _ _ ho

/-- A whole idle interval becomes one drop of the chronological prefix. -/
theorem skip_ordered (cap : Nat) (u : Bank S L) (e : Ctrl S R) (z : RAM L)
    (p q : List (Op R)) (t : Nat) (led : List (Ctrl S R))
    (b : RAM L) (k : Nat) (xs : List (Snapshot S L R))
    (h : Quiet a u t p.length led) (ord : Ordered t led) :
    scan a cap u e z (p ++ q) t led none b k xs ↔
    scan a cap u e z q (t+p.length)
      (led.dropWhile (fun y => decide (y.time ≤ t+p.length))) none b k xs := by
  rw [skip_idle a cap u e z p q t led b k xs h,ordered_rest _ _ _ ord]

/-- The coordinator stores public lookahead, the crossing claim, and the next
    return (if any). No private memory, register simulations or expanded rows. -/
structure Job (S R : Nat) where
  time : Nat
  op : Op R
  look : Option (Op R)
  notice : Option (Ctrl S R)
  back : Option (Ctrl S R)

structure Plan (S L R : Nat) where
  queues : Bank S L → List (Job S R)
  arrivals : Bank S L → Option (Ctrl S R)
  last : Bank S L
  pending : List (Ctrl S R)

noncomputable def target (u : Bank S L) (msg : Option (Ctrl S R)) :=
  match msg with
  | none => u
  | some d => home a d

noncomputable def task (u : Bank S L) (op : Op R) (look : Option (Op R)) (t : Nat)
    (msg : Option (Ctrl S R)) (p : Plan S L R) : Job S R :=
  ⟨t, op, look, msg, if msg = none then none else p.arrivals u⟩

noncomputable def prepend (u : Bank S L) (op : Op R) (look : Option (Op R)) (t : Nat)
    (msg : Option (Ctrl S R)) (p : Plan S L R) : Plan S L R :=
  ⟨put p.queues u (task u op look t msg p :: p.queues u),
   match msg with
   | none => p.arrivals
   | some d => put p.arrivals (home a d) (some d),
   p.last,p.pending⟩

/-- Dispatch once per instruction by the most recent owner. Backward linking
    during unwinding associates an exit with the first subsequent arrival. -/
noncomputable def build : List (Op R) → Nat → Bank S L → List (Ctrl S R) → Plan S L R
  | [], _, u, led => ⟨fun _ => [],fun _ => none,u,led⟩
  | op :: tail, t, u, led =>
    let info := readAt (t+1) led
    prepend a u op tail.head? t info.1 (build tail (t+1) (target a u info.1) info.2)

noncomputable def first (p : Plan S L R) (c : Ctrl S R) (v : Bank S L) :=
  if v = home a c then some c else p.arrivals v

theorem away (p : Plan S L R) (c d : Ctrl S R) (v : Bank S L)
    (op : Op R) (look : Option (Op R)) (t : Nat) (msg : Option (Ctrl S R))
    (h : fits a c d msg) (off : v ≠ home a c) :
    first a (prepend a (home a c) op look t msg p) c v = first a p d v := by
  cases msg with
  | none =>
    change home a d = home a c at h
    simp [first,prepend,h,off]
  | some y =>
    rw [fits] at h
    simp [first,prepend,put,h.1,off]

theorem next_owner (c d : Ctrl S R) (msg : Option (Ctrl S R)) (h : fits a c d msg) :
    target a (home a c) msg = home a d := by
  cases msg with
  | none => exact Eq.symm h
  | some y => rw [fits] at h; simp [target,h.1]

noncomputable def after (d : Ctrl S R) (j : Job S R) :=
  if j.notice = none then some d else j.back

theorem back_link (p : Plan S L R) (c d : Ctrl S R)
    (op : Op R) (look : Option (Op R)) (t : Nat) (msg : Option (Ctrl S R))
    (h : fits a c d msg) :
    after d (task (home a c) op look t msg p) = first a p d (home a c) := by
  cases msg with
  | none =>
    change home a d = home a c at h
    simp [after,task,first,h]
  | some y =>
    rw [fits] at h
    simp [after,task,first,Ne.symm h.2]

/-- The local clock and unconsumed supplied cuts are threaded for validation.
    This augmented state is distinct from the physical snapshot. -/
structure State (S L R : Nat) where
  ctrl : Option (Ctrl S R)
  mem : RAM L
  k : Nat
  cuts : List (Snapshot S L R)

noncomputable def step (cap : Nat) (s : State S L R) (j : Job S R) :
    Option (State S L R) :=
  match s.ctrl with
  | none => none
  | some c =>
    let i := a.index c.head
    let r := effect c j.op j.look (s.mem i)
    if c.time = j.time ∧ link cap s.k c s.mem s.cuts ∧ fits a c r.1 j.notice then
      some ⟨after r.1 j,put s.mem i r.2,s.k+1,debit cap s.k s.cuts⟩
    else none

noncomputable def start (p : Plan S L R) (c : Ctrl S R) (b : Slices S L)
    (k : Clock S L) (xs : Cuts S L R) (v : Bank S L) : State S L R :=
  ⟨first a p c v,b v,k v,xs v⟩

noncomputable def stop (p : Plan S L R) (e : Ctrl S R) (z : Slices S L)
    (v : Bank S L) (n : Nat) : State S L R :=
  ⟨if v = p.last then some e else none,z v,n,[]⟩

noncomputable def accepts (cap : Nat) (p : Plan S L R) (c : Ctrl S R)
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R)
    (v : Bank S L) : Prop :=
  ∃ n, run (step a cap) (start a p c b k xs v) (p.queues v) = some (stop p e z v n)

noncomputable def scheduled (cap : Nat) (p : Plan S L R) (c : Ctrl S R)
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R) : Prop :=
  p.pending = [] ∧ ∀ v, accepts a cap p c b z k e xs v

theorem active (cap : Nat) (p : Plan S L R) (c : Ctrl S R) (op : Op R)
    (look : Option (Op R)) (msg : Option (Ctrl S R))
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R) :
    let u := home a c
    let r := effect c op look (a.join b c.head)
    accepts a cap (prepend a u op look c.time msg p) c b z k e xs u ↔
      link cap (k u) c (b u) (xs u) ∧ fits a c r.1 msg ∧
      accepts a cap p r.1 (update a b c.head r.2) z (tick u k) e (pay cap u k xs) u := by
  dsimp only
  let u := home a c
  let r := effect c op look (a.join b c.head)
  let j := task u op look c.time msg p
  let q := prepend a u op look c.time msg p
  have hq : q.queues u = j :: p.queues u := if_pos rfl
  have hs : start a q c b k xs u = ⟨some c,b u,k u,xs u⟩ := by
    simp [start,first,u]
  have he (n : Nat) : stop q e z u n = stop p e z u n := rfl
  have st : step a cap (start a q c b k xs u) j =
      if link cap (k u) c (b u) (xs u) ∧ fits a c r.1 msg then
        some (start a p r.1 (update a b c.head r.2) (tick u k) (pay cap u k xs) u)
      else none := by
    rw [hs]
    have eq : (b u (a.index c.head)) = a.join b c.head := rfl
    simp only [step,eq,show j.op = op from rfl,show j.time = c.time from rfl,
      show j.look = look from rfl,show j.notice = msg from rfl,true_and]
    split
    next h =>
      have ha : after r.1 j = first a p r.1 u := back_link a p c r.1 op look c.time msg h.2
      change some (State.mk (after r.1 j) _ _ _) = _
      rw [ha]
      simp [start,update,put,pay,tick,u,home,r]
    next => rfl
  unfold accepts
  change (∃ n, run _ (start a q c b k xs u) (q.queues u) = some (stop q e z u n)) ↔ _
  simp only [hq,run,st,he]
  split
  next h => exact ⟨fun hh => ⟨h.1,h.2,hh⟩,fun hh => hh.2.2⟩
  next h =>
    constructor
    · rintro ⟨n,hn⟩; cases hn
    · intro hh; exact False.elim (h ⟨hh.1,hh.2.1⟩)

theorem other (cap : Nat) (p : Plan S L R) (c : Ctrl S R) (op : Op R)
    (look : Option (Op R)) (msg : Option (Ctrl S R))
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R)
    (v : Bank S L) (off : v ≠ home a c)
    (fit : fits a c (effect c op look (a.join b c.head)).1 msg) :
    let u := home a c
    let r := effect c op look (a.join b c.head)
    accepts a cap (prepend a u op look c.time msg p) c b z k e xs v ↔
    accepts a cap p r.1 (update a b c.head r.2) z (tick u k) e (pay cap u k xs) v := by
  dsimp only
  unfold accepts start
  rw [away a p c _ v op look c.time msg fit off]
  simp [prepend,stop,update,put,tick,pay,off,show v ≠ a.owner c.head from off]

theorem dispatch (cap : Nat) (p : Plan S L R) (c : Ctrl S R) (op : Op R)
    (look : Option (Op R)) (msg : Option (Ctrl S R))
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R) :
    let u := home a c
    let r := effect c op look (a.join b c.head)
    scheduled a cap (prepend a u op look c.time msg p) c b z k e xs ↔
      link cap (k u) c (b u) (xs u) ∧ fits a c r.1 msg ∧
      scheduled a cap p r.1 (update a b c.head r.2) z (tick u k) e (pay cap u k xs) := by
  dsimp only
  have act := active a cap p c op look msg b z k e xs
  constructor
  · rintro ⟨pending,all⟩
    obtain ⟨cut,fit,ok⟩ := act.mp (all (home a c))
    refine ⟨cut,fit,pending,fun v => ?_⟩
    by_cases h : v = home a c
    · subst v; exact ok
    · exact (other a cap p c op look msg b z k e xs v h fit).mp (all v)
  · rintro ⟨cut,fit,pending,all⟩
    refine ⟨pending,fun v => ?_⟩
    by_cases h : v = home a c
    · subst v; exact act.mpr ⟨cut,fit,all _⟩
    · exact (other a cap p c op look msg b z k e xs v h fit).mpr (all v)

/-- Even for malformed ledgers: no assumption about their origin, order or honesty. -/
theorem schedule_iff (cap : Nat) (c : Ctrl S R) (prog : List (Op R))
    (b z : Slices S L) (k : Clock S L) (led : List (Ctrl S R)) (e : Ctrl S R)
    (xs : Cuts S L R) :
    scheduled a cap (build a prog c.time (home a c) led) c b z k e xs ↔
    All a cap c prog b z k led e xs := by
  induction prog generalizing c b k led xs with
  | nil =>
    rw [done]
    constructor
    · rintro ⟨p,all⟩
      have live := all (home a c)
      simp [accepts,start,first,build,stop,run] at live
      refine ⟨p,?_,?_,?_⟩
      · exact live.1.symm
      · funext v; have hv := all v
        simp [accepts,start,first,build,stop,run] at hv
        exact hv.2.2
      · apply congrArg a.join
        funext v; have hv := all v
        simp [accepts,start,first,build,stop,run] at hv
        exact hv.2.1
    · rintro ⟨rfl,he,rfl,h⟩
      have bz : b = z := by simpa only [a.split_join] using congrArg a.splitRAM h
      subst e; subst z
      exact ⟨rfl,fun v => ⟨k v,rfl⟩⟩
  | cons op tail ih =>
    rw [build]
    refine Iff.trans (dispatch a cap _ c op tail.head? _ b z k e xs) (Iff.trans ?_ (advance a cap c op tail b z k led e xs).symm)
    dsimp only
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hf
    rw [next_owner a c _ _ hf,← ih,time_step]

/-- A reference route (time,owner), for the proof only. -/
noncomputable def route : List (Op R) → Nat → Bank S L → List (Ctrl S R) →
    List (Nat × Bank S L)
  | [], _, _, _ => []
  | _ :: tail, t, u, led =>
    let info := readAt (t+1) led
    (t,u) :: route tail (t+1) (target a u info.1) info.2

theorem coverage (prog : List (Op R)) (t : Nat) (u : Bank S L) (led : List (Ctrl S R)) :
    (route a prog t u led).map Prod.fst = List.range' t prog.length := by
  induction prog generalizing t u led with
  | nil => rfl
  | cons op tail ih =>
    rw [route,List.map_cons,List.length_cons,ih]; rfl

theorem queue_times (prog : List (Op R)) (t : Nat) (u v : Bank S L)
    (led : List (Ctrl S R)) :
    ((build a prog t u led).queues v).map Job.time =
      ((route a prog t u led).filter (fun x => decide (x.2 = v))).map Prod.fst := by
  induction prog generalizing t u led with
  | nil => rfl
  | cons op tail ih =>
    by_cases eq : u = v
    · subst u; simp [build,prepend,put,task,route,ih]
    · simp [build,prepend,put,task,route,eq,Ne.symm eq,ih]

/-- For any accepted suffix, dispatch agrees with the global trace, including returns. -/
theorem trace_route (cap : Nat) (c : Ctrl S R) (prog : List (Op R))
    (b z : Slices S L) (k : Clock S L) (led : List (Ctrl S R)) (e : Ctrl S R)
    (xs : Cuts S L R) (valid : All a cap c prog b z k led e xs) :
    route a prog c.time (home a c) led =
      (timeline c (drive c (a.join b) prog).1).map
        (fun j => (j.entry.time, home a j.entry)) := by
  induction prog generalizing c b k led xs with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨_,hf,ht⟩ := (advance a cap c op tail b z k led e xs).mp valid
    have hs := ih _ _ _ _ _ ht
    rw [join_update,time_step] at hs
    rw [route,next_owner a c _ _ hf,hs,drive,timeline,List.map_cons]
    rfl

/-- Canonical slicing by cap. A bounded recursion avoids any partial definition. -/
noncomputable def split {A : Type} (cap : Nat) : Nat → List A → List (List A)
  | 0, _ => []
  | fuel+1, xs =>
    if xs = [] then [] else xs.take cap :: split cap fuel (xs.drop cap)

theorem split_valid {A : Type} (cap : Nat) (pos : 0 < cap) (fuel : Nat)
    (xs : List A) (bound : xs.length ≤ fuel) :
    partition cap xs (split cap fuel xs) := by
  induction fuel generalizing xs with
  | zero =>
    have h : xs = [] := by cases xs <;> simp_all
    subst xs; simp [partition,split,pos]
  | succ n ih =>
    by_cases h : xs = []
    · subst xs; simp [partition,split,pos]
    have l : 0 < xs.length := List.length_pos_iff.mpr h
    have rem := ih (xs.drop cap) (by rw [List.length_drop]; omega)
    rw [split,if_neg h]
    refine ⟨pos,?_,?_⟩
    · rw [List.flatten_cons,rem.2.1,List.take_append_drop]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hm
      · rw [List.length_take]; omega
      · exact rem.2.2 _ hm

noncomputable def chains (cap : Nat) (p : Plan S L R) (c : Ctrl S R)
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R)
    (parts : Bank S L → List (List (Job S R))) : Prop :=
  p.pending = [] ∧ ∀ v, ∃ n cuts,
    chain (step a cap) (start a p c b k xs v) (stop p e z v n) (parts v) cuts ∧
    ∀ other, chain (step a cap) (start a p c b k xs v) (stop p e z v n)
      (parts v) other → other = cuts

theorem chains_iff (cap : Nat) (p : Plan S L R) (c : Ctrl S R)
    (b z : Slices S L) (k : Clock S L) (e : Ctrl S R) (xs : Cuts S L R)
    (parts : Bank S L → List (List (Job S R)))
    (hp : ∀ v, partition cap (p.queues v) (parts v)) :
    chains a cap p c b z k e xs parts ↔ scheduled a cap p c b z k e xs := by
  unfold chains scheduled accepts
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply exists_congr
  intro n
  exact checked_iff _ _ _ _ (hp v) _ _

/-- A live boundary reads exactly the stored physical snapshot, including a
    reinstalled control after a gap. The list tail is verifier bookkeeping. -/
theorem before_effect (cap : Nat) (s out : State S L R) (j : Job S R)
    (ok : step a cap s j = some out) :
    out.k = s.k + 1 ∧ ∃ c, s.ctrl = some c ∧ c.time = j.time ∧
    (due cap s.k → s.cuts.head? = some ⟨c,s.mem⟩) := by
  unfold step at ok
  cases h : s.ctrl with
  | none => simp [h] at ok
  | some c =>
    rw [h] at ok
    dsimp only at ok
    split at ok
    next h =>
      cases ok
      exact ⟨rfl,c,rfl,h.1,h.2.1⟩
    next => cases ok

theorem clock_run (cap : Nat) (s out : State S L R) (js : List (Job S R))
    (ok : run (step a cap) s js = some out) : out.k = s.k + js.length := by
  induction js generalizing s with
  | nil => simp [run] at ok; subst out; rfl
  | cons j js ih =>
    rw [run] at ok
    cases hs : step a cap s j with
    | none => simp [hs] at ok
    | some mid =>
      rw [hs] at ok
      have ht := ih mid ok
      have hh := (before_effect a cap s mid j hs).1
      rw [List.length_cons]; omega

theorem cut_link (cap : Nat) (s mid out : State S L R) (left : List (Job S R))
    (j : Job S R) (right : List (Job S R))
    (l : run (step a cap) s left = some mid)
    (r : run (step a cap) mid (j::right) = some out)
    (boundary : due cap (s.k + left.length)) :
    ∃ c, mid.ctrl = some c ∧ c.time = j.time ∧ mid.cuts.head? = some ⟨c,mid.mem⟩ := by
  rw [← clock_run a cap s mid left l] at boundary
  rw [run] at r
  cases hs : step a cap mid j with
  | none => simp [hs] at r
  | some v =>
    obtain ⟨_,c,hc,ht,hq⟩ := before_effect a cap mid v j hs
    exact ⟨c,hc,ht,hq boundary⟩

noncomputable def blocks (cap : Nat) (p : Plan S L R) (v : Bank S L) :=
  split cap (p.queues v).length (p.queues v)

/-- d4 acceptance with canonical chunks. No full trace or global execution is supplied. -/
noncomputable def BlockChecked (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m final : RAM S) (w : CompactWitness S L R) : Prop :=
  let c := move init prog.head?
  let p := build a prog c.time (home a c) (if prog = [] then w.ledger else w.ledger.tail)
  0 < cap ∧ (prog ≠ [] → w.ledger.head? = some c) ∧
    chains a cap p c (a.splitRAM m) (a.splitRAM final) (fun _ => 0)
      w.terminal w.cuts (blocks cap p)

theorem block_iff (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m final : RAM S) (w : CompactWitness S L R) :
    BlockChecked a cap init prog m final w ↔ CompactChecked a cap init prog m final w := by
  unfold BlockChecked CompactChecked
  dsimp only
  apply and_congr_right
  intro pos
  apply and_congr_right
  intro _
  exact Iff.trans (chains_iff a cap _ _ _ _ _ _ _ _ (fun _ =>
    split_valid cap pos _ _ (Nat.le_refl _))) (schedule_iff a cap _ _ _ _ _ _ _ _)

theorem exact_blocks (cap : Nat) (init : Ctrl S R) (prog : List (Op R))
    (m final : RAM S) (w : CompactWitness S L R) :
    BlockChecked a cap init prog m final w ↔
      let c := move init prog.head?
      let ans := drive c m prog
      0 < cap ∧ ProjectsTo a cap c m ans.1 w ∧ ans.2 = final :=
  (block_iff a cap init prog m final w).trans (exact_witness a cap init prog m final w)
end
end Schedule

/- Aggregate accounting for the local memory portion of the witness. -/
namespace Budget
open SubSlabs GlobalRAM Compact Schedule
variable {S L R : Nat}

noncomputable def total {n : Nat} (f : Fin n → Nat) : Nat :=
  Fin.foldr n (fun i acc => f i + acc) 0

private theorem unroll {n : Nat} (f : Fin (n+1) → Nat) :
    total f = f 0 + total (fun i : Fin n => f i.succ) := by
  unfold total
  rw [Fin.foldr_succ]

private theorem add_one {n : Nat} (u : Fin n) (f g : Fin n → Nat)
    (step : ∀ i, f i = (if u = i then 1 else 0) + g i) :
    total f = 1 + total g := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    rw [unroll f, unroll g]
    cases u using Fin.cases with
    | zero =>
      have eq : (fun i : Fin n => f i.succ) = (fun i => g i.succ) := by
        funext i
        simpa [Ne.symm (Fin.succ_ne_zero i)] using step i.succ
      rw [eq,step 0,if_pos rfl,Nat.add_assoc]
    | succ u =>
      have eq := ih u (fun i => f i.succ) (fun i => g i.succ)
        (fun i => by simpa only [Fin.succ_inj] using step i.succ)
      rw [eq,step 0,if_neg (Fin.succ_ne_zero u)]
      omega

private theorem aggregate {n : Nat} (f g : Fin n → Nat) (cap : Nat)
    (bound : ∀ i, f i * cap ≤ g i) : total f * cap ≤ total g := by
  induction n with
  | zero => simp [total,Fin.foldr_zero]
  | succ n ih =>
    rw [unroll f, unroll g, Nat.add_mul]
    exact Nat.add_le_add (bound 0) (ih _ _ (fun i => bound i.succ))

theorem total_jobs (a : Layout S L) (c : Control S R) (rows : List (Row S R)) :
    total (fun u => (jobs a u c rows).length) = rows.length := by
  induction rows generalizing c with
  | nil =>
    suffices ∀ n, total (fun _ : Fin n => 0) = 0 from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [unroll,Nat.zero_add]; exact ih
  | cons hd tail ih =>
    obtain ⟨op,d⟩ := hd
    rw [add_one (a.owner c.head) _ _ (fun u => jobs_cons a u c d op tail),ih d]
    simp [Nat.add_comm]

noncomputable def count (w : CompactWitness S L R) :=
  total (fun u => (w.cuts u).length)

/-- Every internal snapshot charges a disjoint group of cap active effects. -/
theorem snapshot_budget (a : Layout S L) (cap : Nat) (init : Control S R)
    (prog : List (Op R)) (m final : RAM S) (w : CompactWitness S L R)
    (ok : BlockChecked a cap init prog m final w) : count w * cap ≤ prog.length := by
  obtain ⟨rows,pin,_,pr,_⟩ :=
    soundness a cap init prog m final w ((block_iff a cap init prog m final w).mp ok)
  let c := move init prog.head?
  have len : rows.length = prog.length := by rw [← pin]; simp [code]
  refine Nat.le_trans (aggregate (fun u => (w.cuts u).length)
    (fun u => (jobs a u c rows).length) cap ?_) ?_
  · intro u
    dsimp only
    rw [Compact.cut_count a cap c m rows w pr u]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  · exact Nat.le_of_eq ((total_jobs a c rows).trans len)

/-- With P² equal banks and T ≤ P * cap, charge only the L memory words
    in each snapshot. Control, ledger and terminal fields are additional. -/
theorem memory_budget (a : Layout S L) (cap P : Nat) (init : Control S R)
    (prog : List (Op R)) (m final : RAM S) (w : CompactWitness S L R)
    (ok : BlockChecked a cap init prog m final w)
    (banks : S / L = P * P) (pos : 0 < P) (fitsTime : prog.length ≤ P * cap) :
    count w ≤ P ∧ count w * L ≤ S / P := by
  have le := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (snapshot_budget a cap init prog m final w ok) fitsTime)
    ((block_iff a cap init prog m final w).mp ok).1
  refine ⟨le,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_right P le))
    (by rw [← banks,Nat.div_mul_cancel a.tiles]; exact Nat.le_refl _)
end Budget

end INV52
