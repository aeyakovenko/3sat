import LangtonsAntArithRefinement
import Std

namespace SixSlotZeroMarkerCarry
open LangtonsAntArithRefinement

structure Cut where
  i : Nat
  tape : Nat → Bool

def setBit (tape : Nat → Bool) (i : Nat) (v : Bool) :=
  fun j => if j = i then v else tape j

def tick (s : Cut) : Cut :=
  if s.tape s.i then ⟨s.i+1,setBit s.tape s.i false⟩
  else ⟨0,setBit s.tape s.i true⟩

inductive Path (bound : Nat) : Nat → Cut → Cut → Prop
  | stop (s) : Path bound 0 s s
  | next {n s t} : s.i < bound → Path bound n (tick s) t → Path bound (n+1) s t

theorem liftBound {a b : Nat} (h : a ≤ b) {n s t} (path : Path a n s t) :
    Path b n s t := by
  induction path with
  | stop => exact .stop _
  | next hp _ ih => exact .next (Nat.lt_of_lt_of_le hp h) ih

theorem append {bound n m : Nat} {s t u} (left : Path bound n s t)
    (right : Path bound m t u) : Path bound (m+n) s u := by
  induction left with
  | stop => exact right
  | next h _ ih => exact .next h (ih right)

def budget : Nat → Nat
  | 0 => 0
  | n+1 => (budget n+1)+(budget n+1)

-- Overflow restores all previously empty bits and visits the first address
-- outside the certified segment only at the ending cut.
theorem overflow (n : Nat) (m : Nat → Bool)
    (empty : ∀ i, i<n → m i=false) :
    Path n (budget n) ⟨0,m⟩ ⟨n,m⟩ := by
  induction n generalizing m with
  | zero => exact .stop _
  | succ n ih =>
    have h : n < n+1 := by omega
    have init := liftBound (Nat.le_succ n) (ih m (fun i hi => empty i (by omega)))
    let bumped := setBit m n true
    have toBumped : Path (n+1) 1 ⟨n,m⟩ ⟨0,bumped⟩ := by
      apply Path.next h
      simpa [tick,empty n h,bumped] using (Path.stop (bound:=n+1) ⟨0,bumped⟩)
    have middle := liftBound (Nat.le_succ n) (ih bumped (fun i hi => by
      have he : i ≠ n := by omega
      simpa [bumped,setBit,he] using empty i (by omega)))
    have erase : setBit bumped n false = m := by
      funext i
      by_cases hi : i=n
      · subst i
        simp [setBit,empty n h]
      · simp [setBit,bumped,hi]
    have ender : Path (n+1) 1 ⟨n,bumped⟩ ⟨n+1,m⟩ := by
      apply Path.next h
      simpa [tick,bumped,setBit,show setBit (setBit m n true) n false = m from erase] using
        (Path.stop (bound:=n+1) ⟨n+1,m⟩)
    have path := append (append (append init toBumped) middle) ender
    have len : 1+(budget n+(1+budget n)) = budget (n+1) := by simp [budget]; omega
    rw [len] at path
    exact path

theorem budgetExact (n : Nat) : budget n + 2 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, ← ih]
    simp [budget]
    omega

-- This is the concrete LOAD-cut transition. The reset occurs after a
-- zero reply; the self reply triggers an aliased raw write of zero.
theorem zeroReply (m : Nat → Nat) (p x : Nat) (f : Nat → Nat) (h : m p=0) :
    stepDual .alssPX .p .c 0 (fun _ y => f y) ⟨m,p,x⟩ =
      ⟨memWrite (memWrite m p p) 0 0,f 0,0⟩ := by
  simp [stepDual,evalTok,h]

theorem selfReply (m : Nat → Nat) (p x : Nat) (f : Nat → Nat) (h : m p=p) :
    stepDual .alssPX .p .c 0 (fun _ y => f y) ⟨m,p,x⟩ =
      ⟨memWrite m p 0,f p,p⟩ := by
  have collapse : memWrite (memWrite m p p) p 0 = memWrite m p 0 := by
    funext a
    by_cases h : a=p <;> simp [memWrite,h]
  simp [stepDual,evalTok,h,collapse]

def models (addr : Nat → Nat) (bound : Nat) (s : Cut) (ram : DualState) :=
  ram.p = addr s.i ∧ ∀ j, j < bound → ram.M (addr j) = (if s.tape j then addr j else 0)

theorem turnModels (addr : Nat → Nat) (bound : Nat) (f : Nat → Nat)
    (reset : f 0 = addr 0) (next : ∀ i, i < bound → f (addr i) = addr (i+1))
    (nonzero : ∀ i, i < bound → addr i ≠ 0)
    (inj : ∀ i j, i < bound → j < bound → addr i = addr j → i = j)
    (s : Cut) (r : DualState) (inside : s.i < bound)
    (before : models addr bound s r) :
    models addr bound (tick s) (stepDual .alssPX .p .c 0 (fun _ x => f x) r) := by
  obtain ⟨i,bits⟩ := s
  obtain ⟨m,p,x⟩ := r
  change p = addr i ∧ _ at before
  obtain ⟨hp,hm⟩ := before
  subst p
  have hi : i < bound := inside
  cases h : bits i with
  | false =>
    have hr : m (addr i) = 0 := by simpa [h] using hm i hi
    rw [zeroReply m (addr i) x f hr]
    refine ⟨by simp [tick,h,reset],fun j hj => ?_⟩
    by_cases he : j=i
    · subst j; simp [tick,h,setBit,memWrite,nonzero i hi]
    · have hd : addr j ≠ addr i := fun same => he (inj j i hj hi same)
      simpa [tick,h,setBit,he,memWrite,hd,nonzero j hj] using hm j hj
  | true =>
    have hr : m (addr i) = addr i := by simpa [h] using hm i hi
    rw [selfReply m (addr i) x f hr]
    refine ⟨by simp [tick,h,next i hi],fun j hj => ?_⟩
    by_cases he : j=i
    · subst j; simp [tick,h,setBit,memWrite]
    · have hd : addr j ≠ addr i := fun same => he (inj j i hj hi same)
      simpa [tick,h,setBit,he,memWrite,hd] using hm j hj

theorem noOutsideLoad (addr : Nat → Nat) (bound : Nat) (f : Nat → Nat)
    (reset : f 0 = addr 0) (next : ∀ i, i < bound → f (addr i) = addr (i+1))
    (nonzero : ∀ i, i < bound → addr i ≠ 0)
    (inj : ∀ i j, i < bound → j < bound → addr i = addr j → i = j)
    {n : Nat} {s t : Cut} (path : Path bound n s t)
    (r : DualState) (before : models addr bound s r) :
    models addr bound t (runDual .alssPX .p .c 0 (fun _ x => f x) n r) ∧
    ∀ j, j < n →
      ∃ i, i < bound ∧ (runDual .alssPX .p .c 0 (fun _ x => f x) j r).p = addr i := by
  induction path generalizing r with
  | stop => exact ⟨before,fun j h => False.elim (Nat.not_lt_zero j h)⟩
  | @next n s t inside path ih =>
    have h := ih (stepDual .alssPX .p .c 0 (fun _ x => f x) r)
      (turnModels addr bound f reset next nonzero inj s r inside before)
    refine ⟨h.1,fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨s.i,inside,before.1⟩
    | succ j => exact h.2 j (by omega)

theorem initializeExterior (addr : Nat → Nat) (bound H a : Nat)
    (f : Nat → Nat) (m : Nat → Nat)
    (header : m 0 = H) (toExterior : f H = a) (atExterior : m a = 0)
    (distinct : a ≠ H ∧ a ≠ 0) (reset : f 0 = addr 0)
    (high : ∀ i, i<bound → H < addr i ∧ a < addr i)
    (empty : ∀ i, i<bound → m (addr i) = 0) :
    models addr bound ⟨0,fun _ => false⟩
      (runDual .alssPX .p .c 0 (fun _ x => f x) 2 ⟨m,0,0⟩) := by
  constructor
  · simp [runDual,stepDual,evalTok,header,toExterior,memWrite,distinct.1,distinct.2,atExterior,reset]
  · intro i hi
    obtain ⟨hH, ha⟩ := high i hi
    have nz : addr i ≠ 0 := by omega
    simp [runDual,stepDual,evalTok,header,toExterior,memWrite,distinct.1,distinct.2,
      atExterior,nz,Nat.ne_of_gt hH,Nat.ne_of_gt ha,empty i hi]

theorem exteriorHorizon (addr : Nat → Nat) (bound : Nat) (f : Nat → Nat)
    (reset : f 0 = addr 0) (next : ∀ i, i < bound → f (addr i) = addr (i+1))
    (nonzero : ∀ i, i < bound → addr i ≠ 0)
    (inj : ∀ i j, i < bound → j < bound → addr i = addr j → i = j)
    (r : DualState) (before : models addr bound ⟨0,fun _ => false⟩ r) :
    (runDual .alssPX .p .c 0 (fun _ x => f x) (budget bound) r).p = addr bound ∧
    ∀ j, j < budget bound →
      ∃ i, i < bound ∧ (runDual .alssPX .p .c 0 (fun _ x => f x) j r).p = addr i := by
  have h := noOutsideLoad addr bound f reset next nonzero inj
    (overflow bound (fun _ => false) (fun _ _ => rfl)) r before
  exact ⟨h.1.1,h.2⟩

#print axioms initializeExterior
#print axioms exteriorHorizon
#print axioms noOutsideLoad
#print axioms overflow
#print axioms budgetExact
#print axioms zeroReply
#print axioms selfReply
end SixSlotZeroMarkerCarry
