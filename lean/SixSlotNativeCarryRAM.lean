import SixSlotNativeDIMACS

namespace SixSlotNativeCarry.NativeRAM
open LangtonsAntArithRefinement

inductive Schedule where
  | alssPX | aslsLSAS
  deriving DecidableEq

def Schedule.upstream : Schedule → DualOrder
  | .alssPX => .alssPX
  | .aslsLSAS => .aslsLSAS

structure Registers where
  p : Nat
  x : Nat

/-- A fixed branch on public information and the two word registers.
    The fall-through continues to the next vertex of the simple cycle. -/
structure Branch where
  test : Nat → Registers → Bool
  exitOn : Bool
  verdict : Bool

/-- Both branch sites are on the six-vertex cycle. Gap 0 starts just after
    the LOAD. There is no prologue or additional exit code. -/
structure Program where
  schedule : Schedule
  firstGap : Fin 4
  secondGap : Fin 4
  ordered : firstGap.val ≤ secondGap.val
  first : Branch
  second : Branch

inductive Instr where
  | stamp | clear | alu
  | branch (test : Branch)

inductive Event where
  | load (address value : Nat)
  | store (address value : Nat)
  | alu (cursor : Nat)
  | branch (taken : Bool) (exit : Option Bool)

def branches (g : Program) (gap : Nat) : List Instr :=
  (if g.firstGap.val = gap then [.branch g.first] else []) ++
  (if g.secondGap.val = gap then [.branch g.second] else [])

def Schedule.ops : Schedule → List Instr
  | .alssPX => [.stamp,.clear,.alu]
  | .aslsLSAS => [.stamp,.alu,.clear]

def tailCode (g : Program) : List Instr :=
  branches g 0 ++ [.stamp] ++ branches g 1 ++
  (match g.schedule with
  | .alssPX => [.clear] ++ branches g 2 ++ [.alu]
  | .aslsLSAS => [.alu] ++ branches g 2 ++ [.clear]) ++ branches g 3

private theorem oneGap (i : Fin 4) :
    (if i.val=0 then 1 else 0)+(if i.val=1 then 1 else 0)+
    (if i.val=2 then 1 else 0)+(if i.val=3 then 1 else 0)=1 := by
  have bounds := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases h with h|h|h|h <;> simp [h]

theorem sixSlots (g : Program) : (tailCode g).length+1=6 := by
  have a := oneGap g.firstGap
  have b := oneGap g.secondGap
  have size (j : Nat) :
      (branches g j).length =
        (if g.firstGap.val=j then 1 else 0)+(if g.secondGap.val=j then 1 else 0) := by
    unfold branches
    split <;> split <;> rfl
  cases h : g.schedule <;> simp only [tailCode,h,List.length_append,List.length_cons,
    List.length_nil,size] <;> omega

structure Visit where
  events : List Event
  answer : Option Bool
  regs : Registers

def timedTail (N k : Nat) : List Instr → Registers → Visit
  | [], r => ⟨[],none,r⟩
  | i::is, r =>
    let cons (e : Event) (v : Visit) := { v with events := e::v.events }
    match i with
    | .stamp => cons (.store r.p r.p) (timedTail N k is r)
    | .clear => cons (.store r.x 0) (timedTail N k is r)
    | .alu =>
      let p := negStep (wordRange N) k r.x
      cons (.alu p) (timedTail N k is ⟨p,r.x⟩)
    | .branch b =>
      let taken := b.test N r
      if taken = b.exitOn then ⟨[.branch taken (some b.verdict)],some b.verdict,r⟩
      else cons (.branch taken none) (timedTail N k is r)

def writeEvents : List Event → (Nat → Nat) → (Nat → Nat)
  | [], m => m
  | .store a v :: es, m => writeEvents es (memWrite m a v)
  | _ :: es, m => writeEvents es m

def unguard : List Instr → List Instr
  | [] => []
  | .branch _::is => unguard is
  | i::is => i::unguard is

theorem unguardAppend (a b : List Instr) : unguard (a++b) = unguard a++unguard b := by
  induction a with
  | nil => rfl
  | cons i is ih => cases i <;> simp [unguard,ih]

theorem unguardBranches (g : Program) (j : Nat) : unguard (branches g j) = [] := by
  by_cases h1 : g.firstGap.val = j <;> by_cases h2 : g.secondGap.val = j <;>
    simp [branches,unguard,h1,h2]

theorem unguardTail (g : Program) : unguard (tailCode g) = g.schedule.ops := by
  cases h : g.schedule <;> simp [tailCode,h,unguardAppend,unguardBranches,unguard,Schedule.ops]

theorem continuingTail (N k : Nat) (is : List Instr) (r : Registers) (m : Nat → Nat)
    (cont : (timedTail N k is r).answer = none) :
    let before := timedTail N k is r
    let after := timedTail N k (unguard is) r
    before.regs = after.regs ∧ writeEvents before.events m = writeEvents after.events m := by
  induction is generalizing r m with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    cases i with
    | stamp => exact ih r (memWrite m r.p r.p) cont
    | clear => exact ih r (memWrite m r.x 0) cont
    | alu => exact ih ⟨negStep (wordRange N) k r.x,r.x⟩ m cont
    | branch b =>
      by_cases exit : b.test N r = b.exitOn
      · simp [timedTail,exit] at cont
      · simpa [timedTail,unguard,exit,writeEvents] using
          ih r m (by simpa [timedTail,exit] using cont)

def tailAt (g : Program) (N k : Nat) (r : DualState) : Visit :=
  timedTail N k (tailCode g) ⟨r.p,r.M r.p⟩

def afterTail (m : Nat → Nat) (v : Visit) : DualState :=
  ⟨writeEvents v.events m,v.regs.p,v.regs.x⟩

theorem continuingRefines (g : Program) (N k : Nat) (r : DualState)
    (cont : (tailAt g N k r).answer = none) :
    afterTail r.M (tailAt g N k r) =
      stepDual g.schedule.upstream .p .c 0 (fun _ x => negStep (wordRange N) k x) r := by
  obtain ⟨regs,mem⟩ := continuingTail N k (tailCode g) ⟨r.p,r.M r.p⟩ r.M cont
  unfold tailAt afterTail
  rw [regs,mem,unguardTail]
  cases h : g.schedule <;> rfl

/-- Exact stopping executions from a LOAD cut. LOAD costs one unit.
    Each executed branch, ALU and STORE contributes its event at unit cost.
    Reaching the terminal label itself costs zero. -/
inductive Executes (g : Program) (N k : Nat) : DualState → Bool → Nat → List Event → Prop
  | exit {r answer} (h : (tailAt g N k r).answer = some answer) :
      Executes g N k r answer ((tailAt g N k r).events.length+1)
        (.load r.p (r.M r.p) :: (tailAt g N k r).events)
  | next {r answer ticks trace} (h : (tailAt g N k r).answer = none)
      (later : Executes g N k (afterTail r.M (tailAt g N k r)) answer ticks trace) :
      Executes g N k r answer ((tailAt g N k r).events.length+1+ticks)
        (.load r.p (r.M r.p) :: (tailAt g N k r).events ++ trace)

def replyVerdict (g : Program) (N k : Nat) : List (Nat × Nat) → Option Bool
  | [] => none
  | (address,reply)::rest =>
    match (timedTail N k (tailCode g) ⟨address,reply⟩).answer with
    | some verdict => some verdict
    | none => replyVerdict g N k rest

def replies (g : Program) (N k l : Nat) (r : DualState) :=
  reads g.schedule.upstream 0 (negStep (wordRange N) k) l r

theorem replyControllerFromRun {g N k r verdict ticks trace}
    (run : Executes g N k r verdict ticks trace) :
    ∃ l, l ≤ ticks ∧ replyVerdict g N k (replies g N k l r) = some verdict ∧
      ∀ t, t<l → replyVerdict g N k (replies g N k t r) = none := by
  induction run with
  | @exit r verdict h =>
    refine ⟨1,by omega,?_,?_⟩
    · simp only [replies,reads,replyVerdict]
      change (match (tailAt g N k r).answer with
        | some b => some b
        | none => none) = some verdict
      rw [h]
    · intro t ht
      have : t=0 := by omega
      subst t
      rfl
  | @next r verdict ticks trace cont later ih =>
    obtain ⟨l,cost,answer,first⟩ := ih
    have unfoldReply (t : Nat) :
        replyVerdict g N k (replies g N k (t+1) r) =
          replyVerdict g N k (replies g N k t (afterTail r.M (tailAt g N k r))) := by
      simp only [replies,reads,replyVerdict,
        ← continuingRefines g N k r cont]
      change (match (tailAt g N k r).answer with
        | some verdict => some verdict
        | none => _) = _
      simp [cont]
    refine ⟨l+1,by omega,by rw [unfoldReply]; exact answer,?_⟩
    intro t ht
    cases t with
    | zero => rfl
    | succ t => rw [unfoldReply]; exact first t (by omega)

def replyEvents (g : Program) (N k : Nat) : List (Nat × Nat) → List Event
  | [] => []
  | (address,reply)::rest =>
    let visit := timedTail N k (tailCode g) ⟨address,reply⟩
    .load address reply :: visit.events ++
      (if visit.answer.isSome then [] else replyEvents g N k rest)

/-- Observe at most l LOAD turns, stopping immediately at a branch exit. -/
def observeTurns (g : Program) (N k : Nat) : Nat → DualState → List Event
  | 0, _ => []
  | l+1, r =>
    let visit := tailAt g N k r
    .load r.p (r.M r.p) :: visit.events ++
      (if visit.answer.isSome then [] else
        observeTurns g N k l (afterTail r.M visit))

theorem prefixReplay (g : Program) (N k l : Nat) (r : DualState) :
    observeTurns g N k l r = replyEvents g N k (replies g N k l r) := by
  induction l generalizing r with
  | zero => rfl
  | succ l ih =>
    cases h : (tailAt g N k r).answer with
    | some verdict =>
      simp only [observeTurns,replies,reads,replyEvents]
      change _ ++ (if (tailAt g N k r).answer.isSome then [] else _) =
             _ ++ (if (tailAt g N k r).answer.isSome then [] else _)
      simp [h]
      rfl
    | none =>
      simp only [observeTurns,replies,reads,replyEvents]
      change _ ++ (if (tailAt g N k r).answer.isSome then [] else _) =
             _ ++ (if (tailAt g N k r).answer.isSome then [] else _)
      simp only [h,Option.isSome_none,if_false,← continuingRefines g N k r h]
      exact congrArg _ (ih (afterTail r.M (tailAt g N k r)))

theorem executionReplay {g N k r verdict ticks trace}
    (run : Executes g N k r verdict ticks trace) :
    ∃ l, replyEvents g N k (replies g N k l r) = trace := by
  induction run with
  | @exit r verdict h =>
    refine ⟨1,?_⟩
    simp only [replies,reads,replyEvents]
    change .load r.p (r.M r.p) :: (tailAt g N k r).events ++
      (if (tailAt g N k r).answer.isSome then [] else []) = _
    simp [h]
  | @next r verdict ticks trace cont later ih =>
    obtain ⟨l,ih⟩ := ih
    refine ⟨l+1,?_⟩
    simp only [replies,reads,replyEvents,← continuingRefines g N k r cont]
    change .load r.p (r.M r.p) :: (tailAt g N k r).events ++
      (if (tailAt g N k r).answer.isSome then [] else
        replyEvents g N k (replies g N k l (afterTail r.M (tailAt g N k r)))) = _
    simp [cont,ih]

theorem traceCost {g N k r verdict ticks trace}
    (run : Executes g N k r verdict ticks trace) : trace.length=ticks := by
  induction run with
  | exit => simp
  | next _ _ ih => simp [ih]; omega

def controller (g : Program) (k : Nat) : Controller :=
  fun N history => replyVerdict g N k history

theorem normalizeReplies (g : Program) (N k l : Nat) (r : DualState) :
    replies g N k l r =
      reads .alssPX 0 (negStep (wordRange N) k) l r := by
  cases h : g.schedule
  · simp [replies,h,Schedule.upstream]
  · simp only [replies,h,Schedule.upstream,← rawLastReads]

theorem extractController {g N k memory verdict ticks trace}
    (run : Executes g N k ⟨memory,0,0⟩ verdict ticks trace) :
    ∃ loads, loads ≤ ticks ∧ Finishes (controller g k) N k memory loads verdict := by
  obtain ⟨l,le,answer,first⟩ := replyControllerFromRun run
  refine ⟨l,le,?_,?_⟩
  · simpa [controller,← normalizeReplies g N k l] using answer
  · intro t ht
    simpa [controller,← normalizeReplies g N k t] using first t ht

def initial {N : Nat} (file : Bytes N) : DualState :=
  ⟨nativeMemory file,0,0⟩

theorem nativePairObservations (g : Program) (j k l : Nat) (hk : 0 < k)
    (small : 16*k+32 ≤ wordRange (PaddedWitness.bitLength j))
    (within : l ≤ loadBudget (PaddedWitness.bitLength j) k) :
    observeTurns g (PaddedWitness.bitLength j) k l (initial (PaddedWitness.bytes j false)) =
    observeTurns g (PaddedWitness.bitLength j) k l (initial (PaddedWitness.bytes j true)) := by
  rw [prefixReplay,prefixReplay,normalizeReplies,normalizeReplies]
  unfold initial
  rw [PaddedWitness.equalExplicitReplies j k l hk small within]

/-- The native step clock requires a correct verdict on each valid input
    of at least the stated threshold length. -/
def PolynomialRAMCorrect (g : Program) (k C degree threshold : Nat) : Prop :=
  ∀ N (file : Bytes N), threshold ≤ N → NativeDIMACS.valid N file →
    ∃ verdict steps trace,
      Executes g N k (initial file) verdict steps trace ∧
      steps ≤ C*N^degree ∧
      (verdict=true ↔ NativeDIMACS.satisfiable N file)

theorem correctToController {g k C degree threshold}
    (h : PolynomialRAMCorrect g k C degree threshold) :
    PolynomialCorrect NativeDIMACS.valid NativeDIMACS.satisfiable k
      (controller g k) C degree threshold := by
  intro N file size valid
  obtain ⟨verdict,steps,trace,run,cost,correct⟩ := h N file size valid
  obtain ⟨loads,le,finishes⟩ := extractController run
  refine ⟨loads,Nat.le_trans le cost,?_⟩
  cases verdict
  · exact Or.inr ⟨finishes,fun sat => Bool.false_ne_true (correct.mpr sat)⟩
  · exact Or.inl ⟨finishes,correct.mp rfl⟩

def parsedWitness (j : Nat) :
    DIMACSWitness NativeDIMACS.valid NativeDIMACS.satisfiable (PaddedWitness.bitLength j) :=
  ⟨PaddedWitness.packed j,NativeDIMACS.paddedSemantics.valid j false,
    NativeDIMACS.paddedSemantics.valid j true,(NativeDIMACS.oppositePadded j).1,
    (NativeDIMACS.oppositePadded j).2⟩

/-- Both correctly terminating runs of the concrete opposite-verdict pair
    take more than the certified LOAD horizon in native instructions. -/
theorem nativePairStepBound (g : Program) (k j : Nat) (hk : 0 < k)
    (small : 16*k+32 ≤ wordRange (PaddedWitness.bitLength j))
    {yesSteps noSteps : Nat} {yesTrace noTrace : List Event}
    (yes : Executes g (PaddedWitness.bitLength j) k
      (initial (PaddedWitness.bytes j false)) true yesSteps yesTrace)
    (no : Executes g (PaddedWitness.bitLength j) k
      (initial (PaddedWitness.bytes j true)) false noSteps noTrace) :
    loadBudget (PaddedWitness.bitLength j) k < min yesSteps noSteps := by
  obtain ⟨a,ha,fa⟩ := extractController yes
  obtain ⟨b,hb,fb⟩ := extractController no
  by_cases early : min yesSteps noSteps ≤ loadBudget (PaddedWitness.bitLength j) k
  · have le : min a b ≤ min yesSteps noSteps := by
      apply Nat.le_min_of_le_of_le
      · exact Nat.le_trans (Nat.min_le_left a b) ha
      · exact Nat.le_trans (Nat.min_le_right a b) hb
    exact False.elim (noFastOppositeVerdicts (parsedWitness j) hk small (controller g k)
      (Nat.le_trans le early) fa fb)
  · omega

/-- No polynomial native-instruction clock decides proper DIMACS
    in the covered LOAD-entry zero-marker six-slot subfamily. -/
theorem noPolynomialNativeDIMACS (g : Program) (k C degree threshold : Nat) (hk : 0 < k) :
    ¬ PolynomialRAMCorrect g k C degree threshold := by
  intro correct
  exact PaddedWitness.noPolynomialDIMACS NativeDIMACS.paddedSemantics hk
    (controller g k) C degree threshold (correctToController correct)

#print axioms sixSlots
#print axioms continuingRefines
#print axioms prefixReplay
#print axioms nativePairObservations
#print axioms executionReplay
#print axioms traceCost
#print axioms extractController
#print axioms nativePairStepBound
#print axioms noPolynomialNativeDIMACS
end SixSlotNativeCarry.NativeRAM
