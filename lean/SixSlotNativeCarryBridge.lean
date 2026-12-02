import SixSlotZeroMarkerCarry
import NativeBandWidthSimulation

namespace SixSlotNativeCarry
open LangtonsAntArithRefinement SixSlotZeroMarkerCarry

def agrees (a : Nat) (m n : Nat → Nat) := ∀ i, i ≠ a → m i = n i

theorem rawLastEqual (m : Nat → Nat) (p x c : Nat) (f : Nat → Nat) :
    stepDual .alssPX .p .c c (fun _ y => f y) ⟨m,p,x⟩ =
    stepDual .aslsLSAS .p .c c (fun _ y => f y) ⟨m,p,x⟩ := by rfl

def reads (order : DualOrder) (c : Nat) (f : Nat → Nat) :
    Nat → DualState → List (Nat × Nat)
  | 0, _ => []
  | n+1, s => (s.p,s.M s.p) :: reads order c f n (stepDual order .p .c c (fun _ x => f x) s)

/-- Standard D=1 six-slot width. N counts encoded bits including whitespace. -/
def nativeWidth (N : Nat) : Nat :=
  16 * ((NativeBandWidthSimulation.ceilLog2 (N+2) + 15) / 16)

def wordRange (N : Nat) : Nat := 2 ^ nativeWidth N

def carryBits (N k : Nat) : Nat := wordRange N / (2*k)

def loadBudget (N k : Nat) : Nat := 2 ^ (carryBits N k + 1)

theorem nativeFits (N : Nat) : N+2 ≤ wordRange N := by
  have h := NativeBandWidthSimulation.le_pow_ceilLog2 (N+2) (by omega)
  exact Nat.le_trans h (Nat.pow_le_pow_of_le (by decide) (by
    unfold nativeWidth
    omega))

theorem linearCarryBits (N k : Nat) : N / (2*k) ≤ carryBits N k := by
  by_cases hk : 0 < 2*k
  · apply (Nat.le_div_iff_mul_le hk).mpr
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_trans (by omega) (nativeFits N))
  · have : k = 0 := by omega
    simp [carryBits,this]

theorem exponentialInBits (N k : Nat) :
    2^(N/(2*k)+1) ≤ loadBudget N k :=
  Nat.pow_le_pow_of_le (by decide) (Nat.succ_le_succ (linearCarryBits N k))

theorem nativeWidthOfInterval (N w : Nat)
    (aligned : 16 ∣ w) (positive : 16 ≤ w)
    (lower : 2^(w-16) < N+2) (upper : N+2 ≤ 2^w) :
    nativeWidth N = w := by
  let l := NativeBandWidthSimulation.ceilLog2 (N+2)
  have hi : l ≤ w := NativeBandWidthSimulation.ceilLog2_le_of_le_pow _ _ upper
  have lo : w-16 < l := by
    by_cases h : l ≤ w-16
    · have h1 : N+2 ≤ 2^l := NativeBandWidthSimulation.le_pow_ceilLog2 (N+2) (by omega)
      have h2 : 2^l ≤ 2^(w-16) := Nat.pow_le_pow_of_le (by decide) h
      omega
    · omega
  unfold nativeWidth
  change 16*((l+15)/16)=w
  obtain ⟨j,hj⟩ := aligned
  omega

def negStep (Q k x : Nat) : Nat := subMod Q x k

def exteriorAddr (Q k i : Nat) : Nat := Q - (i+1)*k

/-- Unbounded byte strings represented by finite indexing, including all padding. -/
abbrev Bytes (N : Nat) := Fin (N/8) → Fin 256

def readByte {N : Nat} (bytes : Bytes N) (i : Nat) : Nat :=
  if h : i < N/8 then (bytes ⟨i,h⟩).val else 0

def packLE (byte : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => byte start + 256 * packLE byte (start+1) n

def nativeMemory {N : Nat} (bytes : Bytes N) (a : Nat) : Nat :=
  packLE (readByte bytes) (a*(nativeWidth N/8)) (nativeWidth N/8)

theorem packLE_zero (byte : Nat → Nat) (start n : Nat)
    (hz : ∀ i, start ≤ i → byte i = 0) : packLE byte start n = 0 := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [packLE, hz start (by omega), ih (start+1) (fun i hi => hz i (by omega))]

theorem nativeMemory_zero {N : Nat} (bytes : Bytes N) (a : Nat)
    (hw : 32 ≤ nativeWidth N) (ha : wordRange N / 16 ≤ a) :
    nativeMemory bytes a = 0 := by
  apply packLE_zero
  intro i hi
  have hfit := nativeFits N
  have hwidth : 4 ≤ nativeWidth N / 8 := by omega
  have hmul := Nat.mul_le_mul (show wordRange N / 16 ≤ a from ha) hwidth
  have hQ : 32 ≤ wordRange N := by
    exact Nat.le_trans (show 32 ≤ 2^5 by decide)
      (Nat.pow_le_pow_of_le (by decide) (by omega))
  have hn : N / 8 ≤ i := by omega
  simp [readByte,show ¬ i < N/8 by omega]

/-- Requirements on the packed pair. Parser validity and opposite SAT labels
    are isolated in `DIMACSWitness` rather than inferred from memory shape. -/
structure PackedPair (N : Nat) where
  satBytes : Bytes N
  unsatBytes : Bytes N
  byteAligned : 8 ∣ N
  wide : 32 ≤ nativeWidth N
  agree : ∀ a, a ≠ 1 → nativeMemory satBytes a = nativeMemory unsatBytes a
  headerLow : wordRange N / 8 ≤ nativeMemory satBytes 0
  headerHigh : nativeMemory satBytes 0 < wordRange N / 4

structure DIMACSWitness (Valid Sat : (N : Nat) → Bytes N → Prop) (N : Nat)
    extends PackedPair N where
  validSat : Valid N satBytes
  validUnsat : Valid N unsatBytes
  yes : Sat N satBytes
  no : ¬ Sat N unsatBytes

def WitnessesUnbounded (Valid Sat : (N : Nat) → Bytes N → Prop) : Prop :=
  ∀ threshold, ∃ N, threshold ≤ N ∧ Nonempty (DIMACSWitness Valid Sat N)

theorem negStep_zero {Q k : Nat} (hk : 0 < k) (h : k < Q) :
    negStep Q k 0 = exteriorAddr Q k 0 := by
  simp [negStep,subMod,exteriorAddr,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show Q-k<Q by omega)]

theorem negStep_nowrap {Q k x : Nat} (hkx : k ≤ x) (hx : x < Q) :
    negStep Q k x = x-k := by
  rw [negStep,subMod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (show k<Q by omega)]
  rw [show x+Q-k=x-k+Q by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (show x-k<Q by omega)]

theorem runAppend (f : Nat → Nat) (a b : Nat) (r : DualState) :
    runDual .alssPX .p .c 0 (fun _ x => f x) (a+b) r =
      runDual .alssPX .p .c 0 (fun _ x => f x) b
        (runDual .alssPX .p .c 0 (fun _ x => f x) a r) := by
  induction a generalizing r with
  | zero => simp [runDual]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    exact ih _

theorem loadAvoidsEdit {N k : Nat} (pair : PackedPair N)
    (hk : 0 < k) (hsmall : 16*k + 32 ≤ wordRange N) :
    ∀ j, j < loadBudget N k →
      (runDual .alssPX .p .c 0 (fun _ x => negStep (wordRange N) k x) j
        ⟨nativeMemory pair.satBytes,0,0⟩).p ≠ 1 := by
  let Q := wordRange N
  let m := nativeMemory pair.satBytes
  let H := m 0
  let a := H-k
  let f := negStep Q k
  let n := carryBits N k
  let addr := exteriorAddr Q k
  have hH0 : Q / 8 ≤ H := pair.headerLow
  have hH1 : H < Q / 4 := pair.headerHigh
  have hka : k ≤ H := by omega
  have ha : Q / 16 ≤ a := by dsimp [a]; omega
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have haH : a < H := by dsimp [a]; omega
  have hstart : f H = a := negStep_nowrap hka (by omega)
  have hreset : f 0 = addr 0 := negStep_zero hk (by omega)
  have half : ∀ i, i < n → (i+1)*k ≤ Q/2 := by
    intro i hi
    have hh := Nat.mul_le_mul_right (2*k) (show i+1 ≤ n by omega)
    have hb : n * (2*k) ≤ Q := Nat.div_mul_le_self _ _
    have hprod := Nat.le_trans hh hb
    rw [Nat.mul_comm 2 k, ← Nat.mul_assoc] at hprod
    change (i+1)*k ≤ Q/2
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hprod
  have ge : ∀ i, i < n → Q/2 ≤ addr i := by
    intro i hi
    have := half i hi
    dsimp [addr,exteriorAddr]
    omega
  have ltQ : ∀ i, addr i < Q := by
    intro i
    have hpos : 0 < (i+1)*k := Nat.mul_pos (by omega) hk
    dsimp [addr,exteriorAddr]
    omega
  have two : ∀ i, i<n → f (addr i) = addr (i+1) := by
    intro i hi
    have h := ge i hi
    rw [show f = negStep Q k from rfl, negStep_nowrap (show k ≤ addr i by omega) (ltQ i)]
    simp [addr,exteriorAddr,Nat.succ_mul,Nat.sub_sub]
  have inj : ∀ i j, i<n → j<n → addr i = addr j → i=j := by
    intro i j hi hj eq
    have h1 := half i hi
    have h2 := half j hj
    change Q-(i+1)*k = Q-(j+1)*k at eq
    have he : (i+1)*k = (j+1)*k := by omega
    have := Nat.eq_of_mul_eq_mul_right hk he
    omega
  have start := initializeExterior addr n H a f m rfl hstart
    (nativeMemory_zero pair.satBytes a pair.wide ha) ⟨by omega,ha0⟩ hreset
    (fun i hi => by have := ge i hi; omega)
    (fun i hi => nativeMemory_zero pair.satBytes (addr i) pair.wide (by have := ge i hi; omega))
  have horizon := (exteriorHorizon addr n f hreset two
      (fun i hi => by have := ge i hi; omega) inj _ start).2
  intro j hj
  have exactBudget : loadBudget N k = budget n + 2 := (budgetExact n).symm
  cases j with
  | zero => change 0 ≠ 1; omega
  | succ j =>
    cases j with
    | zero =>
      change f H ≠ 1
      rw [hstart]
      exact ha1
    | succ j =>
      change (runDual .alssPX .p .c 0 (fun _ x => f x) (j+1+1) ⟨m,0,0⟩).p ≠ 1
      rw [show j+1+1=2+j by omega,runAppend]
      obtain ⟨i,hi,eq⟩ := horizon j (by omega)
      rw [eq]
      have := ge i hi
      omega

def agreeAtCut (s t : DualState) : Prop :=
  s.p = t.p ∧ s.x = t.x ∧ agrees 1 s.M t.M

theorem observeStep {f : Nat → Nat} {s t : DualState}
    (h : agreeAtCut s t) (safe : s.p ≠ 1) :
    (s.p,s.M s.p) = (t.p,t.M t.p) ∧
      agreeAtCut (stepDual .alssPX .p .c 0 (fun _ x => f x) s)
        (stepDual .alssPX .p .c 0 (fun _ x => f x) t) := by
  obtain ⟨hp,hx,hm⟩ := h
  have reply : s.M s.p = t.M t.p := by rw [← hp]; exact hm _ safe
  refine ⟨by rw [hp] at reply ⊢; exact congrArg (Prod.mk t.p) reply, ?_⟩
  refine ⟨by simp [stepDual,reply],by simp [stepDual,reply],?_⟩
  intro a ha
  have hr : s.M t.p = t.M t.p := by simpa only [hp] using reply
  simp only [stepDual,evalTok,memWrite,hp,hr]
  split
  · rfl
  · split
    · rfl
    · exact hm a ha

theorem readsFromSafeCuts (f : Nat → Nat) (l : Nat) (s t : DualState)
    (h : agreeAtCut s t)
    (safe : ∀ j, j < l → (runDual .alssPX .p .c 0 (fun _ x => f x) j s).p ≠ 1) :
    reads .alssPX 0 f l s =
      reads .alssPX 0 f l t := by
  induction l generalizing s t with
  | zero => rfl
  | succ l ih =>
    obtain ⟨head, after⟩ := observeStep h (safe 0 (by omega))
    simp only [reads]
    rw [head, ih _ _ after (fun j hj => safe (j+1) (by omega))]

/-- LOAD indices are one-based in the prose. The lists contain the first
    `loadBudget N k` addressed replies, including the shared header. -/
theorem equalNativeReplies {N k : Nat} (pair : PackedPair N)
    (hk : 0 < k) (hsmall : 16*k+32 ≤ wordRange N)
    {l : Nat} (hl : l ≤ loadBudget N k) :
    reads .alssPX 0 (negStep (wordRange N) k) l
      ⟨nativeMemory pair.satBytes,0,0⟩ =
    reads .alssPX 0 (negStep (wordRange N) k) l
      ⟨nativeMemory pair.unsatBytes,0,0⟩ :=
  readsFromSafeCuts _ _ _ _ ⟨rfl,rfl,pair.agree⟩
    (fun j hj => loadAvoidsEdit pair hk hsmall j (by omega))

theorem rawLastReads (f : Nat → Nat) (l : Nat) (s : DualState) :
    reads .alssPX 0 f l s =
      reads .aslsLSAS 0 f l s := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    obtain ⟨m,p,x⟩ := s
    simp only [reads]
    rw [← rawLastEqual m p x 0 f, ih]

theorem equalNativeRepliesASLS {N k : Nat} (pair : PackedPair N)
    (hk : 0 < k) (hsmall : 16*k+32 ≤ wordRange N)
    {l : Nat} (hl : l ≤ loadBudget N k) :
    reads .aslsLSAS 0 (negStep (wordRange N) k) l
      ⟨nativeMemory pair.satBytes,0,0⟩ =
    reads .aslsLSAS 0 (negStep (wordRange N) k) l
      ⟨nativeMemory pair.unsatBytes,0,0⟩ := by
  simp only [← rawLastReads]
  exact equalNativeReplies pair hk hsmall hl

theorem cursorLastKeepsSelf (m : Nat → Nat) (p x : Nat) (f : Nat → Nat)
    (h : m p = p) :
    (stepDual .alssXP .p .c 0 (fun _ x => f x) ⟨m,p,x⟩).M p = p := by
  simp [stepDual,evalTok,memWrite,h]

theorem succ_le_pow2 (t : Nat) : t+1 ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ]; omega

/-- An explicit threshold after which any natural polynomial clock is below
    the LOAD budget. C can absorb constants and an asymptotic threshold. -/
theorem polynomialBelowBudget (N k C d : Nat) (hk : 0 < k)
    (large : 2*k*(d+1)*(C*(2*k*(d+1))^d+1) ≤ N) :
    C*N^d < loadBudget N k := by
  let A := 2*k*(d+1)
  let u := N/A
  have hA : 0 < A := Nat.mul_pos (by omega) (by omega)
  have hu : C*A^d+1 ≤ u := (Nat.le_div_iff_mul_le hA).mpr (by
    rw [Nat.mul_comm]; exact large)
  have hN : N ≤ A*(u+1) := by
    have hrem := Nat.mod_lt N hA
    have heq := Nat.div_add_mod N A
    change A*u+N%A=N at heq
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hexp : (d+1)*u ≤ carryBits N k := by
    apply Nat.le_trans _ (linearCarryBits N k)
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have h := Nat.div_mul_le_self N A
    change u*A ≤ N at h
    simpa [A,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  calc
    C*N^d ≤ C*(A*(u+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN d)
    _ = (C*A^d)*(u+1)^d := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ < (u+1)^(d+1) := by
      rw [Nat.pow_succ, Nat.mul_comm ((u+1)^d)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ ≤ (2^u)^(d+1) := Nat.pow_le_pow_left (succ_le_pow2 u) (d+1)
    _ ≤ loadBudget N k := by
      rw [← Nat.pow_mul,Nat.mul_comm u]
      exact Nat.pow_le_pow_of_le (by decide) (by omega)

/-- A deterministic controller at LOAD boundaries. Its first nonempty
    response is the verdict. Public input length is available to it. -/
abbrev Controller := Nat → List (Nat × Nat) → Option Bool

def Finishes (controller : Controller) (N k : Nat) (memory : Nat → Nat)
    (loads : Nat) (answer : Bool) : Prop :=
  let obs := fun t => reads .alssPX 0 (negStep (wordRange N) k) t ⟨memory,0,0⟩
  controller N (obs loads) = some answer ∧ ∀ t, t < loads → controller N (obs t) = none

theorem noFastOppositeVerdicts {Valid Sat : (N : Nat) → Bytes N → Prop}
    {N k : Nat} (w : DIMACSWitness Valid Sat N)
    (hk : 0 < k) (hsmall : 16*k+32 ≤ wordRange N)
    (controller : Controller) {a b : Nat}
    (early : min a b ≤ loadBudget N k)
    (yes : Finishes controller N k (nativeMemory w.satBytes) a true)
    (no : Finishes controller N k (nativeMemory w.unsatBytes) b false) : False := by
  simp only [Finishes] at yes no
  by_cases hab : a < b
  · have ha : a ≤ loadBudget N k := by simpa [Nat.min_eq_left (Nat.le_of_lt hab)] using early
    have h := no.2 a hab
    rw [← equalNativeReplies w.toPackedPair hk hsmall ha, yes.1] at h
    contradiction
  · by_cases hba : b < a
    · have hb : b ≤ loadBudget N k := by simpa [Nat.min_eq_right (Nat.le_of_lt hba)] using early
      have h := yes.2 b hba
      rw [equalNativeReplies w.toPackedPair hk hsmall hb, no.1] at h
      contradiction
    · have eq : a=b := by omega
      subst b
      have ha : a ≤ loadBudget N k := by simpa using early
      have h := yes.1
      rw [equalNativeReplies w.toPackedPair hk hsmall ha, no.1] at h
      contradiction

def PolynomialCorrect (Valid Sat : (N : Nat) → Bytes N → Prop) (k : Nat)
    (controller : Controller) (C d threshold : Nat) : Prop :=
  ∀ N (bytes : Bytes N), threshold ≤ N → Valid N bytes →
    ∃ l, l ≤ C*N^d ∧
      (Finishes controller N k (nativeMemory bytes) l true ∧ Sat N bytes ∨
       Finishes controller N k (nativeMemory bytes) l false ∧ ¬ Sat N bytes)

/-- Every degree and coefficient are quantified, so this also covers
    the linear, quadratic and cubic clocks. -/
theorem noPolynomialController {Valid Sat : (N : Nat) → Bytes N → Prop}
    (family : WitnessesUnbounded Valid Sat) {k : Nat} (hk : 0 < k)
    (controller : Controller) (C d threshold : Nat) :
    ¬ PolynomialCorrect Valid Sat k controller C d threshold := by
  intro fast
  let T := 2*k*(d+1)*(C*(2*k*(d+1))^d+1)
  obtain ⟨N,hN,⟨w⟩⟩ := family (max threshold (max (16*k+32) T))
  have hs : 16*k+32 ≤ wordRange N := by have := nativeFits N; omega
  have htime := polynomialBelowBudget N k C d hk (show T ≤ N by omega)
  obtain ⟨a,ha,yes | wrong⟩ := fast N w.satBytes (by omega) w.validSat
  · obtain ⟨b,hb,wrong' | no⟩ := fast N w.unsatBytes (by omega) w.validUnsat
    · exact w.no wrong'.2
    · exact noFastOppositeVerdicts w hk hs controller
        (Nat.le_trans (Nat.min_le_left _ _) (by omega)) yes.1 no.1
  · exact wrong.2 w.yes

#print axioms nativeFits
#print axioms nativeWidthOfInterval
#print axioms exponentialInBits
#print axioms equalNativeRepliesASLS
#print axioms cursorLastKeepsSelf
#print axioms linearCarryBits
#print axioms equalNativeReplies
#print axioms polynomialBelowBudget
#print axioms noFastOppositeVerdicts
#print axioms noPolynomialController
end SixSlotNativeCarry
