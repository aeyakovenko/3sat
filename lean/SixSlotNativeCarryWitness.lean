import SixSlotNativeCarryBridge

namespace SixSlotNativeCarry
namespace PaddedWitness

def width (j : Nat) := 16*(j+16)
def bitLength (j : Nat) := 2^(width j-16)

theorem widthGe (j : Nat) : 256 ≤ width j := by unfold width; omega

theorem exactWidth (j : Nat) : nativeWidth (bitLength j) = width j := by
  have h := widthGe j
  have hp : 2^1 ≤ 2^(width j-16) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hm : 2^(width j-16)*2 ≤ 2^width j := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_of_le (by decide) (by omega)
  have hd : 16 ∣ width j := ⟨j+16,rfl⟩
  refine nativeWidthOfInterval (bitLength j) (width j) hd (by omega) ?_ ?_
  · change 2^(width j-16) < 2^(width j-16)+2
    omega
  · change 2^(width j-16)+2 ≤ 2^width j
    omega

def header := "p cnf 808 13 \n".toUTF8
def flipClause (peer : Bool) :=
  (if peer then " -8  -80 -88 0 \n" else "  8   80  88 0 \n").toUTF8
def forcingPrefix :=
  ("  8   800   808 0\n" ++ "  8   800  -808 0\n" ++
   "  8  -800   808 0\n" ++ "  8  -800  -808 0\n" ++
   "  80  800   808 0\n" ++ "  80  800  -808 0\n" ++
   "  80 -800   808 0\n" ++ "  80 -800  -808 0\n" ++
   "  88  800   808 0\n" ++ "  88  800  -808 0\n" ++ "  88 -800   808 0\n").toUTF8
def suffix := "  88 -800  -808 0\n".toUTF8

def rawByte (j : Nat) (peer : Bool) (i : Nat) : UInt8 :=
  let W := width j/8
  let stop := bitLength j/8-suffix.size
  if i < header.size then header.get! i
  else if i < W then 32
  else if i < W+(flipClause false).size then (flipClause peer).get! (i-W)
  else if i < W+(flipClause false).size+forcingPrefix.size then
    forcingPrefix.get! (i-W-(flipClause false).size)
  else if i < stop then 32
  else suffix.get! (i-stop)

def bytes (j : Nat) (peer : Bool) : Bytes (bitLength j) := fun i =>
  (rawByte j peer i.val).toFin

theorem packCongr {b c : Nat → Nat} (s n : Nat)
    (eq : ∀ i, s ≤ i → i < s+n → b i = c i) : packLE b s n = packLE c s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [packLE]
    rw [eq s (by omega) (by omega), ih (s+1) (fun i hi h => eq i (by omega) (by omega))]

theorem apart (j a : Nat) (ha : a ≠ 1) :
    nativeMemory (bytes j false) a = nativeMemory (bytes j true) a := by
  unfold nativeMemory
  rw [exactWidth]
  apply packCongr
  intro i hi htop
  by_cases hfile : i < bitLength j/8
  · simp only [readByte,hfile,dif_pos,bytes]
    have hw := widthGe j
    have hc : (flipClause false).size = 16 := by decide
    have notEdit : ¬ (width j/8 ≤ i ∧ i < width j/8+(flipClause false).size) := by
      by_cases hz : a=0
      · simp [hz] at htop
        omega
      · have hh := Nat.mul_le_mul_right (width j/8) (show 2 ≤ a by omega)
        omega
    dsimp only [rawByte]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i h1 h2 h3
          omega
        · rfl
  · simp [readByte,hfile]

theorem topByte (j : Nat) :
    readByte (bytes j false) (width j/8-1) = 32 := by
  have hw := widthGe j
  have hh : header.size = 14 := by decide
  have hn : width j ≤ bitLength j := by
    have h := succ_le_pow2 (width j-17)
    have he : 2^(width j-17) * 2 = bitLength j := by
      rw [← Nat.pow_succ]
      unfold bitLength
      congr 1
    omega
  have hin : width j/8-1 < bitLength j/8 := by omega
  have h0 : ¬ width j/8-1 < header.size := by omega
  have h1 : width j/8-1 < width j/8 := by omega
  simp [readByte,hin,bytes,rawByte,h0,h1]
  decide

theorem lastByteBounds (b : Nat → Nat) (s n : Nat) (value : Nat)
    (small : ∀ i, b i < 256) (last : b (s+n) = value) :
    value*256^n ≤ packLE b s (n+1) ∧ packLE b s (n+1) < (value+1)*256^n := by
  induction n generalizing s with
  | zero => simp [packLE,show b s=value by simpa using last]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (s+1) (by rw [show s+1+n=s+(n+1) by omega]; exact last)
    have h := small s
    simp only [packLE,Nat.pow_succ]
    change _ ≤ b s + 256*packLE b (s+1) (n+1) ∧
      b s + 256*packLE b (s+1) (n+1) < _
    have commute (v : Nat) : v*(256^n*256) = 256*(v*256^n) := by ac_rfl
    rw [commute value,commute (value+1)]
    omega

theorem bytePositive (j : Nat) : ∃ n, width j/8 = n+1 := by
  have := widthGe j
  exact ⟨width j/8-1,by omega⟩

theorem headerBounds (j : Nat) :
    wordRange (bitLength j)/8 ≤ nativeMemory (bytes j false) 0 ∧
    nativeMemory (bytes j false) 0 < wordRange (bitLength j)/4 := by
  obtain ⟨n,hn⟩ := bytePositive j
  have hlast : readByte (bytes j false) (0+n) = 32 := by
    simpa [hn] using topByte j
  have hsmall : ∀ i, readByte (bytes j false) i < 256 := by
    intro i
    unfold readByte
    split
    · exact ((bytes j false) _).isLt
    · decide
  obtain ⟨lo,hi⟩ := lastByteBounds (readByte (bytes j false)) 0 n 32 hsmall hlast
  unfold wordRange nativeMemory
  rw [exactWidth, Nat.zero_mul,hn]
  have hpow : 2^width j = 256^n*256 := by
    have hw : width j = 8*(n+1) := by unfold width at *; omega
    rw [hw,Nat.pow_mul,Nat.pow_succ]
  rw [hpow]
  omega

theorem aligned (j : Nat) : 8 ∣ bitLength j := by
  have hw := widthGe j
  have he : width j-16 = 3+(width j-19) := by omega
  unfold bitLength
  rw [he,Nat.pow_add]
  exact ⟨_,rfl⟩

def packed (j : Nat) : PackedPair (bitLength j) where
  satBytes := bytes j false
  unsatBytes := bytes j true
  byteAligned := aligned j
  wide := by rw [exactWidth]; have := widthGe j; omega
  agree := apart j
  headerLow := (headerBounds j).1
  headerHigh := (headerBounds j).2

theorem equalExplicitReplies (j k l : Nat) (hk : 0 < k)
    (small : 16*k+32 ≤ wordRange (bitLength j)) (hl : l ≤ loadBudget (bitLength j) k) :
    reads .alssPX 0 (negStep (wordRange (bitLength j)) k) l
      ⟨nativeMemory (bytes j false),0,0⟩ =
    reads .alssPX 0 (negStep (wordRange (bitLength j)) k) l
      ⟨nativeMemory (bytes j true),0,0⟩ :=
  equalNativeReplies (packed j) hk small hl

/-- The four proper clauses for one forced variable and the same two dummy variables. -/
def forcing (v a b : Bool) : Bool :=
  (v || a || b) && (v || a || !b) && (v || !a || b) && (v || !a || !b)

theorem forcingEq (v a b : Bool) : forcing v a b = v := by
  cases v <;> cases a <;> cases b <;> rfl

def core (peer v8 v80 v88 v800 v808 : Bool) : Bool :=
  forcing v8 v800 v808 && forcing v80 v800 v808 && forcing v88 v800 v808 &&
    (if peer then !v8 || !v80 || !v88 else v8 || v80 || v88)

def coreSatisfiable (peer : Bool) : Prop :=
  ∃ v8 v80 v88 v800 v808, core peer v8 v80 v88 v800 v808 = true

theorem positiveCore : coreSatisfiable false :=
  ⟨true,true,true,false,false,rfl⟩

theorem negativeCore : ¬ coreSatisfiable true := by
  rintro ⟨a,b,c,d,e,h⟩
  simp only [core,forcingEq] at h
  cases a <;> cases b <;> cases c <;> contradiction

/-- The textual semantics interface. It links the concrete padded byte
    strings to the proper DIMACS grammar and the thirteen-clause Boolean
    core. SAT and UNSAT of that core are proved above. -/
structure PaddedDIMACSSemantics (Valid Sat : (N : Nat) → Bytes N → Prop) : Prop where
  valid : ∀ j peer, Valid (bitLength j) (bytes j peer)
  meaning : ∀ j peer, Sat (bitLength j) (bytes j peer) ↔ coreSatisfiable peer

theorem unbounded {Valid Sat : (N : Nat) → Bytes N → Prop}
    (cert : PaddedDIMACSSemantics Valid Sat) : WitnessesUnbounded Valid Sat := by
  intro threshold
  have hg : threshold ≤ width threshold-16 := by unfold width; omega
  have hN := Nat.le_trans (show threshold ≤ threshold+1 by omega)
      (Nat.le_trans (succ_le_pow2 threshold) (Nat.pow_le_pow_of_le (by decide) hg))
  exact ⟨bitLength threshold,hN,⟨⟨packed threshold,cert.valid threshold false,
      cert.valid threshold true,(cert.meaning threshold false).mpr positiveCore,
      fun sat => negativeCore ((cert.meaning threshold true).mp sat)⟩⟩⟩

theorem noPolynomialDIMACS {Valid Sat : (N : Nat) → Bytes N → Prop}
    (cert : PaddedDIMACSSemantics Valid Sat) {k : Nat} (hk : 0 < k)
    (controller : Controller) (C degree threshold : Nat) :
    ¬ PolynomialCorrect Valid Sat k controller C degree threshold :=
  noPolynomialController (unbounded cert) hk controller C degree threshold

#print axioms exactWidth
#print axioms packed
#print axioms equalExplicitReplies
#print axioms positiveCore
#print axioms negativeCore
#print axioms unbounded
#print axioms noPolynomialDIMACS
end PaddedWitness
end SixSlotNativeCarry
