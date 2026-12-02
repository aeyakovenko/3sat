import SixSlotNativeCarryWitness

namespace SixSlotNativeCarry.NativeDIMACS
open PaddedWitness

set_option maxRecDepth 4096

abbrev Token := List Nat
abbrev Lexer := Token × List Token

def white (b : Nat) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

def flush : Lexer → Lexer
  | ([], rest) => ([], rest)
  | (c::cs, rest) => ([], (c::cs)::rest)

def lexByte (b : Nat) (s : Lexer) : Lexer :=
  if white b then flush s else (b :: s.1, s.2)

def scan (b : Nat → Nat) (i : Nat) : Nat → Lexer → Lexer
  | 0, s => s
  | n+1, s => lexByte (b i) (scan b (i+1) n s)

theorem scanAppend (b : Nat → Nat) (i a c : Nat) (s : Lexer) :
    scan b i (a+c) s = scan b i a (scan b (i+a) c s) := by
  induction a generalizing i with
  | zero => simp [scan]
  | succ a ih => rw [show a+1+c=(a+c)+1 by omega]; simp only [scan,ih]
                 rw [show i+1+a=i+(a+1) by omega]

theorem scanSlice (f b : Nat → Nat) (n i : Nat) (s : Lexer)
    (h : ∀ t, t<n → f (i+t) = b t) : scan f i n s = scan b 0 n s := by
  suffices all : ∀ n i o s, (∀ t, t<n → f (i+t) = b (o+t)) →
      scan f i n s = scan b o n s by
    exact all n i 0 s (by simpa using h)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i o s h
    have first := h 0 (by omega)
    simp only [Nat.add_zero] at first
    simp only [scan,first]
    rw [ih (i+1) (o+1) s]
    intro t ht
    simpa [Nat.add_assoc] using h (1+t) (by omega)

theorem flushTwice (s : Lexer) : flush (flush s) = flush s := by
  obtain ⟨word,rest⟩ := s
  cases word <;> rfl

/-- Whitespace may be consumed in bulk without expanding the padded file. -/
theorem scanWhitespace (f : Nat → Nat) (i n : Nat) (s : Lexer)
    (h : ∀ t, t<n → white (f (i+t)) = true) :
    scan f i n s = if n=0 then s else flush s := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have first : white (f i) = true := by simpa using h 0 (by omega)
    simp only [scan,lexByte,first,if_true,Nat.succ_ne_zero,if_false]
    rw [ih (i+1) (fun t ht => by simpa [Nat.add_assoc] using h (1+t) (by omega))]
    split
    · rfl
    · exact flushTwice s

/-- A gap following an existing separator may contain any number of
    whitespace bytes, including zero, without changing the token stream. -/
theorem scanExtraWhitespace (f : Nat → Nat) (i n : Nat) (s : Lexer)
    (separator : white (f i) = true)
    (padding : ∀ t, t<n → white (f (i+1+t)) = true) :
    scan f i (n+1) s = flush s := by
  simp only [scan,lexByte,separator,if_true,scanWhitespace f (i+1) n s padding]
  split
  · rfl
  · exact flushTwice s

def tokenize {N : Nat} (b : Bytes N) : List Token :=
  (flush (scan (readByte b) 0 (N/8) ([],[]))).2

def number (t : Token) : Option Nat :=
  if t.isEmpty || !(t.all fun d => 48 ≤ d && d ≤ 57) then none
  else some (t.foldl (fun n d => 10*n+(d-48)) 0)

structure Literal where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr

def literal (limit : Nat) (t : Token) : Option Literal := do
  let (positive,digits) := match t with
    | 45 :: digits => (false,digits)
    | _ => (true,t)
  let v ← number digits
  if 0<v && v≤limit then some ⟨v,positive⟩ else none

structure Clause where
  a : Literal
  b : Literal
  c : Literal
  deriving DecidableEq, Repr

def parseClauses (limit : Nat) : List Token → Option (List Clause)
  | [] => some []
  | a::b::c::[48]::rest => do
    let a ← literal limit a
    let b ← literal limit b
    let c ← literal limit c
    if a.var != b.var && a.var != c.var && b.var != c.var then
      return ⟨a,b,c⟩ :: (← parseClauses limit rest)
    else none
  | _ => none

structure Formula where
  variables : Nat
  clauses : List Clause
  deriving DecidableEq, Repr

def parseTokens : List Token → Option Formula
  | [112]::[99,110,102]::v::n::rest => do
    let v ← number v
    let n ← number n
    let clauses ← parseClauses v rest
    if clauses.length = n then some ⟨v,clauses⟩ else none
  | _ => none

def parse {N : Nat} (b : Bytes N) : Option Formula := parseTokens (tokenize b)

def valid (N : Nat) (b : Bytes N) : Prop :=
  8 ∣ N ∧ ∃ f, parse b = some f

def litValue (a : Nat → Bool) (l : Literal) : Bool :=
  if l.positive then a l.var else !(a l.var)

def clauseValue (a : Nat → Bool) (c : Clause) : Bool :=
  litValue a c.a || litValue a c.b || litValue a c.c

def satisfiable (N : Nat) (b : Bytes N) : Prop :=
  ∃ f, parse b = some f ∧ ∃ a, f.clauses.all (clauseValue a) = true

def byteOf (t : ByteArray) (i : Nat) := (t.get! i).toNat

def blocks (peer : Bool) :=
  scan (byteOf header) 0 header.size
    (flush (scan (byteOf (flipClause peer)) 0 (flipClause peer).size
      (scan (byteOf forcingPrefix) 0 forcingPrefix.size
        (flush (scan (byteOf suffix) 0 suffix.size ([],[]))))))

theorem fileLarge (j : Nat) : width j/8+256 < bitLength j/8 := by
  have hw := widthGe j
  have h1 := succ_le_pow2 (width j-21)
  have h2 : bitLength j = 2^(width j-21)*32 := by
    unfold bitLength
    rw [show 32=2^5 by decide,← Nat.pow_add]
    congr 1
  omega

private theorem blockSizes (peer : Bool) :
    header.size = 14 ∧ (flipClause peer).size = 16 ∧
    forcingPrefix.size = 198 ∧ suffix.size = 18 := by
  cases peer <;> decide

theorem tokenizePadded (j : Nat) (peer : Bool) :
    tokenize (bytes j peer) = (flush (blocks peer)).2 := by
  let W := width j/8
  let T := bitLength j/8
  let f := readByte (bytes j peer)
  obtain ⟨hh,hc,hp,hs⟩ := blockSizes peer
  have hc0 := (blockSizes false).2.1
  have w : 32 ≤ W := by have := widthGe j; omega
  have big : W+256<T := fileLarge j
  have bytesAt (i : Nat) (hi : i<T) : f i = (rawByte j peer i).toNat := by
    simp [f,readByte,show i<bitLength j/8 from hi,bytes]
  have headerRead : ∀ t, t<14 → f (0+t) = byteOf header t := by
    intro t ht
    rw [bytesAt _ (by omega)]
    simp [byteOf,rawByte,hh,ht]
  have headGap : ∀ t, t<W-14 → white (f (14+t)) = true := by
    intro t ht
    rw [bytesAt _ (by omega)]
    have h : 14+t < width j/8 := by change 14+t<W; omega
    simp [rawByte,hh,h,show ¬ 14+t<14 by omega]
    decide
  have clauseRead : ∀ t, t<16 → f (W+t) = byteOf (flipClause peer) t := by
    intro t ht
    rw [bytesAt _ (by omega)]
    change (rawByte j peer (W+t)).toNat = _
    simp [rawByte,← show W=width j/8 from rfl,hh,hc0,byteOf,show W+t-W=t by omega,
      show ¬ W+t<14 by omega,show ¬ W+t<W by omega,show W+t<W+16 by omega]
  have forceRead : ∀ t, t<198 → f (W+16+t) = byteOf forcingPrefix t := by
    intro t ht
    rw [bytesAt _ (by omega)]
    have idx : W+16+t-W-16=t := by omega
    simp [rawByte,← show W=width j/8 from rfl,hh,hc0,hp,byteOf,idx,
      show ¬ W+16+t<14 by omega,show ¬ W+16+t<W by omega,
      show ¬ W+16+t<W+16 by omega,show W+16+t<W+16+198 by omega]
  have bodyGap : ∀ t, t<T-18-(W+214) → white (f (W+214+t)) = true := by
    intro t ht
    rw [bytesAt _ (by omega)]
    have h : W+214+t<bitLength j/8-18 := by change W+214+t<T-18; omega
    simp [rawByte,← show W=width j/8 from rfl,hh,hc0,hp,hs,h,
      show ¬ W+214+t<14 by omega,show ¬ W+214+t<W by omega,
      show ¬ W+214+t<W+16 by omega,show ¬ W+214+t<W+16+198 by omega]
    decide
  have suffixRead : ∀ t, t<18 → f (T-18+t) = byteOf suffix t := by
    intro t ht
    rw [bytesAt _ (by omega)]
    have idx : T-18+t-(T-18)=t := by omega
    simp [rawByte,← show W=width j/8 from rfl,← show T=bitLength j/8 from rfl,
      hh,hc0,hp,hs,byteOf,idx,show ¬ T-18+t<14 by omega,
      show ¬ T-18+t<W by omega,show ¬ T-18+t<W+16 by omega,
      show ¬ T-18+t<W+16+198 by omega,show ¬ T-18+t<T-18 by omega]
  have decomp : ∀ s, scan f 0 T s =
      scan f 0 14 (scan f 14 (W-14) (scan f W 16 (scan f (W+16) 198
        (scan f (W+214) (T-18-(W+214)) (scan f (T-18) 18 s))))) := by
    intro s
    have last := scanAppend f (W+214) (T-18-(W+214)) 18 s
    rw [show T-18-(W+214)+18=T-(W+214) by omega,
      show W+214+(T-18-(W+214))=T-18 by omega] at last
    have body := scanAppend f (W+16) 198 (T-(W+214)) s
    rw [show 198+(T-(W+214))=T-(W+16) by omega,
      show W+16+198=W+214 by omega,last] at body
    have first := scanAppend f W 16 (T-(W+16)) s
    rw [show 16+(T-(W+16))=T-W by omega,body] at first
    have gap := scanAppend f 14 (W-14) (T-W) s
    rw [show W-14+(T-W)=T-14 by omega,show 14+(W-14)=W by omega,first] at gap
    have hd := scanAppend f 0 14 (T-14) s
    rw [show 14+(T-14)=T by omega,Nat.zero_add,gap] at hd
    exact hd
  change (flush (scan f 0 T ([],[]))).2 = _
  rw [decomp,scanSlice _ _ _ _ _ headerRead,
    scanWhitespace _ _ _ _ headGap,if_neg (show W-14≠0 by omega),
    scanSlice _ _ _ _ _ clauseRead,scanSlice _ _ _ _ _ forceRead,
    scanWhitespace _ _ _ _ bodyGap,if_neg (show T-18-(W+214)≠0 by omega),
    scanSlice _ _ _ _ _ suffixRead]
  simp [blocks,hh,hc,hp,hs]

def forces (v : Nat) : List Clause :=
  [⟨⟨v,true⟩,⟨800,true⟩,⟨808,true⟩⟩,
   ⟨⟨v,true⟩,⟨800,true⟩,⟨808,false⟩⟩,
   ⟨⟨v,true⟩,⟨800,false⟩,⟨808,true⟩⟩,
   ⟨⟨v,true⟩,⟨800,false⟩,⟨808,false⟩⟩]

def witnessFormula (peer : Bool) : Formula :=
  ⟨808,⟨⟨8,!peer⟩,⟨80,!peer⟩,⟨88,!peer⟩⟩ :: (forces 8 ++ forces 80 ++ forces 88)⟩

theorem parsedPadded (j : Nat) (peer : Bool) :
    parse (bytes j peer) = some (witnessFormula peer) := by
  rw [parse,tokenizePadded]
  cases peer <;> decide

theorem assignmentCore (peer : Bool) (a : Nat → Bool) :
    (witnessFormula peer).clauses.all (clauseValue a) =
      core peer (a 8) (a 80) (a 88) (a 800) (a 808) := by
  cases peer <;> simp [witnessFormula,forces,clauseValue,litValue,core,forcing,
    Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

theorem paddedMeaning (j : Nat) (peer : Bool) :
    satisfiable (bitLength j) (bytes j peer) ↔ coreSatisfiable peer := by
  constructor
  · rintro ⟨f,h,a,sat⟩
    rw [parsedPadded] at h
    cases h
    exact ⟨a 8,a 80,a 88,a 800,a 808,(assignmentCore peer a) ▸ sat⟩
  · rintro ⟨a,b,c,d,e,h⟩
    let valuation := fun v : Nat =>
      if v=8 then a else if v=80 then b else if v=88 then c else if v=800 then d else e
    refine ⟨witnessFormula peer,parsedPadded j peer,valuation,?_⟩
    rw [assignmentCore]
    simpa [valuation] using h

theorem paddedSemantics : PaddedDIMACSSemantics valid satisfiable :=
  ⟨fun j peer => ⟨aligned j,_,parsedPadded j peer⟩,paddedMeaning⟩

theorem oppositePadded (j : Nat) :
    satisfiable (bitLength j) (bytes j false) ∧ ¬ satisfiable (bitLength j) (bytes j true) :=
  ⟨(paddedMeaning j false).mpr positiveCore,fun h => negativeCore ((paddedMeaning j true).mp h)⟩

theorem wordOneDiffers (j : Nat) :
    nativeMemory (bytes j false) 1 ≠ nativeMemory (bytes j true) 1 := by
  let W := width j/8
  have w : 32 ≤ W := by have := widthGe j; omega
  have large : W+256<bitLength j/8 := fileLarge j
  have hh := (blockSizes false).1
  have hc := (blockSizes false).2.1
  have low (peer : Bool) (t : Nat) (ht : t<2) :
      readByte (bytes j peer) (W+t) = byteOf (flipClause peer) t := by
    simp [readByte,show W+t<bitLength j/8 by omega,bytes,rawByte,byteOf,
      ← show W=width j/8 from rfl,hh,hc,show W+t-W=t by omega,
      show ¬ W+t<14 by omega,show ¬ W+t<W by omega,show W+t<W+16 by omega]
  have value (peer : Bool) :
      nativeMemory (bytes j peer) 1 % 65536 = if peer then 11552 else 8224 := by
    unfold nativeMemory
    rw [exactWidth,Nat.one_mul]
    change packLE (readByte (bytes j peer)) W W % 65536 = _
    generalize ht : W-2 = t
    have he : W=t+2 := by omega
    conv => lhs; arg 1; arg 3; rw [he]
    change (readByte (bytes j peer) W +
        256*(readByte (bytes j peer) (W+1) +
          256*packLE (readByte (bytes j peer)) (W+1+1) t)) % 65536 = _
    rw [← Nat.add_zero W,low peer 0 (by decide),low peer 1 (by decide)]
    cases peer
    · have h0 : byteOf (flipClause false) 0 = 32 := by decide
      have h1 : byteOf (flipClause false) 1 = 32 := by decide
      rw [h0,h1]
      simp only [Bool.false_eq_true,if_false]
      omega
    · have h0 : byteOf (flipClause true) 0 = 32 := by decide
      have h1 : byteOf (flipClause true) 1 = 45 := by decide
      rw [h0,h1]
      simp only [ite_true]
      omega
  intro eq
  have h := value false
  rw [eq,value true] at h
  contradiction

#print axioms scanExtraWhitespace
#print axioms parsedPadded
#print axioms wordOneDiffers
#print axioms paddedSemantics
end SixSlotNativeCarry.NativeDIMACS
