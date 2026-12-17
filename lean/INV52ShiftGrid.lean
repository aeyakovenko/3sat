/- Cyclic partitions of a fixed, finite one-head trace. Lean 4.19, core only. -/
set_option autoImplicit false
namespace JointShift
variable {S L : Nat}

def owner (S L r a : Nat) := (a + S - r) % S / L
def hit (S L r a b : Nat) := if owner S L r a = owner S L r b then 0 else 1
def dist (S a b : Nat) := min (a-b + (b-a)) (S - (a-b + (b-a)))

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem plus (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, total, total]; omega

def flag (k r : Nat) : Nat := if r < k then 1 else 0

theorem flags (k n : Nat) : total (flag k) n = min k n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih]; unfold flag; split <;> omega

private theorem stay {z d : Nat} (pos : 0 < L) (tiles : L ∣ S)
    (hz : z < S) (short : d + L ≤ S) :
    z / L = (z+d)%S / L ↔ z%L + d < L := by
  have e := Nat.div_add_mod z L
  have f := Nat.div_add_mod ((z+d)%S) L
  have g := Nat.mod_lt ((z+d)%S) pos
  constructor
  · intro eq
    rw [← eq] at f
    by_cases h : z+d < S
    · rw [Nat.mod_eq_of_lt h] at f g
      omega
    · have he : (z+d)%S = z+d-S := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [he] at f
      have := Nat.mod_lt z pos
      omega
  · intro h
    have lt : z/L < S/L := (Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [Nat.div_mul_cancel tiles]; exact hz)
    have bound := Nat.mul_le_mul_left L lt
    rw [Nat.mul_succ,Nat.mul_div_cancel' tiles] at bound
    rw [Nat.mod_eq_of_lt (by omega : z+d < S),
      show z+d = z%L+d+L*(z/L) by omega, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt h, Nat.zero_add]

private theorem residue {a r : Nat} (tiles : L ∣ S) (size : L ≤ S) (hr : r < L) :
    (a+S-r)%S%L = if r ≤ a%L then a%L-r else a%L+L-r := by
  rw [Nat.mod_mod_of_dvd _ tiles, show a+S-r = a+(L-r)+(S-L) by omega,
      Nat.add_mod _ (S-L), Nat.mod_eq_zero_of_dvd (Nat.dvd_sub tiles (Nat.dvd_refl L)),
      Nat.add_zero, Nat.mod_mod, ← Nat.mod_add_mod, show a%L+(L-r) = a%L+L-r by omega]
  have := Nat.mod_lt a (show 0 < L by omega)
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

-- An oriented arc from a through a+d crosses the residues a+1,...,a+min(d,L).
theorem arc {a d r : Nat} (pos : 0 < L) (tiles : L ∣ S)
    (hr : r < L) (short : d+L ≤ S) :
    hit S L r a ((a+d)%S) + flag (a%L+1) r =
    flag (a%L+1+min L d) r + flag (a%L+1+min L d-L) r := by
  have moved : ((a+d)%S+S-r)%S = ((a+S-r)%S+d)%S := by
    rw [show (a+d)%S+S-r = (a+d)%S+(S-r) by omega,
      Nat.mod_add_mod, Nat.mod_add_mod, show a+d+(S-r) = a+S-r+d by omega]
  unfold hit owner flag
  rw [moved]
  simp only [stay (z:=(a+S-r)%S) pos tiles (Nat.mod_lt _ (by omega)) short, residue (a:=a) tiles (by omega) hr]
  have := Nat.mod_lt a pos
  repeat' first | omega | split

private theorem oriented {a d : Nat} (pos : 0 < L) (tiles : L ∣ S) (short : d+L ≤ S) :
    total (fun r => hit S L r a ((a+d)%S)) L = min L d := by
  let u := a%L+1
  let v := u+min L d
  have lift (n : Nat) (hn : n ≤ L) :
      total (fun r => hit S L r a ((a+d)%S)) n + total (flag u) n =
      total (flag v) n + total (flag (v-L)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have step : hit S L n a ((a+d)%S) + flag u n = flag v n + flag (v-L) n :=
        arc pos tiles hn short
      have := ih (by omega)
      simp only [total]
      omega
  have e := lift L (Nat.le_refl _)
  rw [flags,flags,flags] at e
  have := Nat.mod_lt a pos
  unfold v u at e
  omega

theorem pair (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S) (a b : Fin S) :
    total (fun r => hit S L r a b) L = min L (dist S a b) := by
  have dir (x y : Nat) (hx : x < S) (hy : y < S) (h : x ≤ y) :
      total (fun r => hit S L r x y) L = min L (dist S x y) := by
    by_cases near : y-x ≤ S-(y-x)
    · have e := oriented (a:=x) (d:=y-x) pos tiles (by omega)
      rw [show x+(y-x) = y by omega,Nat.mod_eq_of_lt hy] at e
      unfold dist
      omega
    · have e := oriented (a:=y) (d:=S-(y-x)) pos tiles (by omega)
      rw [show y+(S-(y-x)) = x+S by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx] at e
      have sym : (fun r => hit S L r x y) = (fun r => hit S L r y x) := by
        funext r; unfold hit; simp only [eq_comm (a := owner S L r x) (b := owner S L r y)]
      rw [sym,e]
      unfold dist
      omega
  by_cases h : a.val ≤ b.val
  · exact dir _ _ a.isLt b.isLt h
  · have sym : (fun r => hit S L r a b) = (fun r => hit S L r b a) := by
      funext r; unfold hit; simp only [eq_comm (a := owner S L r a) (b := owner S L r b)]
    rw [sym,dir _ _ b.isLt a.isLt (by omega)]
    unfold dist
    rw [Nat.add_comm (b.val-a.val)]

def along (g : Fin S → Fin S → Nat) : List (Fin S) → Nat
  | [] => 0
  | [_] => 0
  | a::b::xs => g a b + along g (b::xs)

def X (L : Nat) (xs : List (Fin S)) (r : Nat) :=
  along (fun a b => hit S L r a b) xs

def mass (L : Nat) (xs : List (Fin S)) :=
  along (fun a b => min L (dist S a b)) xs

theorem crossings (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S)
    (xs : List (Fin S)) : total (X L xs) L = mass L xs := by
  have zero (n : Nat) : total (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total, ih]
  induction xs with
  | nil => exact zero L
  | cons a tail ih =>
    cases tail with
    | nil => exact zero L
    | cons b tail =>
      change total (fun r => hit S L r a b + X L (b::tail) r) L =
        min L (dist S a b) + mass L (b::tail)
      rw [plus, pair pos tiles two, ih]

theorem singleBank (xs : List (Fin S)) (r : Nat) : X S xs r = 0 := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      change hit S S r a b + X S (b::tail) r = 0
      have h (z : Nat) : owner S S r z = 0 :=
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))
      simp [ih, hit, h]

def load (L r u : Nat) : List (Fin S) → Nat
  | [] => 0
  | h::xs => (if owner S L r h = u then 1 else 0) + load L r u xs

def K (L C : Nat) (xs : List (Fin S)) (r : Nat) :=
  total (fun u => (load L r u xs - 1)/C) (S/L)

def cost (L C α β : Nat) (xs : List (Fin S)) (r : Nat) :=
  α * X L xs r + β * K L C xs r

-- Minimize (infeasibility, primary, secondary, index).
def ranks (t f g : Nat → Nat) (i j : Nat) : Prop :=
  t i < t j ∨ t i = t j ∧ (f i < f j ∨ f i = f j ∧
    (g i < g j ∨ g i = g j ∧ i ≤ j))

def better (t f g : Nat → Nat) (i j : Nat) : Bool :=
  decide (t i < t j) || (decide (t i = t j) && (decide (f i < f j) ||
    (decide (f i = f j) && (decide (g i < g j) ||
      (decide (g i = g j) && decide (i ≤ j))))))

theorem better_iff (t f g : Nat → Nat) (i j : Nat) :
    better t f g i j = true ↔ ranks t f g i j := by simp [better,ranks]

def pick (t f g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let i := pick t f g n
           if better t f g i n then i else n

theorem best (t f g : Nat → Nat) (n : Nat) (hn : 0 < n) :
    pick t f g n < n ∧ ∀ j, j < n → ranks t f g (pick t f g n) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [pick, better, ranks]
    obtain ⟨lt,pre⟩ := ih (by omega)
    rw [pick]
    split
    · next he =>
        refine ⟨by omega, fun j hj => ?_⟩
        by_cases last : j = n
        · subst j; exact (better_iff ..).mp he
        exact pre j (by omega)
    · next he =>
        refine ⟨by omega, fun j hj => ?_⟩
        by_cases last : j = n
        · subst j; unfold ranks; omega
        have e := pre j (by omega)
        rw [better_iff] at he
        unfold ranks at *
        omega

def tie (L C : Nat) (xs : List (Fin S)) :=
  pick (fun _ => 0) (X L xs) (K L C xs) L

def joint (L C α β : Nat) (xs : List (Fin S)) :=
  pick (fun _ => 0) (cost L C α β xs) (X L xs) L

def penalty (L : Nat) (xs : List (Fin S)) (r : Nat) :=
  if X L xs r ≤ mass L xs / L then 0 else 1

def bounded (L C α β : Nat) (xs : List (Fin S)) :=
  pick (penalty L xs) (cost L C α β xs) (X L xs) L

theorem feasible (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S)
    (xs : List (Fin S)) : ∃ r, r < L ∧ X L xs r ≤ mass L xs / L := by
  apply Classical.byContradiction
  intro bad
  have lower (n : Nat) (h : n ≤ L) :
      n * (mass L xs / L + 1) ≤ total (X L xs) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have e : mass L xs / L < X L xs n :=
        Nat.lt_of_not_ge (fun le => bad ⟨n,h,le⟩)
      rw [Nat.succ_mul,total]
      exact Nat.add_le_add (ih (by omega)) e
  have e := lower L (Nat.le_refl _)
  rw [crossings pos tiles two,Nat.mul_add,Nat.mul_one] at e
  have := Nat.div_add_mod (mass L xs) L
  have := Nat.mod_lt (mass L xs) pos
  omega

theorem optimal (pos : 0 < L) (C α β : Nat) (xs : List (Fin S)) :
    let i := joint L C α β xs
    i < L ∧ ∀ j, j < L → cost L C α β xs i ≤ cost L C α β xs j := by
  obtain ⟨h,p⟩ := best (fun _ => 0) (cost L C α β xs) (X L xs) L pos
  refine ⟨h,fun j hj => ?_⟩
  have e := p j hj
  unfold ranks at e
  dsimp only at e
  unfold joint
  omega

theorem constrained (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S)
    (C α β : Nat) (xs : List (Fin S)) :
    let i := bounded L C α β xs
    i < L ∧ X L xs i ≤ mass L xs / L ∧
    ∀ j, j < L → X L xs j ≤ mass L xs / L →
      cost L C α β xs i ≤ cost L C α β xs j := by
  obtain ⟨r,hr,good⟩ := feasible pos tiles two xs
  obtain ⟨h,p⟩ := best (penalty L xs) (cost L C α β xs) (X L xs) L pos
  let i := bounded L C α β xs
  have hi : X L xs i ≤ mass L xs / L := by
    have e : ranks (penalty L xs) (cost L C α β xs) (X L xs) i r := p r hr
    have eq : penalty L xs r = 0 := if_pos good
    unfold ranks at e
    rw [eq] at e
    have zero : penalty L xs i = 0 := by omega
    unfold penalty at zero
    split at zero <;> omega
  refine ⟨h,hi,fun j hj hj' => ?_⟩
  have e : ranks (penalty L xs) (cost L C α β xs) (X L xs) i j := p j hj
  have eq : penalty L xs j = 0 := if_pos hj'
  unfold ranks at e
  rw [eq] at e
  change cost L C α β xs i ≤ _
  omega

theorem tie_safe (pos : 0 < L) (C : Nat) (xs : List (Fin S)) :
    let i := tie L C xs
    i < L ∧ ∀ j, j < L → X L xs i ≤ X L xs j ∧
      (X L xs i = X L xs j → K L C xs i ≤ K L C xs j) := by
  obtain ⟨h,p⟩ := best (fun _ => 0) (X L xs) (K L C xs) L pos
  refine ⟨h,fun j hj => ?_⟩
  have e := p j hj
  unfold ranks at e
  dsimp only at e
  unfold tie
  omega
end JointShift


/- INV-52. Fixed-width counter RAM model. Functional stores describe reads
and writes extensionally. A tick counts one iteration, not Lean reductions. -/
set_option autoImplicit false
namespace FastGrid
open JointShift
variable {S L : Nat}

abbrev Store := Array Nat
def read (f : Store) (i : Nat) : Nat := (f[i]?).getD 0
def blank (n : Nat) : Store := Array.replicate n 0

-- Total semantics for arbitrary arrays. The grid preallocates its counters.
def put (f : Store) (i v : Nat) : Store :=
  if h : i < f.size then f.set i v h
  else (f ++ blank (i-f.size)).push v

@[simp] theorem empty_read (n i : Nat) : read (blank n) i = 0 := by
  simp only [read,blank,Array.getElem?_replicate]
  split <;> rfl

theorem read_put (f : Store) (i v j : Nat) :
    read (put f i v) j = if j = i then v else read f j := by
  unfold put
  split
  · next h =>
      simp only [read, Array.getElem?_set]
      by_cases e : j=i
      · subst j; simp
      · simp [e,Ne.symm e]
  · next h =>
      simp only [read,blank,Array.getElem?_push,Array.size_append,Array.size_replicate,
        Array.getElem?_append,Array.getElem?_replicate,show f.size+(i-f.size)=i by omega]
      by_cases e : j=i
      · subst j; simp
      · rw [if_neg e,if_neg e]
        split
        · rfl
        · rw [Array.getElem?_eq_none (by omega : f.size ≤ j)]
          split <;> rfl

def inc (f : Store) (i : Nat) := put f i (read f i + 1)
def upto (f : Store) (r : Nat) := total (read f) (r+1)

theorem inc_total (f : Store) (i n : Nat) :
    total (read (inc f i)) n = total (read f) n + (if i < n then 1 else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total]
    rw [inc, read_put]
    by_cases eq : n = i
    · subst n; simp [Nat.add_assoc]
    · rw [if_neg eq]
      split <;> split <;> omega

theorem minus_flag (f : Store) (i r : Nat) :
    upto (inc f i) r + flag i r = upto f r + 1 := by
  unfold upto flag
  rw [inc_total]
  split <;> split <;> omega

structure Marks where
  plus : Store
  minus : Store
  ticks : Nat

def mark (L a d : Nat) (m : Marks) : Marks :=
  let u := a%L+1
  let v := u + min L d
  ⟨inc (inc m.plus 0) u, inc (inc m.minus (min L v)) (v-L), m.ticks+1⟩

-- Orient the shorter arc. Either orientation suffices for antipodal heads.
def edge (S L a b : Nat) (m : Marks) : Marks :=
  let x := min a b
  let y := max a b
  if S = L then {m with ticks := m.ticks+1}
  else if y-x ≤ S-(y-x) then mark L x (y-x) m else mark L y (S-(y-x)) m

def delta (m p : Marks) (r x : Nat) : Prop :=
  upto p.plus r + upto m.minus r = upto m.plus r + upto p.minus r + x

theorem mark_ok (pos : 0 < L) (tiles : L ∣ S) (a d r : Nat)
    (hr : r < L) (short : d+L ≤ S) (m : Marks) :
    delta m (mark L a d m) r (hit S L r a ((a+d)%S)) := by
  let u := a%L+1
  let v := u+min L d
  have h : hit S L r a ((a+d)%S) + flag u r = flag v r + flag (v-L) r :=
    arc pos tiles hr short
  have eq : flag (min L v) r = flag v r := by unfold flag; split <;> split <;> omega
  have h1 := minus_flag m.plus 0 r
  have h2 := minus_flag (inc m.plus 0) u r
  have h3 := minus_flag m.minus (min L v) r
  have h4 := minus_flag (inc m.minus (min L v)) (v-L) r
  rw [eq] at h3
  rw [show flag 0 r = 0 from if_neg (by omega)] at h1
  change upto (inc (inc m.plus 0) u) r + upto m.minus r =
    upto m.plus r + upto (inc (inc m.minus (min L v)) (v-L)) r + _
  omega

theorem flip (S L r a b : Nat) : hit S L r a b = hit S L r b a := by
  simp only [hit,eq_comm (a:=owner S L r a) (b:=owner S L r b)]

theorem edge_ok (pos : 0 < L) (tiles : L ∣ S) (layout : S=L ∨ L+L ≤ S)
    (a b : Fin S) (r : Nat) (hr : r < L) (m : Marks) :
    delta m (edge S L a b m) r (hit S L r a b) := by
  by_cases one : S=L
  · subst S
    have h (x : Nat) : owner L L r x = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ pos)
    simp [edge,delta,hit,h,Nat.add_comm]
  let x := min a.val b.val
  let y := max a.val b.val
  have hx : x < S := by unfold x; omega
  have hy : y < S := by unfold y; omega
  have hxy : x ≤ y := by unfold x y; omega
  have hh : hit S L r a b = hit S L r x y := by
    unfold x y
    by_cases ab : a.val ≤ b.val
    · rw [Nat.min_eq_left ab,Nat.max_eq_right ab]
    · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),flip]
  rw [hh]
  unfold edge
  simp only [if_neg one]
  by_cases near : y-x ≤ S-(y-x)
  · rw [if_pos near]
    have e := mark_ok pos tiles x (y-x) r hr (by omega) m
    rwa [show x+(y-x)=y by omega,Nat.mod_eq_of_lt hy] at e
  · rw [if_neg near,flip]
    have e := mark_ok pos tiles y (S-(y-x)) r hr (by omega) m
    rwa [show y+(S-(y-x))=x+S by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx] at e

def marks (L : Nat) : List (Fin S) → Marks
  | [] | [_] => ⟨blank (L+1),blank (L+1),0⟩
  | a::b::xs => edge S L a b (marks L (b::xs))

theorem marks_ok (pos : 0 < L) (tiles : L ∣ S) (layout : S=L ∨ L+L ≤ S)
    (xs : List (Fin S)) (r : Nat) (hr : r < L) :
    upto (marks L xs).plus r = upto (marks L xs).minus r + X L xs r := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      have e := edge_ok pos tiles layout a b r hr (marks L (b::tail))
      unfold delta at e
      rw [marks]
      change _ = _ + (hit S L r a b + X L (b::tail) r)
      omega

structure Scan where
  p : Nat
  q : Nat
  out : Store
  ticks : Nat

def decode (m : Marks) : Nat → Scan
  | 0 => ⟨0,0,blank m.plus.size,0⟩
  | i+1 =>
    let s := decode m i
    let p := s.p + read m.plus i
    let q := s.q + read m.minus i
    ⟨p,q,put s.out i (p-q),s.ticks+1⟩

theorem decode_ok (m : Marks) (n : Nat) :
    let s := decode m n
    s.p = total (read m.plus) n ∧ s.q = total (read m.minus) n ∧ s.ticks = n ∧
    ∀ i, i < n → read s.out i = upto m.plus i - upto m.minus i := by
  induction n with
  | zero => simp [decode,total]
  | succ n ih =>
    obtain ⟨hp,hq,ht,h⟩ := ih
    simp only [decode,hp,hq,ht,total,true_and]
    intro i hi
    by_cases he : i=n
    · subst i; simp [read_put,upto,total]
    · rw [read_put,if_neg he,h i (by omega)]

-- A doubled histogram turns every cyclic window into one ordinary interval.
structure Hist where
  freq : Store
  first : Nat
  ticks : Nat

def hist (L : Nat) : List (Fin S) → Hist
  | [] => ⟨blank (S+S),0,0⟩
  | h::xs =>
    let f := hist L xs
    ⟨inc (inc f.freq h) (h.val+S), f.first + flag L h, f.ticks+1⟩

def inside (s L h : Nat) := if s ≤ h ∧ h < s+L then 1 else 0

def window (s L : Nat) : List (Fin S) → Nat
  | [] => 0
  | h::xs => (inside s L h + inside s L (h.val+S)) + window s L xs

theorem first_ok (size : L ≤ S) (xs : List (Fin S)) :
    (hist L xs).first = window 0 L xs ∧ (hist L xs).ticks = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons h t ih =>
    have he : ¬ h.val+S < L := by omega
    simp [hist,window,inside,flag,ih.1,ih.2,he,Nat.add_comm]
    omega

private theorem slide (s L h : Nat) :
    inside s L h + (if s+L=h then 1 else 0) =
    inside (s+1) L h + (if s=h then 1 else 0) := by
  unfold inside
  repeat' first | omega | split

private theorem inc_eq (f : Store) (i s : Nat) :
    read (inc f i) s = read f s + (if s=i then 1 else 0) := by
  rw [inc, read_put]; split <;> simp_all

theorem balance (s L : Nat) (xs : List (Fin S)) :
    window s L xs + read (hist L xs).freq (s+L) =
    window (s+1) L xs + read (hist L xs).freq s := by
  induction xs with
  | nil => simp [window,hist]
  | cons a t ih =>
    have h := slide s L a
    have k := slide s L (a.val+S)
    simp only [hist,window,inc_eq]
    omega

private theorem bucket (pos : 0 < L) (z u : Nat) :
    z/L = u ↔ L*u ≤ z ∧ z < L*u + L := by
  rw [← Nat.mul_succ,Nat.mul_comm L u,Nat.mul_comm L (u+1),
    ← Nat.le_div_iff_mul_le pos,← Nat.div_lt_iff_lt_mul pos]
  omega

theorem member (pos : 0 < L) (size : L ≤ S) (h : Fin S)
    (r u : Nat) (hr : r < L) (hu : L*u+L ≤ S) :
    inside (L*u+r) L h + inside (L*u+r) L (h.val+S) =
    if owner S L r h = u then 1 else 0 := by
  have hlt := h.isLt
  have mod : (h.val+S-r)%S = if r ≤ h.val then h.val-r else h.val+S-r := by
    split
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    · exact Nat.mod_eq_of_lt (by omega)
  unfold inside owner
  rw [mod]
  simp only [bucket pos]
  repeat' first | omega | split

theorem window_ok (pos : 0 < L) (size : L ≤ S) (xs : List (Fin S))
    (r u : Nat) (hr : r < L) (hu : L*u+L ≤ S) :
    window (L*u+r) L xs = load L r u xs := by
  induction xs with
  | nil => rfl
  | cons h tail ih => rw [window,load,member pos size h r u hr hu,ih]

structure Roll where
  count : Nat
  cuts : Store
  ticks : Nat

def step (f : Store) (L C s r : Nat) (b : Roll) : Roll :=
  ⟨b.count + read f (s+L) - read f s,put b.cuts r (read b.cuts r + (b.count-1)/C),b.ticks+1⟩

-- One row processes consecutive window starts L*u, ..., L*u+L-1.
def row (f : Store) (L C u : Nat) (b : Roll) : Nat → Roll
  | 0 => b
  | k+1 => step f L C (L*u+k) k (row f L C u b k)

theorem row_ok (pos : 0 < L) (xs : List (Fin S)) (C u : Nat)
    (hu : L*u+L ≤ S) (b : Roll) (initial : b.count = window (L*u) L xs)
    (n : Nat) (hn : n ≤ L) :
    let d := row (hist L xs).freq L C u b n
    d.count = window (L*u+n) L xs ∧ d.ticks = b.ticks+n ∧
    ∀ r, r < L → read d.cuts r = read b.cuts r + if r < n then (load L r u xs - 1)/C else 0 := by
  induction n with
  | zero => simp [row,initial]
  | succ n ih =>
    obtain ⟨cnt,tick,pre⟩ := ih (by omega)
    simp only [row,step,cnt,tick]
    refine ⟨?_,by omega,fun r hr => ?_⟩
    · rw [balance,Nat.add_sub_cancel,Nat.add_assoc]
    · by_cases e : r = n
      · subst r
        rw [read_put,if_pos rfl,pre n hr,if_neg (Nat.lt_irrefl _),Nat.add_zero,
          window_ok pos (by omega) xs n u hr hu,if_pos (by omega)]
      · rw [read_put,if_neg e,pre r hr]
        have eq : r < n+1 ↔ r < n := by omega
        simp only [eq]

def sweep (f : Hist) (L C : Nat) : Nat → Roll
  | 0 => ⟨f.first,blank L,0⟩
  | u+1 => row f.freq L C u (sweep f L C u) L

theorem sweep_ok (pos : 0 < L) (size : L ≤ S) (xs : List (Fin S)) (C n : Nat)
    (bound : L*n ≤ S) :
    let d := sweep (hist L xs) L C n
    d.count = window (L*n) L xs ∧ d.ticks = L*n ∧
    ∀ r, r < L → read d.cuts r = total (fun u => (load L r u xs-1)/C) n := by
  induction n with
  | zero => simp [sweep,total,(first_ok size xs).1]
  | succ n ih =>
    rw [Nat.mul_succ] at bound
    obtain ⟨cnt,tick,pre⟩ := ih (by omega)
    obtain ⟨a,b,c⟩ := row_ok pos xs C n bound _ cnt L (Nat.le_refl _)
    simp only [sweep,Nat.mul_succ]
    refine ⟨a,?_,fun r hr => ?_⟩
    · rw [b,tick]
    · rw [c r hr,pre r hr,if_pos hr,total]

structure Grid where
  crossings : Store
  snapshots : Store
  ticks : Nat

def compute (L C : Nat) (xs : List (Fin S)) : Grid :=
  let f := hist L xs
  let m := marks L xs
  let a := decode m L
  let b := sweep f L C (S/L)
  ⟨a.out,b.cuts,f.ticks + m.ticks + a.ticks + b.ticks⟩

theorem mark_ticks (L : Nat) (xs : List (Fin S)) :
    (marks L xs).ticks = xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b tail =>
      have h (m : Marks) : (edge S L a b m).ticks = m.ticks+1 := by
        unfold edge
        split
        · rfl
        · dsimp only; split <;> rfl
      rw [marks,h,ih]; simp

private theorem shape (size : 0 < S) (tiles : L ∣ S) : S=L ∨ L+L ≤ S := by
  have eq := Nat.mul_div_cancel' tiles
  by_cases k : 2 ≤ S/L
  · have he := Nat.mul_le_mul_left L k
    rw [Nat.mul_two,eq] at he
    exact Or.inr he
  · have zero : S/L ≠ 0 := by
      intro e; rw [e,Nat.mul_zero] at eq; omega
    rw [show S/L=1 from Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge k)) (Nat.pos_of_ne_zero zero),Nat.mul_one] at eq
    exact Or.inl eq.symm

/-- One tick per head, edge, decoded residue or rolling window.
The counter-RAM convention charges an indexed store operation one unit. -/
theorem exact_grid (size : 0 < S) (pos : 0 < L) (tiles : L ∣ S)
    (C : Nat) (xs : List (Fin S)) :
    let g := compute L C xs
    g.ticks = xs.length + (xs.length - 1) + L + S ∧
    ∀ r, r < L → read g.crossings r = X L xs r ∧ read g.snapshots r = K L C xs r := by
  have ls := Nat.le_of_dvd size tiles
  have eq := Nat.mul_div_cancel' tiles
  obtain ⟨_,_,ticks,decodeAt⟩ := decode_ok (marks L xs) L
  obtain ⟨_,sweepTicks,sweepAt⟩ := sweep_ok pos ls xs C (S/L) (Nat.le_of_eq eq)
  simp only [compute,ticks,sweepTicks,mark_ticks,(first_ok ls xs).2,eq,true_and]
  intro r hr
  refine ⟨?_,sweepAt r hr⟩
  rw [decodeAt r hr,marks_ok pos tiles (shape size tiles) xs r hr]
  omega

theorem linear_ticks (size : 0 < S) (pos : 0 < L) (tiles : L ∣ S)
    (C : Nat) (xs : List (Fin S)) :
    (compute L C xs).ticks ≤ 2*(xs.length+S) := by
  rw [(exact_grid size pos tiles C xs).1]
  have := Nat.le_of_dvd size tiles
  omega

-- The same deterministic selection rule on the two computed columns.
def score (g : Grid) (a b r : Nat) := a * read g.crossings r + b * read g.snapshots r

def winner (L a b : Nat) (g : Grid) :=
  pick (fun _ => 0) (score g a b) (read g.crossings) L

def capped (L a b : Nat) (g : Grid) :=
  let limit := total (read g.crossings) L / L
  pick (fun r => if read g.crossings r ≤ limit then 0 else 1) (score g a b) (read g.crossings) L

def tieBreak (L : Nat) (g : Grid) :=
  pick (fun _ => 0) (read g.crossings) (read g.snapshots) L

private theorem same_pick (t f g t' f' g' : Nat → Nat) (n : Nat)
    (e : ∀ r, r < n → t r = t' r ∧ f r = f' r ∧ g r = g' r) :
    pick t f g n = pick t' f' g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun r hr => e r (by omega))
    have hi : pick t' f' g' n < n+1 := by
      by_cases z : n=0
      · subst n; simp [pick]
      · have := (best t' f' g' n (by omega)).1
        omega
    have p := e _ hi
    have q := e n (by omega)
    simp only [pick,h,better,p.1,p.2.1,p.2.2,q.1,q.2.1,q.2.2]

theorem selects (size : 0 < S) (pos : 0 < L) (tiles : L ∣ S)
    (C a b : Nat) (xs : List (Fin S)) :
    let g := compute L C xs
    winner L a b g = joint L C a b xs ∧ tieBreak L g = tie L C xs ∧
    capped L a b g = bounded L C a b xs := by
  let g := compute L C xs
  have e := (exact_grid size pos tiles C xs).2
  have eq (n : Nat) (hn : n ≤ L) : total (read g.crossings) n = total (X L xs) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,total,ih (by omega),(e n hn).1]
  have budget (r : Nat) (hr : r < L) :
      (if read g.crossings r ≤ total (read g.crossings) L / L then 0 else 1) = penalty L xs r := by
    unfold penalty
    rw [eq L (Nat.le_refl _), (e r hr).1]
    rcases shape size tiles with h|h
    · subst S; simp [singleBank]
    · rw [JointShift.crossings pos tiles h]
  refine ⟨same_pick _ _ _ _ _ _ _ ?_,same_pick _ _ _ _ _ _ _ ?_,
    same_pick _ _ _ _ _ _ _ ?_⟩
  · intro r hr
    simp only [score,cost,(e r hr).1,(e r hr).2,and_self]
  · intro r hr
    exact ⟨rfl,e r hr⟩
  · intro r hr
    refine ⟨budget r hr,?_,(e r hr).1⟩
    simp only [score,cost,(e r hr).1,(e r hr).2]
end FastGrid

set_option autoImplicit false
namespace FastGrid
variable {S L : Nat}

@[simp] theorem blank_size (n : Nat) : (blank n).size = n := by simp [blank]

-- Each write used below takes the in-bounds branch.
theorem in_place_range (f : Store) (i v : Nat) (hi : i < f.size) :
    put f i v = f.set i v hi ∧ (put f i v).size = f.size := by
  simp [put,hi]

theorem inc_size (f : Store) (i : Nat) (hi : i < f.size) :
    (inc f i).size = f.size := (in_place_range f i _ hi).2

theorem hist_size (L : Nat) (xs : List (Fin S)) :
    (hist L xs).freq.size = S+S := by
  induction xs with
  | nil => simp [hist]
  | cons a t ih =>
    have h := a.isLt
    have e := inc_size (hist L t).freq a (by omega)
    simp only [hist]
    rw [inc_size _ _ (by omega),e,ih]

private theorem mark_size (pos : 0 < L) (a d : Nat) (m : Marks)
    (h : m.plus.size = L+1 ∧ m.minus.size = L+1) :
    (mark L a d m).plus.size = L+1 ∧ (mark L a d m).minus.size = L+1 := by
  have u := Nat.mod_lt a pos
  have p := inc_size m.plus 0 (by omega)
  have q := inc_size m.minus (min L (a%L+1+min L d)) (by omega)
  simp only [mark]
  constructor
  · rw [inc_size _ _ (by omega),p,h.1]
  · rw [inc_size _ _ (by omega),q,h.2]

theorem marks_size (pos : 0 < L) (xs : List (Fin S)) :
    (marks L xs).plus.size = L+1 ∧ (marks L xs).minus.size = L+1 := by
  induction xs with
  | nil => simp [marks]
  | cons a t ih =>
    cases t with
    | nil => simp [marks]
    | cons b t =>
      rw [marks]
      unfold edge
      split
      · exact ih
      · dsimp only
        split <;> exact mark_size pos _ _ _ ih

theorem decode_size (m : Marks) (n : Nat) (hn : n ≤ m.plus.size) :
    (decode m n).out.size = m.plus.size := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have prev := ih (by omega)
    simp only [decode]
    exact (in_place_range _ _ _ (by omega)).2.trans prev

theorem row_size (f : Store) (L C u : Nat) (b : Roll) (n : Nat) (hn : n ≤ b.cuts.size) :
    (row f L C u b n).cuts.size = b.cuts.size := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (by omega)
    simp only [row,step]
    exact (in_place_range _ _ _ (by omega)).2.trans prev

theorem sweep_size (f : Hist) (L C n : Nat) :
    (sweep f L C n).cuts.size = L := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep,row_size _ _ _ _ _ _ (by omega),ih]

-- Total logical cells across the five arrays. No assertion about runtime copies.
def cells (L C : Nat) (xs : List (Fin S)) :=
  let m := marks L xs
  let f := hist L xs
  let g := compute L C xs
  f.freq.size + m.plus.size + m.minus.size + g.crossings.size + g.snapshots.size

theorem footprint (pos : 0 < L) (C : Nat) (xs : List (Fin S)) :
    cells L C xs = 2*S + 4*L + 3 := by
  obtain ⟨p,q⟩ := marks_size pos xs
  simp only [cells,compute,hist_size,p,q,sweep_size]
  rw [decode_size _ _ (by omega),p]
  omega

theorem linear_grid (size : 0 < S) (pos : 0 < L) (tiles : L ∣ S)
    (C : Nat) (xs : List (Fin S)) :
    cells L C xs + (compute L C xs).ticks ≤ 2*xs.length + 8*S + 3 := by
  have := linear_ticks size pos tiles C xs
  have := Nat.le_of_dvd size tiles
  rw [footprint pos]
  omega
end FastGrid
