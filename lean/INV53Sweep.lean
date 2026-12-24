/- Capacity-limited broadcast. Initial arc lemma adapted from INV53Fanout, edc8783. -/
set_option autoImplicit false
namespace INV53
namespace Sweep
variable {S L : Nat}

def owner (S L r a : Nat) := (a + S - r) % S / L
def hit (S L r a b : Nat) := if owner S L r a = owner S L r b then 0 else 1

def flag (k r : Nat) : Nat := if r < k then 1 else 0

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


def edge (L r u v : Nat) : Int :=
  (if r = u%L then 1 else 0) - (if r = v%L then 1 else 0)

def change (S L r x y : Nat) : Int :=
  let d := (y+S-x)%S
  if d < L then edge L r x y else if S-d < L then edge L r y x else 0

private theorem rise {a d r : Nat} (pos : 0 < L) (tiles : L ∣ S)
    (hr : r+1 < L) (short : d+L ≤ S) :
    (hit S L r a ((a+d)%S) : Int) + (if d < L then edge L r a ((a+d)%S) else 0) =
    hit S L (r+1) a ((a+d)%S) := by
  have p := arc (a:=a) pos tiles (r:=r) (by omega) short
  have q := arc (a:=a) pos tiles hr short
  have ha := Nat.mod_lt a pos
  unfold flag at p q
  by_cases small : d < L
  · rw [if_pos small]
    unfold edge
    rw [Nat.mod_mod_of_dvd _ tiles, ← Nat.mod_add_mod a L d]
    rw [Nat.min_eq_right (by omega : d ≤ L)] at p q
    by_cases h : a%L+d < L
    · rw [Nat.mod_eq_of_lt h]
      repeat' first | omega | split at p | split at q | split
    · rw [Nat.mod_eq_sub_mod (by omega : L ≤ a%L+d), Nat.mod_eq_of_lt (by omega : a%L+d-L < L)]
      repeat' first | omega | split at p | split at q | split
  · rw [if_neg small]
    rw [Nat.min_eq_left (by omega : L ≤ d)] at p q
    repeat' first | omega | split at p | split at q

theorem event {r : Nat} (hl : 0 < L) (hd : L ∣ S) (hs : L+L ≤ S)
    (hr : r+1 < L) (x y : Fin S) :
    (hit S L r x y : Int) + change S L r x y = hit S L (r+1) x y := by
  let d := (y.val+S-x.val)%S
  have h : d < S := Nat.mod_lt _ (by omega)
  have xy : (x.val+d)%S = y.val := by
    unfold d
    rw [Nat.add_mod_mod,show x.val+(y.val+S-x.val) = y.val+S by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt y.isLt]
  change (hit S L r x y : Int) + (if d < L then edge L r x y else if S-d < L then edge L r y x else 0) = _
  by_cases short : d+L ≤ S
  · have e := rise (a:=x) hl hd hr short
    rw [xy] at e
    rw [if_neg (show ¬ S-d < L by omega)]
    exact e
  · have yx : (y.val+(S-d))%S = x.val := by
      conv => lhs; arg 1; lhs; rw [← xy]
      rw [Nat.mod_add_mod,show x.val+d+(S-d) = x.val+S by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]
    have e := rise (a:=y) (d:=S-d) hl hd hr (by omega)
    rw [yx] at e
    rw [if_neg (show ¬ d < L by omega)]
    unfold hit at e ⊢
    simpa only [eq_comm] using e


abbrev Group (s : Nat) := Fin s × List (Fin s)
def remote (L r : Nat) (x : Fin S) : List (Fin S) → Nat
  | [] => 0
  | y::ys => hit S L r x y + remote L r x ys
def fee (b : Nat) (m : Int) : Int := ↑((m.toNat + b - 1) / b)
theorem fee_spec {b : Nat} (hb : 0 < b) (m k : Nat) :
    fee b m ≤ (k : Int) ↔ m ≤ k*b := by
  have e : (m+b-1)/b < k+1 ↔ m+b-1 < (k+1)*b := Nat.div_lt_iff_lt_mul hb
  rw [Nat.succ_mul] at e
  change (((m+b-1)/b:Nat):Int) ≤ (k:Int) ↔ m ≤ k*b
  omega

-- A functional specification of buckets. r indexes the transition r → r+1.
def slot (L r : Nat) (x : Fin S) : List (Fin S) → List Int
  | [] => []
  | y::ys =>
    let d := change S L r x y
    if d = 0 then slot L r x ys else d :: slot L r x ys

def push (b : Nat) (n t : Int) : List Int → Int × Int
  | [] => (n,t)
  | d::ds => push b (n+d) (t + (fee b (n+d) - fee b n)) ds

private theorem push_ok (b : Nat) (ds : List Int) (n t : Int) :
    push b n t ds = (n+ds.sum, t + (fee b (n+ds.sum) - fee b n)) := by
  induction ds generalizing n t with
  | nil => simp [push]
  | cons d ds ih =>
    rw [push,ih,List.sum_cons,Int.add_assoc n d ds.sum]
    congr 1
    omega

private theorem slot_ok {r : Nat} (hl : 0 < L) (hd : L ∣ S) (hs : L+L ≤ S)
    (hr : r+1 < L) (x : Fin S) (ys : List (Fin S)) :
    (remote L r x ys : Int) + (slot L r x ys).sum = remote L (r+1) x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have e := event hl hd hs hr x y
    simp only [remote,slot]
    split <;> (try simp only [List.sum_cons]) <;> omega

def tally (b : Nat) : List Int → Int
  | [] => 0
  | m::ms => fee b m + tally b ms
noncomputable section
noncomputable def counts (L r : Nat) (gs : List (Group S)) : List Int :=
  gs.map fun g => ↑(remote L r g.1 g.2)
noncomputable def direct (L b r : Nat) (gs : List (Group S)) : Nat :=
  (tally b (counts L r gs)).toNat

noncomputable def buckets (L r : Nat) (gs : List (Group S)) :=
  gs.map fun g => slot L r g.1 g.2
noncomputable def update (b : Nat) : List (List Int) → List Int → Int → List Int × Int
  | ds::dss, n::ns, t =>
    let p := push b n t ds
    let q := update b dss ns p.2
    (p.1::q.1,q.2)
  | [], ns, t => (ns,t)
  | _::_, [], t => ([],t)

private theorem update_ok {r : Nat} (hl : 0 < L) (hd : L ∣ S) (hs : L+L ≤ S)
    (hr : r+1 < L) (gs : List (Group S)) (b : Nat) (t : Int) :
    update b (buckets L r gs) (counts L r gs) t =
    (counts L (r+1) gs,t+(tally b (counts L (r+1) gs) - tally b (counts L r gs))) := by
  induction gs generalizing t with
  | nil => simp [buckets,counts,update,tally]
  | cons g gs ih =>
    have e := slot_ok hl hd hs hr g.1 g.2
    simp only [buckets,counts,List.map_cons,update,push_ok,e,tally]
    unfold buckets counts at ih
    rw [ih]
    simp only
    congr 1
    omega

noncomputable def sweep (L b : Nat) (gs : List (Group S)) (r : Nat) (ns : List Int) (t : Int) :
    Nat → List Nat
  | 0 => []
  | k+1 =>
    let p := update b (buckets L r gs) ns t
    t.toNat :: sweep L b gs (r+1) p.1 p.2 k
noncomputable def prices (L b : Nat) (gs : List (Group S)) :=
  sweep L b gs 0 (counts L 0 gs) (tally b (counts L 0 gs)) L

private theorem sweep_ok (hl : 0 < L) (hd : L ∣ S) (hs : L+L ≤ S)
    (gs : List (Group S)) (b r k : Nat) (h : r+k ≤ L) :
    sweep L b gs r (counts L r gs) (tally b (counts L r gs)) k =
      (List.range' r k).map (fun i => direct L b i gs) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [sweep,update_ok hl hd hs (by omega)]
      simp only [List.range'_succ, List.map_cons]
      rw [show ∀ a b : Int, a+(b-a)=b by intros; omega]
      exact congrArg (List.cons (direct L b r gs)) (ih (r+1) (by omega))

theorem all_prices (hl : 0 < L) (hd : L ∣ S) (hs : L+L ≤ S) {b : Nat}
    (_hb : 0 < b) (gs : List (Group S)) :
    prices L b gs = (List.range L).map (fun r => direct L b r gs) := by
  simpa only [prices,List.range_eq_range'] using sweep_ok hl hd hs gs b 0 L (by omega)
end
end INV53.Sweep
