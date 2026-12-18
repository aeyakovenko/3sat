/- Finite cyclic shifts for a single broadcast per split group.
    Standalone Lean 4.19.0. See notes/inv53-fanout.md for scope. -/
set_option autoImplicit false
namespace INV53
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

end JointShift

namespace Fanout
open JointShift
variable {S L r : Nat}

def phase (S L r a : Nat) := (a+S-r)%S%L

theorem rotate (tiles : L ∣ S) (hr : r < L) (size : L ≤ S) (a d : Nat) :
    phase S L r ((a+d)%S) = (phase S L r a + d)%L := by
  unfold phase
  rw [show (a+d)%S+S-r = (a+d)%S+(S-r) by omega, Nat.mod_add_mod,
    show a+d+(S-r) = a+S-r+d by omega,Nat.mod_mod_of_dvd _ tiles,
    Nat.mod_mod_of_dvd _ tiles,Nat.mod_add_mod]

-- A forward step cannot return to the initial segment when d+L ≤ S.
theorem forward (pos : 0 < L) (tiles : L ∣ S) (hr : r < L)
    (a d : Nat) (short : d + L ≤ S) :
    owner S L r a = owner S L r ((a+d)%S) ↔ phase S L r a + d < L := by
  let z := (a+S-r)%S
  have hz : z < S := Nat.mod_lt _ (by omega)
  have eq : ((a+d)%S+S-r)%S = (z+d)%S := by
    unfold z
    rw [show (a+d)%S+S-r = (a+d)%S+(S-r) by omega,Nat.mod_add_mod,
        Nat.mod_add_mod,show a+d+(S-r) = a+S-r+d by omega]
  unfold owner phase
  rw [eq]
  change z/L = (z+d)%S/L ↔ z%L + d < L
  constructor
  · intro h
    have f := Nat.div_add_mod ((z+d)%S) L
    have g := Nat.mod_lt ((z+d)%S) pos
    have := Nat.div_add_mod z L
    rw [← h] at f
    by_cases t : z+d < S
    · rw [Nat.mod_eq_of_lt t] at f g; omega
    · have e : (z+d)%S = z+d-S := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [e] at f
      have := Nat.mod_lt z pos
      omega
  · intro h
    have lt : z/L < S/L := (Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [Nat.div_mul_cancel tiles]; exact hz)
    have bound := Nat.mul_le_mul_left L lt
    rw [Nat.mul_succ,Nat.mul_div_cancel' tiles] at bound
    have := Nat.div_add_mod z L
    rw [Nat.mod_eq_of_lt (by omega : z+d < S),
        show z+d = z%L+d+L*(z/L) by omega,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt h,Nat.zero_add]

theorem backward (pos : 0 < L) (tiles : L ∣ S) (hr : r < L)
    (a d : Nat) (short : d + L ≤ S) :
    owner S L r ((a+d)%S) = owner S L r a ↔ d ≤ phase S L r ((a+d)%S) := by
  rw [eq_comm,forward pos tiles hr a d short,rotate tiles hr (by omega)]
  have h : phase S L r a < L := Nat.mod_lt _ pos
  have hi := Nat.mod_lt (phase S L r a+d) pos
  by_cases low : phase S L r a + d < L
  · rw [Nat.mod_eq_of_lt low]; omega
  by_cases dl : d < L
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  · omega

abbrev Span := Nat × Nat
def reach (S L x y : Nat) : Span :=
  let d := (y+S-x)%S
  if d ≤ S-d then (0,min L d) else (min L (S-d),0)

def fits (L p : Nat) (s : Span) := s.1 ≤ p ∧ p + s.2 < L

theorem local_iff (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S) (hr : r < L)
    (x y : Fin S) :
    owner S L r x = owner S L r y ↔ fits L (phase S L r x) (reach S L x y) := by
  let d := (y.val+S-x.val)%S
  have hd : d < S := Nat.mod_lt _ (by omega)
  have dest : (x.val+d)%S = y.val := by
    unfold d
    rw [Nat.add_mod_mod, show x.val+(y.val+S-x.val) = y.val+S by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt y.isLt]
  have h : phase S L r x < L := Nat.mod_lt _ pos
  unfold fits reach
  by_cases near : d ≤ S-d
  · have e := forward pos tiles hr x d (by omega)
    rw [dest] at e
    rw [if_pos near,e]
    omega
  · have rev : (y.val+(S-d))%S = x.val := by
      conv => lhs; arg 1; lhs; rw [← dest]
      rw [Nat.mod_add_mod,show x.val+d+(S-d) = x.val+S by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]
    have e := backward pos tiles hr y (S-d) (by omega)
    rw [rev] at e
    rw [if_neg near,e]
    omega

def span (L : Nat) (x : Fin S) : List (Fin S) → Span
  | [] => (0,0)
  | y::ys =>
    let t := span L x ys
    let b := reach S L x y
    (max t.1 b.1, max t.2 b.2)

def remote (L r : Nat) (x : Fin S) : List (Fin S) → Nat
  | [] => 0
  | y::ys => max (hit S L r x y) (remote L r x ys)

theorem bounds (L : Nat) (x : Fin S) (ys : List (Fin S)) :
    (span L x ys).1 ≤ L ∧ (span L x ys).2 ≤ L := by
  induction ys with
  | nil => simp [span]
  | cons y ys ih =>
    simp only [span,reach]
    split <;> simp only <;> omega

theorem all_local (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S) (hr : r < L)
    (x : Fin S) (ys : List (Fin S)) :
    remote L r x ys = 0 ↔ fits L (phase S L r x) (span L x ys) := by
  have ph : phase S L r x < L := Nat.mod_lt _ pos
  induction ys with
  | nil => simp [remote,span,fits,ph]
  | cons y ys ih =>
    have edge : hit S L r x y = 0 ↔ fits L (phase S L r x) (reach S L x y) := by
      rw [← local_iff pos tiles two hr]
      simp [hit]
    simp only [remote,show ∀ a b : Nat, max a b = 0 ↔ a = 0 ∧ b = 0 by intros; omega,edge,ih]
    simp only [fits,span]
    omega

structure Group (S : Nat) where
  source : Fin S
  destinations : List (Fin S)

def compress (L : Nat) (g : Group S) : Nat × Nat :=
  let w := span L g.source g.destinations
  ((g.source.val+S-w.1)%S, min L (w.1+w.2))

def edge (L r : Nat) (g : Group S) :=
  let p := compress L g
  hit S L r p.1 ((p.1+p.2)%S)

theorem reduce (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S) (hr : r < L)
    (g : Group S) :
    remote L r g.source g.destinations = edge L r g := by
  let l := (span L g.source g.destinations).1
  let h := (span L g.source g.destinations).2
  let a := (g.source.val+S-l)%S
  have lo : l ≤ L := (bounds L g.source g.destinations).1
  have ha : phase S L r a < L := Nat.mod_lt _ pos
  have src : (a+l)%S = g.source.val := by
    unfold a
    rw [Nat.mod_add_mod,show g.source.val+S-l+l = g.source.val+S by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt g.source.isLt]
  have rel := rotate tiles hr (by omega) a l
  rw [src] at rel
  have small (ys : List (Fin S)) : remote L r g.source ys ≤ 1 := by
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih => rw [remote,hit]; split <;> omega
  have le := small g.destinations
  have iff0 := all_local pos tiles two hr g.source g.destinations
  change remote L r g.source g.destinations = 0 ↔
    l ≤ phase S L r g.source ∧ phase S L r g.source+h < L at iff0
  change _ = hit S L r a ((a+min L (l+h))%S)
  simp only [hit,forward pos tiles hr a (min L (l+h)) (by omega)]
  rw [rel] at iff0
  by_cases k : phase S L r a+l < L
  · rw [Nat.mod_eq_of_lt k] at iff0
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at iff0
    split <;> omega

def K (L r : Nat) : List (Group S) → Nat
  | [] => 0
  | g::gs => remote L r g.source g.destinations + K L r gs

def widths (L : Nat) : List (Group S) → Nat
  | [] => 0
  | g::gs => (compress L g).2 + widths L gs

theorem aggregate (pos : 0 < L) (tiles : L ∣ S) (two : L+L ≤ S)
    (gs : List (Group S)) :
    total (fun i => K L i gs) L = widths L gs := by
  have zero (n : Nat) : total (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih]
  induction gs with
  | nil => exact zero L
  | cons g gs ih =>
    let a := (compress L g).1
    let d := (compress L g).2
    let u := a%L+1
    have hd : d ≤ L := Nat.min_le_left _ _
    have hu : u ≤ L := Nat.mod_lt _ pos
    have sums (n : Nat) (hn : n ≤ L) :
        total (fun i => remote L i g.source g.destinations) n + total (flag u) n =
        total (flag (u+d)) n + total (flag (u+d-L)) n := by
      induction n with
      | zero => rfl
      | succ n ind =>
        have h : hit S L n a ((a+d)%S) + flag u n = flag (u+d) n + flag (u+d-L) n := by
          simpa only [Nat.min_eq_right hd] using
            (arc (a:=a) (d:=d) pos tiles hn (by omega))
        have e : remote L n g.source g.destinations = hit S L n a ((a+d)%S) :=
          reduce pos tiles two hn g
        have := ind (by omega)
        simp only [total]
        omega
    have sum := sums L (by omega)
    rw [flags,flags,flags] at sum
    simp only [K,plus,ih,widths]
    omega
end Fanout
end INV53
