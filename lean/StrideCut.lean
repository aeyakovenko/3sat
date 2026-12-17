/- INV-52. A single fixed cyclic address trace. No imports or model of a SAT solver. -/
set_option autoImplicit false
namespace StrideCut

def segment (S L r a : Nat) : Nat := (a + S - r) % S / L

-- Across all shifts, a clockwise unit step can cross only at its arrival residue.
theorem boundary {S L r : Nat} (pos : 0 < L) (size : L ≤ S) (tiles : L ∣ S)
    (shift : r < L) (a : Nat)
    (cross : segment S L r a ≠ segment S L r ((a + 1) % S)) :
    (a + 1) % L = r := by
  let z := (a + S - r) % S
  have small : z < S := Nat.mod_lt _ (by omega)
  have next : segment S L r ((a + 1) % S) = (z + 1) % S / L := by
    unfold segment z
    rw [show (a+1)%S + S - r = (a+1)%S + (S-r) by omega,
        Nat.mod_add_mod, Nat.mod_add_mod,
        show a + 1 + (S-r) = a + S - r + 1 by omega]
  have hit : L ∣ z+1 := by
    by_cases e : z+1 = S
    · rwa [e]
    · apply Decidable.byContradiction
      intro h
      apply cross
      rw [next, Nat.mod_eq_of_lt (by omega : z+1 < S), Nat.succ_div, if_neg h]
      rfl
  have eq : (a + S - r + 1) % L = 0 := by
    have h := Nat.mod_eq_zero_of_dvd hit
    unfold z at h
    rw [← Nat.mod_mod_of_dvd _ tiles] at h
    rw [Nat.mod_add_mod, Nat.mod_mod_of_dvd _ tiles] at h
    exact h
  have e : (a + 1 + S) % L = r := by
    rw [show a+1+S = a+S-r+1+r by omega, Nat.add_mod, eq, Nat.zero_add,
        Nat.mod_eq_of_lt shift, Nat.mod_eq_of_lt shift]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd tiles, Nat.add_zero, Nat.mod_mod] at e
  exact e

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumBelow f k + f k

theorem point (k n : Nat) : sumBelow (fun r => if k = r then 1 else 0) n =
    if k < n then 1 else 0 := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, ih]; split <;> split <;> split <;> omega

theorem addBound (f g h : Nat → Nat) (n : Nat)
    (bound : ∀ r, r < n → f r ≤ g r + h r) :
    sumBelow f n ≤ sumBelow g n + sumBelow h n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    have b := bound n (by omega)
    have ih' := ih (fun r hr => bound r (by omega))
    simp only [sumBelow]
    omega

-- Each element is the departure address of a +1 step. It is fixed before r is chosen.
def cuts (S L r : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (if segment S L r a = segment S L r ((a+1)%S) then 0 else 1)
      + cuts S L r xs

theorem total {S L : Nat} (pos : 0 < L) (size : L ≤ S) (tiles : L ∣ S)
    (xs : List Nat) : sumBelow (fun r => cuts S L r xs) L ≤ xs.length := by
  induction xs with
  | nil =>
    change sumBelow (fun _ => 0) L ≤ 0
    suffices ∀ n, sumBelow (fun _ => 0) n = 0 by rw [this]; exact Nat.le_refl 0
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sumBelow, ih]
  | cons a xs ih =>
    apply Nat.le_trans (addBound _ (fun r => if (a+1)%L = r then 1 else 0)
      (fun r => cuts S L r xs) L ?_) ?_
    · intro r hr
      dsimp only
      rw [cuts]
      split
      · omega
      · next ne => rw [if_pos (boundary pos size tiles hr a ne)]; exact Nat.le_refl _
    · rw [point, if_pos (Nat.mod_lt _ pos), List.length_cons]
      omega

theorem choose {S L : Nat} (pos : 0 < L) (size : L ≤ S) (tiles : L ∣ S)
    (xs : List Nat) (J : Nat) (other : Nat → Nat) (budget : ∀ r, r < L → other r ≤ J) :
    ∃ r, r < L ∧ L * (cuts S L r xs + other r) ≤ xs.length + L * J := by
  suffices ∃ r, r < L ∧ cuts S L r xs ≤ xs.length / L by
    obtain ⟨r, hr, b⟩ := this
    refine ⟨r, hr, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.mul_div_le _ _))
      (Nat.mul_le_mul_left _ (budget r hr))
  apply Classical.byContradiction
  intro no
  have lower (n : Nat) (hn : n ≤ L) :
      n * (xs.length / L + 1) ≤ sumBelow (fun r => cuts S L r xs) n := by
    induction n with
    | zero => simp [sumBelow]
    | succ n ih =>
      have h : xs.length / L < cuts S L n xs :=
        Nat.lt_of_not_ge (fun le => no ⟨n, hn, le⟩)
      rw [Nat.succ_mul, sumBelow]
      exact Nat.add_le_add (ih (by omega)) h
  have bad := Nat.le_trans (lower L (Nat.le_refl _)) (total pos size tiles xs)
  rw [Nat.mul_add, Nat.mul_one] at bad
  have rem := Nat.mod_lt xs.length pos
  have div := Nat.mod_add_div xs.length L
  omega
end StrideCut
