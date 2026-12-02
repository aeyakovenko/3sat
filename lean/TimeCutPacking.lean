import Std

/-! Integer certificates and a rational packing bound for 18 positions.
The stored weights and pair masses are scaled by three. The general bound
allows any natural pair capacity, interpreted as a common denominator.
Contributed by TheTradoor (PR #1), audited and ported to `lean/` layout. -/
namespace TimeCutPacking

def packing : List (Nat × Nat × Nat × Nat) := [
  (0, 1, 2, 3),
  (0, 2, 4, 3),
  (2, 3, 4, 3),
  (3, 4, 5, 1),
  (0, 4, 8, 2),
  (4, 5, 6, 2),
  (0, 5, 10, 1),
  (5, 6, 7, 1),
  (4, 6, 8, 2),
  (6, 7, 8, 2),
  (5, 7, 9, 1),
  (7, 8, 9, 1),
  (6, 8, 10, 1),
  (0, 8, 16, 1),
  (16, 17, 18, 3),
  (14, 16, 18, 3),
  (14, 15, 16, 3),
  (13, 14, 15, 1),
  (10, 14, 18, 2),
  (12, 13, 14, 2),
  (8, 13, 18, 1),
  (11, 12, 13, 1),
  (10, 12, 14, 2),
  (10, 11, 12, 2),
  (9, 11, 13, 1),
  (9, 10, 11, 1),
  (8, 10, 12, 1),
  (2, 10, 18, 1),
  (8, 9, 10, 2),
  (0, 9, 18, 1)
]

def dual : List (Nat × Nat × Nat) := [
  (0, 1, 3),
  (0, 6, 1),
  (0, 9, 1),
  (1, 2, 3),
  (1, 3, 3),
  (2, 3, 3),
  (2, 5, 3),
  (2, 7, 2),
  (2, 10, 1),
  (3, 4, 3),
  (3, 6, 3),
  (4, 5, 3),
  (4, 7, 1),
  (4, 9, 1),
  (4, 10, 3),
  (5, 6, 3),
  (5, 7, 2),
  (5, 12, 5),
  (6, 7, 3),
  (6, 8, 1),
  (6, 9, 1),
  (6, 13, 2),
  (7, 8, 3),
  (7, 9, 1),
  (7, 10, 3),
  (7, 14, 2),
  (8, 9, 3),
  (8, 11, 2),
  (8, 13, 1),
  (8, 15, 1),
  (9, 10, 3),
  (9, 11, 1),
  (10, 11, 3),
  (10, 12, 2),
  (10, 14, 1),
  (10, 15, 2),
  (11, 12, 3),
  (11, 13, 1),
  (11, 14, 2),
  (11, 15, 1),
  (12, 13, 3),
  (12, 15, 3),
  (13, 14, 3),
  (14, 15, 3),
  (14, 16, 3),
  (15, 16, 3),
  (16, 17, 3)
]

def load (cuts : List (Nat × Nat × Nat × Nat)) (i j : Nat) : Nat :=
  (cuts.map fun (l, c, r, w) => if l ≤ i ∧ i < c ∧ c ≤ j ∧ j < r then w else 0).sum

def pairLoad (i j : Nat) : Nat := load packing i j

def score (cuts : List (Nat × Nat × Nat × Nat)) : Nat :=
  (cuts.map fun (l, c, r, w) => min (c - l) (r - c) * w).sum

def rectangleMass (l c r : Nat) : Nat :=
  (dual.map fun (i, j, w) => if l ≤ i ∧ i < c ∧ c ≤ j ∧ j < r then w else 0).sum

/-- Every primal rectangle consists of two adjacent nonempty intervals. -/
theorem packing_valid :
    packing.all (fun (l, c, r, _) => decide (l < c ∧ c < r ∧ r ≤ 18)) = true := by
  decide

/-- Every nonzero dual mass belongs to a valid ordered pair. -/
theorem dual_valid :
    dual.all (fun (i, j, _) => decide (i < j ∧ j < 18)) = true := by
  decide

/-- Dividing the primal weights by three gives congestion at most one. -/
theorem pair_load : ∀ i j : Fin 18, i < j → pairLoad i.val j.val ≤ 3 := by
  decide

/-- This checks all adjacent rectangles, including unequal interval lengths. -/
theorem rectangle_mass : ∀ l c r : Fin 19, l < c → c < r →
    3 * min (c.val - l.val) (r.val - c.val) ≤ rectangleMass l.val c.val r.val := by
  decide

/-- The feasible primal and dual certificates have the same scaled objective. -/
theorem objectives :
    (packing.map (fun (l, c, r, w) => min (c-l) (r-c) * w)).sum = 107 ∧
      (dual.map (fun (_, _, w) => w)).sum = 107 := by
  decide

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_mul (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map fun x => f x * k).sum = (xs.map f).sum * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

private theorem mul_sum (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  simpa only [Nat.mul_comm] using sum_mul xs f k

private theorem sum_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih.symm]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, sum_add, ih]

/-- Exchanging the finite rectangle and pair sums, with the stored dual masses. -/
private theorem weighted_mass (cuts : List (Nat × Nat × Nat × Nat)) :
    (cuts.map fun (l, c, r, w) => w * rectangleMass l c r).sum =
      (dual.map fun (i, j, mass) => mass * load cuts i j).sum := by
  simp only [rectangleMass, load, ← mul_sum]
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rcases p with ⟨i, j, mass⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro cut _
  rcases cut with ⟨l, c, r, w⟩
  by_cases h : l ≤ i ∧ i < c ∧ c ≤ j ∧ j < r
  · simp [h, Nat.mul_comm]
  · simp [h]

/-- A bound for any finite list of adjacent cuts with natural weights and
arbitrary pair capacity. For a positive common denominator `scale`, divide
the weights by `scale` to obtain the rational bound `score / scale ≤ 107 / 3`.
Repeated rectangles are allowed: their weights are added in each pair load. -/
theorem packing_bound (cuts : List (Nat × Nat × Nat × Nat)) (scale : Nat)
    (valid : ∀ l c r w, (l, c, r, w) ∈ cuts → l < c ∧ c < r ∧ r ≤ 18)
    (capacity : ∀ i j : Fin 18, i < j → load cuts i.val j.val ≤ scale) :
    3 * score cuts ≤ 107 * scale := by
  have cover : ∀ l c r w, (l, c, r, w) ∈ cuts →
      3 * min (c - l) (r - c) ≤ rectangleMass l c r := by
    intro l c r w hc
    obtain ⟨hlc, hcr, hr⟩ := valid l c r w hc
    exact rectangle_mass ⟨l, by omega⟩ ⟨c, by omega⟩ ⟨r, by omega⟩ hlc hcr
  have pair_capacity : ∀ p ∈ dual, load cuts p.1 p.2.1 ≤ scale := by
    intro ⟨i, j, mass⟩ hp
    have hv := (List.all_eq_true.mp dual_valid) (i, j, mass) hp
    have hv' : i < j ∧ j < 18 := of_decide_eq_true hv
    exact capacity ⟨i, by omega⟩ ⟨j, hv'.2⟩ hv'.1
  calc
    3 * score cuts =
        (cuts.map fun (l, c, r, w) => w * (3 * min (c - l) (r - c))).sum := by
      simp only [score, ← mul_sum, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ (cuts.map fun (l, c, r, w) => w * rectangleMass l c r).sum := by
      apply sum_le
      intro ⟨l, c, r, w⟩ hc
      exact Nat.mul_le_mul_left w (cover l c r w hc)
    _ = (dual.map fun (i, j, mass) => mass * load cuts i j).sum := weighted_mass cuts
    _ ≤ (dual.map fun (_, _, mass) => mass * scale).sum := by
      apply sum_le
      intro ⟨i, j, mass⟩ hp
      exact Nat.mul_le_mul_left mass (pair_capacity (i, j, mass) hp)
    _ = 107 * scale := by rw [sum_mul, objectives.2]

/-- The stored packing attains the bound with denominator three. -/
theorem packing_attains : 3 * score packing = 107 * 3 := by
  rw [score, objectives.1]

end TimeCutPacking
