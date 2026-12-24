/- Finite fanout accounting on a ring. Width two, source zero.
   Each list is a different value version, all its targets are distinct.
   Capacity counts target addresses, not banks, bits or time steps. -/
set_option autoImplicit false
namespace INV53.Capped

abbrev Groups := List (List Nat)
def owner (s r y : Nat) := (y + s - r) % s / 2
def far (s r y : Nat) := decide (owner s r y ≠ owner s r 0)
def count (s r : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if far s r y then count s r ys + 1 else count s r ys

theorem count_eq (s r : Nat) (g : List Nat) :
    count s r g = (g.filter (far s r)).length := by
  induction g with
  | nil => rfl
  | cons y ys ih => cases e : far s r y <;> simp [count,e,ih]
def packets (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => n/b + 1
def price (s b r : Nat) : Groups → Nat
  | [] => 0
  | g::gs => packets b (count s r g) + price s b r gs
def gap (s b : Nat) (gs : Groups) : Int :=
  (price s b 0 gs : Int) - price s b 1 gs
def Valid (s : Nat) (gs : Groups) : Prop :=
  ∀ g ∈ gs, g.Nodup ∧ ∀ y ∈ g, 0 < y ∧ y < s

theorem packet_spec {b n : Nat} (hb : 0 < b) (k : Nat) :
    packets b n ≤ k ↔ n ≤ k*b := by
  cases n with
  | zero => simp [packets]
  | succ n =>
    exact Nat.div_lt_iff_lt_mul hb

private theorem layouts {s y : Nat} (ev : 2 ∣ s) (hs : 4 ≤ s) (lo : 1 ≤ y) (hi : y < s) :
    (far s 0 y = true ↔ 2 ≤ y) ∧ (far s 1 y = true ↔ y+1 < s) := by
  obtain ⟨k,hk⟩ := ev
  simp only [far,decide_eq_true_eq,owner, Nat.sub_zero,Nat.add_mod_right,
    Nat.mod_eq_of_lt hi,Nat.zero_add,Nat.mod_self,
    show y+s-1=y-1+s by omega, Nat.mod_eq_of_lt (show y-1 < s by omega),
    Nat.mod_eq_of_lt (show s-1 < s by omega)]
  omega

def block (s n : Nat) (flip : Bool) :=
  (if flip then s-1 else 1) :: List.range' 2 n

private theorem good {n s : Nat} (h : n+3 ≤ s) (f : Bool) :
    Valid s [block s n f] := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst g
  unfold block
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_range'⟩
    intro e
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp e
    simp only [Nat.one_mul] at he
    split at he <;> omega
  · intro y hy
    rcases List.mem_cons.mp hy with e | e
    · split at e <;> omega
    · obtain ⟨i,hi,he⟩ := List.mem_range'.mp e
      simp only [Nat.one_mul] at he
      omega

private theorem counts {n s : Nat} (ev : 2 ∣ s) (h : n+3 ≤ s) (hs : 4 ≤ s) (f : Bool) :
    count s 0 (block s n f) = (if f then n+1 else n) ∧
    count s 1 (block s n f) = (if f then n else n+1) := by
  have keep (r : Nat) (hr : r ≤ 1) :
      (List.range' 2 n).filter (far s r) = List.range' 2 n := by
    apply List.filter_eq_self.mpr
    intro y hy
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp hy
    simp only [Nat.one_mul] at e
    have p := layouts ev (y:=y) hs (by omega) (by omega)
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> simp [p.1,p.2] <;> omega
  have a := layouts ev (y:=1) hs (by omega) (by omega)
  have d := layouts ev (y:=s-1) hs (by omega) (by omega)
  cases f <;> simp [block,count_eq,List.filter_cons,keep 0 (by decide),keep 1 (by decide),
    a.1,a.2,d.1,d.2,show 1+1<s by omega,show 2≤s-1 by omega,show ¬(s-1+1<s) by omega]

theorem gap_append (s b : Nat) (gs ts : Groups) :
    gap s b (gs++ts) = gap s b gs + gap s b ts := by
  have add (r : Nat) : price s b r (gs++ts) = price s b r gs + price s b r ts := by
    induction gs with
    | nil => simp [price]
    | cons g gs ih => simp [price,ih,Nat.add_assoc]
  unfold gap
  rw [add,add]
  omega

private theorem basic {s n : Nat} (ev : 2 ∣ s) (hn : 0 < n) (h : n+3 ≤ s) (f : Bool) :
    gap s n [block s n f] = (if f then 1 else -1) ∧
    ∀ b, n < b → gap s b [block s n f] = 0 := by
  have p := counts ev h (by omega) f
  have a (b : Nat) (hb : n ≤ b) : packets b n = 1 := by
    cases n with
    | zero => omega
    | succ k => rw [packets,Nat.div_eq_of_lt (by omega)]
  have succ (b : Nat) : packets b (n+1) = n/b + 1 := rfl
  constructor
  · cases f <;> simp [gap,price,p.1,p.2,a n (Nat.le_refl n),succ,Nat.div_self hn] <;> decide
  · intro b hb
    cases f <;> simp [gap,price,p.1,p.2,a b (by omega),succ,Nat.div_eq_of_lt hb]

private def At (s n : Nat) (z : Int) (gs : Groups) : Prop :=
  Valid s gs ∧ gap s n gs = z ∧ ∀ b, n < b → gap s b gs = 0

private theorem concat {s n : Nat} {x y : Int} {gs ts : Groups}
    (a : At s n x gs) (b : At s n y ts) : At s n (x+y) (gs++ts) := by
  refine ⟨?_,by rw [gap_append,a.2.1,b.2.1],?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (a.1 g) (b.1 g)
  · intro k hk
    rw [gap_append,a.2.2 k hk,b.2.2 k hk,Int.add_zero]

private theorem tune {s n : Nat} (ev : 2 ∣ s) (hn : 0 < n) (h : n+3 ≤ s) (z : Int) :
    ∃ gs, At s n z gs := by
  have rep (k : Nat) (f : Bool) :
      ∃ gs, At s n (if f then (k:Int) else -(k:Int)) gs := by
    induction k with
    | zero => exact ⟨[],by simp [At,Valid,gap,price]⟩
    | succ k ih =>
      obtain ⟨gs,u⟩ := ih
      have v : At s n (if f then 1 else -1) [block s n f] := ⟨good h f,basic ev hn h f⟩
      have step := concat u v
      have e : (if f then (k:Int) else -(k:Int)) + (if f then 1 else -1) =
          (if f then (↑(k+1) : Int) else -(↑(k+1) : Int)) := by
        cases f <;> simp <;> omega
      rw [e] at step
      exact ⟨_, step⟩
  cases z with
  | ofNat k => exact rep k true
  | negSucc k => exact rep (k+1) false

/-- A single list of valid versions realizes all specified signed gaps.
    In fact, every larger capacity is a tie. -/
theorem realize (s n : Nat) (ev : 2 ∣ s) (h : n+3 ≤ s) (target : Nat → Int) :
    ∃ gs, Valid s gs ∧ ∀ b, 0 < b →
      gap s b gs = if b ≤ n then target b else 0 := by
  induction n generalizing target with
  | zero => exact ⟨[],by simp [Valid],fun b hb => by simp [gap,price,show ¬ b ≤ 0 by omega]⟩
  | succ n ih =>
    obtain ⟨gs,hg,hit,later⟩ := tune (n:=n+1) ev (by omega) h (target (n+1))
    obtain ⟨ts,ht,rest⟩ := ih (by omega) (fun b => target b - gap s b gs)
    refine ⟨gs++ts,?_,?_⟩
    · intro g e
      exact (List.mem_append.mp e).elim (hg g) (ht g)
    · intro b hb
      rw [gap_append,rest b hb]
      by_cases small : b ≤ n
      · rw [if_pos small,if_pos (show b ≤ n+1 by omega)]
        omega
      · rw [if_neg small]
        by_cases mid : b = n+1
        · subst b
          simp [hit]
        · rw [if_neg (by omega), later b (by omega)]
          omega

def demo : Groups := [[1,2,3,4],[5,2,3],[1,2]]
theorem example_costs :
    [1,2,3,4].map (fun b => (price 6 b 0 demo, price 6 b 1 demo)) =
    [(7,8),(5,4),(3,4),(3,3)] := by decide
end INV53.Capped
