/-!
INV-45A FIFO audit lemma. On one fixed (source, destination) channel, record
the sends in receive order. Exact accounting says this list is a permutation
of the actual sends. FIFO additionally says send timestamps are strictly
increasing in this list. Together they determine each receive's send,
independently of the payload type.
-/

namespace Inv45FifoLedger

/-- Uniqueness of a timestamp-sorted permutation, for records of any type. -/
theorem sorted_permutation_unique {α : Type} (stamp : α → Nat)
    {xs ys : List α} (perm : xs.Perm ys)
    (hx : xs.Pairwise (fun a b => stamp a < stamp b))
    (hy : ys.Pairwise (fun a b => stamp a < stamp b)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using perm
  | cons a as ih =>
      cases ys with
      | nil => simp at perm
      | cons b bs =>
          have hab : a = b := by
            by_cases h : a = b
            · exact h
            · have hm₁ := perm.mem_iff.mpr (List.mem_cons_self (a := b) (l := bs))
              have hm₂ := perm.mem_iff.mp (List.mem_cons_self (a := a) (l := as))
              have hb : b ∈ as :=
                (List.mem_cons.mp hm₁).resolve_left (fun e => h e.symm)
              have ha : a ∈ bs := (List.mem_cons.mp hm₂).resolve_left h
              exact False.elim (Nat.lt_asymm
                ((List.pairwise_cons.mp hx).1 b hb) ((List.pairwise_cons.mp hy).1 a ha))
          subst b
          exact congrArg (List.cons a)
            (ih perm.cons_inv (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2)

/-- Adjacent strict increases are enough for the entire channel projection.
    This is the property the receiver checks with one last-send entry per source. -/
def fifoAdjacent {α : Type} (stamp : α → Nat) : List α → Prop
  | a :: b :: rest => stamp a < stamp b ∧ fifoAdjacent stamp (b :: rest)
  | _ => True

theorem pairwise_of_fifoAdjacent {α : Type} (stamp : α → Nat) :
    ∀ xs : List α, fifoAdjacent stamp xs → xs.Pairwise (fun a b => stamp a < stamp b)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: rest, ⟨hab, hc⟩ => by
      have tail := pairwise_of_fifoAdjacent stamp (b :: rest) hc
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro c hm
      rcases List.mem_cons.mp hm with e | hm
      · simpa only [e] using hab
      · exact Nat.lt_trans hab ((List.pairwise_cons.mp tail).1 c hm)

/-- For one channel, accounting plus FIFO recovers exact send records
    (thus all payloads) in receive order, assuming strictly ordered true sends.
    Causality is a separate check: no send may land after its receive. -/
theorem fifo_recovers_sends {Payload : Type} (actual claimed : List (Nat × Payload))
    (accounting : actual.Perm claimed)
    (orderedSends : actual.Pairwise (fun a b => a.1 < b.1))
    (receiverCheck : fifoAdjacent Prod.fst claimed) :
    claimed = actual :=
  (sorted_permutation_unique Prod.fst accounting orderedSends
    (pairwise_of_fifoAdjacent Prod.fst claimed receiverCheck)).symm

/-- Both proposed receive pairings are strictly causal and account for the same
    sends; only one pairing is FIFO. A receiver overwriting r0 with each payload
    ends at 11 under the invalid pairing, not the true 22. -/
theorem two_send_obstruction :
    ([((0 : Nat), (11 : Nat)), (1, 22)] : List (Nat × Nat)).Perm [(1, 22), (0, 11)] ∧
    0 < (2 : Nat) ∧ 1 < (3 : Nat) ∧ 1 < (2 : Nat) ∧ 0 < (3 : Nat) ∧
    fifoAdjacent Prod.fst ([(0, 11), (1, 22)] : List (Nat × Nat)) ∧
    ¬ fifoAdjacent Prod.fst ([(1, 22), (0, 11)] : List (Nat × Nat)) ∧
    ([(1, 22), (0, 11)] : List (Nat × Nat)).getLast? = some (0, 11) ∧
    ([(0, 11), (1, 22)] : List (Nat × Nat)).getLast? = some (1, 22) := by
  refine ⟨List.Perm.swap _ _ _, ?_⟩
  simp [fifoAdjacent]

#print axioms fifo_recovers_sends
#print axioms two_send_obstruction

end Inv45FifoLedger
