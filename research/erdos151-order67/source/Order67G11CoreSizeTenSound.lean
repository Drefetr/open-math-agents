import Order67G11CoreSizeTenOrient
import Order67G11CoreSizeTenPerm

/-! Semantic soundness of all four kinds of leaves. -/
namespace Erdos151.Order67.G11Core.Ten
open Finset SimpleGraph RootedColoring
open scoped Classical
variable {A : SimpleGraph V} {y n : Nat}

private theorem count_le (p : V → Bool) (S : Finset V) (h : ∀ i, p i = true → i ∈ S) :
    ((List.finRange 10).filter p).length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter p)]
  exact card_le_card fun i hi => h i (List.mem_filter.mp (List.mem_toFinset.mp hi)).2

private theorem checked_obstruction (yes : Records y A.Adj)
    (no : Records n (fun i j => ¬ A.Adj i j)) (ok : blocked y n = true) : Obstruction A := by
  have lower (i : V) : degreeAt y i ≤ A.degree i := by
    rw [← card_neighborFinset_eq_degree]
    exact count_le _ _ fun j hj => (A.mem_neighborFinset _ _).mpr (yes.pair_at hj)
  have like_peer (i j : V) (h : like y n i j = true) : Peer A i j := by
    simp only [like,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    refine ⟨h.1.1,no.pair_at h.1.2,h.2.trans (count_le _ _ ?_)⟩
    intro k hk
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hk
    exact mem_inter.mpr ⟨(A.mem_neighborFinset _ _).mpr (yes.pair_at l),
      (A.mem_neighborFinset _ _).mpr (yes.pair_at r)⟩
  obtain ⟨first,total⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro i j ne
    have a := List.all_eq_true.mp first i (List.mem_finRange _)
    have b := of_decide_eq_true (List.all_eq_true.mp a j (List.mem_finRange _))
    exact (b.resolve_left ne).imp (fun e => e.trans (lower _)) (fun e => e.trans (lower _))
  · have h := of_decide_eq_true total
    rw [← List.sum_toFinset _ (List.nodup_finRange 10),List.toFinset_finRange] at h
    apply h.trans
    apply sum_le_sum
    intro i _
    apply Nat.add_le_add (lower i)
    split
    · rename_i extra
      have property : A.degree i = 0 ∨ 2 ≤ (univ.filter (Peer A i)).card := by
        rcases Bool.or_eq_true_iff.mp extra with zero | more
        · left
          rw [← card_neighborFinset_eq_degree,card_eq_zero]
          apply eq_empty_of_forall_notMem
          intro j hj
          exact no.pair_at (List.all_eq_true.mp zero j (List.mem_finRange _))
            ((A.mem_neighborFinset _ _).mp hj)
        · exact Or.inr ((of_decide_eq_true more).trans (count_le _ _ fun j hj =>
            mem_filter.mpr ⟨mem_univ _,like_peer i j hj⟩))
      rw [bonus,if_pos property]
    · exact Nat.zero_le _

private theorem solve (h4 : A.CliqueFree 4) (best : Maximal A) (t : Plan)
    (yes : Records y A.Adj) (no : Records n (fun i j => ¬ A.Adj i j)) (ok : valid y n t = true) :
    (∃ w, Valid A w) ∨ Obstruction A := by
  induction t generalizing y n with
  | fork i j a b ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases h : A.Adj i j
    · exact ih (yes.put_pair h h.symm) no ok.1
    · exact ik yes (no.put_pair h (fun q => h q.symm)) ok.2
  | leaf w => exact Or.inl ⟨w,orient_sound yes no ok⟩
  | reject w => exact (not_greater best yes no (w:=w) ok).elim
  | four i j k l =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
    exact False.elim (no_adj_on_common_pair h4 (yes.pair_at a) (yes.pair_at b)
      (yes.pair_at d) (yes.pair_at c) (yes.pair_at e) (yes.pair_at f))
  | exception => exact Or.inr (checked_obstruction yes no ok)

theorem canonical_sound (t : Plan) (ok : valid initial loops t = true) (h4 : A.CliqueFree 4)
    (best : Maximal A) (a : A.Adj 9 8) (b : A.Adj 9 7) (c : A.Adj 8 7) :
    (∃ w, Valid A w) ∨ Obstruction A :=
  solve h4 best t (initial_records a b c) (loops_records A) ok

#print axioms canonical_sound
end Erdos151.Order67.G11Core.Ten
