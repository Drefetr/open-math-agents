import Order67G11FrontierInsert
import Order67G11DoublePrice

/-! At a fixed heavy endpoint, three mutually nonadjacent missed
vertices would extend its set of bare neighbours past thirteen.
At degree twelve a nonadjacent pair is enough. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph G12 PureAnchor
open scoped Classical

theorem bad_cap (G : SimpleGraph (Fin 67)) (_h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (z : Fin 67) :
    (univ.filter (fun x => bad G x z)).card ≤ debitLimit (bareDegree G z) := by
  let R := univ.filter (fun x => bad G x z)
  let T := univ.filter (Bare G z)
  have free : TriangleFree G R := by
    rintro a ha b _ c _ ⟨ab,ac,bc⟩
    have h := (mem_filter.mp ha).2.1
    exact (spoke h ((G.mem_neighborFinset _ _).mpr ab)).2 ⟨c,ac.symm,bc.symm⟩
  have ind : G.IsIndepSet T := by
    intro i hi j hj _ e
    exact (mem_filter.mp hi).2.2 ⟨j,(mem_filter.mp hj).2.1.symm,e.symm⟩
  have bound {U : Finset (Fin 67)} (sub : U ⊆ R) (iu : G.IsIndepSet U) :
      bareDegree G z + U.card ≤ 13 := by
    have dis : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro u ht hu
      have out := (mem_filter.mp (sub hu)).2.2.2.1
      exact (mem_filter.mp out).2.2 (mem_filter.mp ht).2.1.symm
    have safe := safe_union_of_independent ind iu
      (fun y hy u hu e => (mem_filter.mp (sub hu)).2.2.2.2.2 ⟨y,e.1.symm,(mem_filter.mp hy).2.1⟩)
    have := cap _ safe
    rw [card_union_of_disjoint dis] at this
    exact this
  change R.card ≤ _
  by_cases pos : R.Nonempty
  · obtain ⟨v,hv⟩ := pos
    have hi := bad_heavy (mem_filter.mp hv).2
    have lo := bound (singleton_subset_iff.mpr hv) (by simp [IsIndepSet])
    rw [card_singleton] at lo
    unfold debitLimit
    by_cases e : bareDegree G z = 11
    · rw [if_pos e]
      by_contra! big
      obtain ⟨U,sub,indU,three⟩ := Ten.free_triple free big
      have := bound sub indU
      omega
    rw [if_neg e,if_pos (show bareDegree G z = 12 by omega)]
    by_contra! big
    obtain ⟨a,ha,b,hb,ne,no⟩ := Small.nonedge free big
    have lim := bound (insert_subset ha (singleton_subset_iff.mpr hb))
      (Small.pair_independent no)
    rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩] at lim
    omega
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
  exact Nat.zero_le _

#print axioms bad_cap
end Erdos151.Order67.G11.Frontier
