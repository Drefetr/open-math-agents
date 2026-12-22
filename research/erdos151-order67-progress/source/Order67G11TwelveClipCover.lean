import Order67G11CoreCharge
import Order67G11TwelveClipBase

/-! A bound using a vertex cover of the marked link. An outsider
touching any covering vertex costs at most four. Everyone else can
contribute only through bare edges into the independent remainder. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {z v a : Fin 67} {L : Finset (Fin 67)}

noncomputable def outside (G : SimpleGraph (Fin 67)) (z a : Fin 67) :=
  ((outsiderSet G z).filter (G.Adj a)).card

private theorem charge (sub : L ⊆ G.neighborFinset z) (ind : G.IsIndepSet L)
    (v : Fin 67) :
    contactLambda2 G z v ≤ 2*bareContacts G L v +
      ∑ a ∈ G.neighborFinset z \ L, if G.Adj a v then 4 else 0 := by
  by_cases hit : ∃ a ∈ G.neighborFinset z \ L, G.Adj a v
  · obtain ⟨a,ha,e⟩ := hit
    have paid : 4 ≤ ∑ a ∈ G.neighborFinset z \ L, if G.Adj a v then 4 else 0 := by
      simpa only [if_pos e] using single_le_sum (s := G.neighborFinset z \ L)
        (f := fun a => if G.Adj a v then 4 else 0) (fun _ _ => Nat.zero_le _) ha
    exact (contactLambda2_le_four _ _).trans (paid.trans (Nat.le_add_left _ _))
  have inside (y) (h : G.Adj z y) (g : G.Adj v y) : y ∈ L :=
    Classical.byContradiction fun no => hit
      ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h,no⟩,g.symm⟩
  have eq : contactB G z v = bareContacts G L v := by
    apply congrArg Finset.card
    refine Subset.antisymm ?_ (filter_subset_filter _ sub)
    intro y hy
    obtain ⟨zy,vy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨inside y ((G.mem_neighborFinset _ _).mp zy) vy.1,vy⟩
  have zero : contactU G z v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨j,w,k,e⟩ := mem_filter.mp hy
    obtain ⟨zy,vy⟩ := (mem_filter.mp j).2
    obtain ⟨zw,vw⟩ := (mem_filter.mp k).2
    exact ind (inside y zy vy) (inside w zw vw) e.ne e
  have bound := contactLambda2_le (G := G) z v
  rw [eq,zero] at bound
  omega

theorem cover_price (sub : L ⊆ G.neighborFinset z) (ind : G.IsIndepSet L)
    (low : ∀ i ∈ L, bareDegree G i ≤ 5) :
    (∑ v ∈ outsiderSet G z, contactLambda2 G z v) ≤ 10 * L.card +
      4 * ∑ a ∈ G.neighborFinset z \ L, outside G z a := by
  have bound := sum_le_sum (s := outsiderSet G z) fun v _ => charge sub ind v
  rw [sum_add_distrib,← mul_sum,sum_bareContacts_comm,sum_comm (s := outsiderSet G z)] at bound
  have price (i) (hi : i ∈ L) : bareContacts G (outsiderSet G z) i ≤ 5 :=
    (card_le_card (filter_subset_filter (Bare G i) (subset_univ _))).trans (low i hi)
  have small := sum_le_sum price
  rw [sum_const,smul_eq_mul] at small
  refine bound.trans (Nat.add_le_add (by omega) ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  exact le_rfl

theorem outside_add (hz : G.Adj z a) (sub : L ⊆ G.neighborFinset z)
    (touch : ∀ v ∈ L, G.Adj a v) :
    outside G z a + L.card + 1 ≤ G.degree a := by
  let T := (outsiderSet G z).filter (G.Adj a)
  have dis : Disjoint L T :=
    (disjoint_out G z).mono sub (filter_subset _ _)
  have fresh : z ∉ L ∪ T := by
    intro mem
    rcases mem_union.mp mem with h|h
    · exact G.irrefl ((G.mem_neighborFinset _ _).mp (sub h))
    · exact (mem_filter.mp (mem_filter.mp h).1).2.1 rfl
  have incl : insert z (L ∪ T) ⊆ G.neighborFinset a := by
    intro y hy
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_insert.mp hy with rfl|h
    · exact hz.symm
    rcases mem_union.mp h with l|r
    · exact touch y l
    · exact (mem_filter.mp r).2
  have size := card_le_card incl
  rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,card_neighborFinset_eq_degree] at size
  change T.card + L.card + 1 ≤ G.degree a
  omega

#print axioms cover_price
end Erdos151.Order67.G11.PureAnchor.TwelveClip
