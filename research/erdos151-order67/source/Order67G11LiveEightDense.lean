import Order67G11LiveEightBase

/-! At each vertex of internal degree eight, all neighbours in any
witnessing core are retained. Two of them have internal degree at least nine. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R S : Finset (Fin n)}
namespace LiveEight

noncomputable def heavy (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  (live G R).filter fun x => 9 ≤ insideMarked G (live G R) x

theorem heavy_sub (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    heavy G R ⊆ densePool G univ := by
  intro x hx
  obtain ⟨lx,d⟩ := mem_filter.mp hx
  have le := d.trans (insideMarked_mono G (subset_univ _) x)
  rw [insideMarked_univ] at le
  exact (mem_dense G univ).mpr ⟨live_mono G (subset_univ _) lx,le⟩

theorem two_internal (clean : ∀ Q, Critical G Q → Six.NoDiamond Q)
    {x} (lx : x ∈ live G R) (out : x ∉ heavy G R) :
    2 ≤ insideMarked G (heavy G R) x := by
  obtain ⟨Q,crit,sub,ax⟩ := mem_live.mp lx
  have le := crit.degree_inside (crit.live sub)
  have small : ¬ 9 ≤ insideMarked G (live G R) x := fun d => out (mem_filter.mpr ⟨lx,d⟩)
  have eq : Q.degree x = 8 := le_antisymm ((le x).trans (by omega)) (crit.positive x ax)
  have two := (Six.light_bound crit (clean _ crit) eq).1
  refine two.trans (card_le_card ?_)
  intro y hy
  obtain ⟨a,d⟩ := mem_filter.mp hy
  have xy := (Q.mem_neighborFinset _ _).mp a
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨crit.live sub (active_of_adj xy),d.trans (le y)⟩,crit.sub xy⟩

theorem internal_bound (clean : ∀ Q, Critical G Q → Six.NoDiamond Q) (R : Finset (Fin n)) :
    2 * (live G R).card + (∑ x ∈ heavy G R, insideMarked G (heavy G R) x) ≤
      10 * (heavy G R).card + liveExcess G R := by
  let L := live G R
  let H := heavy G R
  have sub : H ⊆ L := filter_subset _ _
  have lower : ∑ x ∈ L \ H, 2 ≤ ∑ x ∈ L \ H, insideMarked G H x := by
    exact sum_le_sum fun x hx => two_internal clean (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at lower
  have bound : (∑ x ∈ H, insideMarked G L x) ≤ 8 * H.card + liveExcess G R := by
    have eq : ∑ x ∈ H, insideMarked G L x = ∑ x ∈ H, (8 + (insideMarked G L x - 8)) :=
      sum_congr rfl fun x hx => (Nat.add_sub_of_le (live_degree (sub hx))).symm
    rw [eq,sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    exact Nat.add_le_add_left (sum_le_sum_of_subset sub) _
  rw [insideMarked_cross,←sum_sdiff sub] at bound
  change 2 * L.card + (∑ x ∈ H, insideMarked G H x) ≤ 10 * H.card + liveExcess G R
  have := card_le_card sub
  omega

theorem dense (clean : ∀ Q, Critical G Q → Six.NoDiamond Q) (R : Finset (Fin n)) :
    2 * (live G R).card ≤ 10 * (densePool G univ).card + liveExcess G R := by
  have := internal_bound clean R
  have := card_le_card (heavy_sub G R)
  omega

#print axioms dense
end LiveEight
end Erdos151.Order67.G11Core
