import Order67G11LiveCount
import Order67G11CoreCover
import Order67G11LiveEight
import Order67G11ActiveFourContacts

/-! When none of a set of light vertices has a light neighbour, all
their eight incidences end at dense vertices. Each dense vertex has
at least four neighbours outside the set in its own critical core. -/
namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

noncomputable def five (G : SimpleGraph (Fin 67)) :=
  (live G univ).filter fun v => bareDegree G v = 5

theorem force (hd : ∀ z, G.degree z ≤ 13)
    (many : 4*(densePool G univ).card + poolExcess G < 8*(five G).card) :
    ∃ x ∈ five G, 2 ≤ (live G univ \ live G (univ.erase x)).card := by
  let A := five G
  let H := densePool G univ
  let T := live G univ
  let M := markedGraph (labelOriginal G)
  have sub : A ⊆ T := filter_subset _ _
  have light : A ⊆ lightPool G univ := by
    intro y hy
    obtain ⟨v,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨v,by have := hd y; omega⟩
  by_contra! bad
  have miss (x) (hx : x ∈ A) (y) (hy : y ∈ lightPool G univ) (xy : M.Adj x y) : False := by
    have p : x ∈ offers G univ 1 :=
      mem_filter.mpr ⟨sub hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,xy⟩⟩⟩
    exact (not_le_of_gt (bad x hx)) (offers_loss p)
  have lower (x) (hx : x ∈ A) : 8 ≤ insideMarked G H x := by
    refine (live_degree (sub hx)).trans (card_le_card ?_)
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,fun h => miss x hx y h b⟩,b⟩
  have upper (y) (hy : y ∈ H) :
      insideMarked G A y ≤ 4 + (G.degree y - bareDegree G y - 8) := by
    have vy : y ∈ T := (mem_sdiff.mp hy).1
    obtain ⟨Q,c,qsub,v⟩ := mem_live.mp vy
    have ind : Q.IsIndepSet A :=
      fun x hx z hz _ adj => miss x hx z (light hz) (c.sub adj)
    have big : 4 ≤ insideMarked G (T \ A) y := by
      refine (c.unselected_ge_four_of_indep v ind).trans (card_le_card ?_)
      intro z hz
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      have yz := (Q.mem_neighborFinset _ _).mp a
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨c.live qsub (active_of_adj yz),b⟩,c.sub yz⟩
    have le := insideMarked_mono G (subset_univ T) y
    rw [insideMarked_univ] at le
    have := insideMarked_sdiff G T sub y
    omega
  have count := (sum_le_sum lower).trans ((insideMarked_cross G A H).trans_le (sum_le_sum upper))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at count
  have more : (∑ y ∈ H, (G.degree y - bareDegree G y - 8)) ≤ poolExcess G :=
    sum_le_sum_of_subset (show H ⊆ T from sdiff_subset)
  change 4*H.card + poolExcess G < 8*A.card at many
  omega

#print axioms force
end Erdos151.Order67.G11.Frontier.Transfer.Fork
