import Order67ThirteenHighTenEightNeighbourTwoContactLows

/-! The five nonbare lows at a grade-seven two-contact high all have degree two in that set. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary nonbare_ord_no_triangle)
open scoped Classical

private theorem degree_in_five {G : SimpleGraph (Fin 67)} {W : Finset (Fin 67)}
    (h5 : W.card = 5) (ht : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (ha : ∀ I ⊆ W, G.IsIndepSet I → I.card≤2) {v : Fin 67} (hv : v∈W) :
    (W.filter (G.Adj v)).card=2 := by
  let N := W.filter (G.Adj v)
  let D := (W.erase v).filter (fun z => ¬G.Adj v z)
  have hn (z : Fin 67) (hz : z∈N) : z∈W ∧ G.Adj v z := mem_filter.mp hz
  have hd (z : Fin 67) (hz : z∈D) : z≠v ∧ z∈W ∧ ¬G.Adj v z := by
    obtain ⟨he,h⟩ := mem_filter.mp hz
    exact ⟨(mem_erase.mp he).1,(mem_erase.mp he).2,h⟩
  have hsub {x y : Fin 67} (hx : x∈W) (hy : y∈W) : ({v,x,y} : Finset _) ⊆ W := by
    simp [insert_subset_iff,hv,hx,hy]
  have hNi : G.IsIndepSet N := by
    intro x hx y hy _ hxy
    exact ht (coe_subset.mpr (hsub (hn x hx).1 (hn y hy).1))
      (is3Clique_iff.mpr ⟨v,x,y,(hn x hx).2,(hn y hy).2,hxy,rfl⟩)
  have hN := ha N (filter_subset _ _) hNi
  have hC : G.IsClique (D : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hxy
    obtain ⟨hxv,hxW,hvx⟩ := hd x hx
    obtain ⟨hyv,hyW,hvy⟩ := hd y hy
    have tri : Gᶜ.IsNClique 3 ({v,x,y} : Finset _) := is3Clique_iff.mpr
      ⟨v,x,y,(G.compl_adj _ _).mpr ⟨hxv.symm,hvx⟩,(G.compl_adj _ _).mpr ⟨hyv.symm,hvy⟩,
       (G.compl_adj _ _).mpr ⟨hne,hxy⟩,rfl⟩
    have hI : G.IsIndepSet ({v,x,y} : Finset _) := by simpa only [isClique_compl] using tri.1
    have hsmall := ha _ (hsub hxW hyW) hI
    rw [tri.2] at hsmall
    omega
  have hD : D.card≤2 := by
    by_contra! hh
    obtain ⟨T,hTD,h3⟩ := exists_subset_card_eq (show 3≤D.card by omega)
    exact ht (coe_subset.mpr (fun z hz => (hd z (hTD hz)).2.1)) ⟨hC.subset hTD,h3⟩
  have heq : (W.erase v).filter (G.Adj v)=N := by
    ext z
    by_cases he : z=v
    · subst z; simp [N]
    · simp [N,he]
  have hpart := card_filter_add_card_filter_not (s:=W.erase v) (G.Adj v)
  rw [heq,card_erase_of_mem hv,h5] at hpart
  change N.card+D.card=5-1 at hpart
  change N.card=2
  omega

theorem rank_ten_original_two_contact_grade_seven_cycle_degrees {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y))=61 →
      ∀ y ∈ P, bareContacts G H y=2 → bareDegree G y=7 →
        let W := nonbareOrdinary G y ∩ lows H
        W.card=5 ∧ ∀ v ∈ W, (W.filter (G.Adj v)).card=2 := by
  intro H x hx hx8 P he hl y hy h2 h7 W
  have hs := rank_ten_original_top_score_two_contact_low_sets hG hc hn ha x hx hx8 he hl y hy h2
  rcases hs with ⟨_,_,h5,hI⟩ | ⟨h8,_,_,_⟩ | ⟨h9,_,_⟩
  · refine ⟨h5,fun v hv => degree_in_five h5 ?_ hI hv⟩
    intro T hTW hCl
    exact nonbare_ord_no_triangle hG y (hTW.trans (coe_subset.mpr inter_subset_left)) hCl
  · omega
  · omega

#print axioms rank_ten_original_two_contact_grade_seven_cycle_degrees
end Erdos151.Order67.RankTenJoint
