import Order67ThirteenHighTenJointShapeCaps
import Order67ThirteenHighTenPureNinePrivate

/-! The labelled private-fibre rejection for a putative pure (9,6) root. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def rejectPrivateNine (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (s : ShapeCaps) (i : Fin 13) : Bool :=
  decide ((univ.filter (F.Adj i)).card = 3 ∧
    (∀ j, s.hi j ≤ 9 ∧ (s.lo j ≤ 9 → 9 ≤ s.hi j → s.degree j 9 < 11)) ∧
    ∀ j, F.Adj i j → ¬ (s.lo j ≤ 8 ∧ 8 ≤ s.hi j ∧ 11 ≤ s.degree j 8))

theorem grade_le_eight_of_private_nine_check
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {s : ShapeCaps} (h : s.Valid G H e) (i : Fin 13) (hCheck : rejectPrivateNine F s i = true) :
    bareDegree G (e i) ≤ 8 := by
  obtain ⟨hThree,hCaps,hNoMate⟩ := of_decide_eq_true hCheck
  have hTop (y : Fin 67) (hy : y ∈ H) : bareDegree G y ≤ 9 := by
    rw [← hImage] at hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact (h.grades j).2.trans (hCaps j).1
  have hPure (y : Fin 67) (hy : y ∈ H) (hy9 : bareDegree G y = 9) : PureAt G y := by
    rw [← hImage] at hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    by_contra hp
    have hWitness : ∃ z, G.Adj (e j) z ∧ ¬ Bare G (e j) z := by
      simpa [PureAt] using hp
    obtain ⟨z,hz,hn⟩ := hWitness
    have hAdjCap := (nonbare_neighbor_impure_degree hz.symm (fun hb =>
      hn ⟨hb.1.symm,fun ⟨v,hv1,hv2⟩ => hb.2 ⟨v,hv2,hv1⟩⟩)).2
    have hD := h.degree j
    rw [purity,if_neg hp,Nat.sub_zero,hy9] at hD
    have hGd := h.grades j
    rw [hy9] at hGd
    have := (hCaps j).2 hGd.1 hGd.2
    omega
  have hiH : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  by_contra! hb
  have hb9 : bareDegree G (e i) = 9 := by have := hTop _ hiH; omega
  have hc : bareContacts G H (e i) = 3 := by rwa [labeled_contacts hAdj univ i,hImage] at hThree
  have hSum := (ManyHigh.bare_row_cut (G := G) (H := H) (e i)).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) (e i)).2,hc,hb9] at hSum
  have hs : spokes G H (e i) = 6 := by change 3 + spokes G H (e i) = 9 at hSum; omega
  obtain ⟨y,hy,hy8,hLarge⟩ := nine_six_requires_old_eight_with_adjusted_degree_eleven ctx hH hAlpha hTop hPure hiH hb9 hs
  obtain ⟨hyR,hyH⟩ := mem_inter.mp hy
  rw [← hImage] at hyH
  obtain ⟨j,_,rfl⟩ := mem_map.mp hyH
  have hRange := h.grades j
  have hD := h.degree j
  rw [hy8] at hRange hD
  exact hNoMate j ((hAdj i j).mpr (mem_filter.mp hyR).2) ⟨hRange.1,hRange.2,hLarge.trans hD⟩

#print axioms grade_le_eight_of_private_nine_check
end Erdos151.Order67.RankTenJoint
