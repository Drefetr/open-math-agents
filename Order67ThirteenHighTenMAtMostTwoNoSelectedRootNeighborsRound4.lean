import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
import Order67ThirteenHighTenNineSixPurity
/-! A genuine nine-six root has no high neighbors outside its maximum row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_grade_nine_root_high_neighbors_selected_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} {v w : Fin 67}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hvK : v ∉ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hKeep : 8 ≤ bareContacts G K v) (hKeepLow : 5 ≤ bareContacts G (K \ H) v)
    (hwK : w ∈ K) (hwH : w ∈ H) (hw8 : bareDegree G w = 8)
    (hWidth : (K ∩ H).card = 5) :
    (∀ x ∈ H, G.Adj v x → x ∈ K) ∧
    (∃! x, x ∉ H ∧ x ∉ K ∧ Bare G v x) := by
  obtain ⟨hLowRow,hHighContact,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hB hK hK10 hvK hKeep hKeepLow hwK hwH hw8 hWidth
  have hPure := thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hB hv9 hv6
  let P := H.filter (Bare G v)
  let Q := (K ∩ H).filter (Bare G v)
  have hP3 : P.card = 3 := by
    have hh := bare_grade_spoke_split (G := G) (H := H) v
    change bareDegree G v = spokes G H v + P.card at hh
    omega
  have hQ3 : Q.card = 3 := hHighContact
  have hQsub : Q ⊆ P := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  have hPQ : P = Q := (eq_of_subset_of_card_le hQsub (by omega)).symm
  have hSelected (x : Fin 67) (hxH : x ∈ H) (hvx : G.Adj v x) : x ∈ K := by
    have hxP : x ∈ P := mem_filter.mpr ⟨hxH,hPure x hvx⟩
    rw [hPQ] at hxP
    exact (mem_inter.mp (mem_filter.mp hxP).1).1
  let L := (univ \ H).filter (Bare G v)
  let R := L \ (K \ H)
  have hL6 : L.card = 6 := by
    change L.card = 6 at hv6
    exact hv6
  have hKlow5 : (K \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter K H
    omega
  have hKlowSub : K \ H ⊆ L := by
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,(hLowRow x hx).2⟩
  have hR1 : R.card = 1 := by
    have hh := card_sdiff_add_card_inter L (K \ H)
    rw [inter_eq_right.mpr hKlowSub,hL6,hKlow5] at hh
    change R.card + 5 = 6 at hh
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp hR1
  have hRiff (x : Fin 67) : x ∈ R ↔ x ∉ H ∧ x ∉ K ∧ Bare G v x := by
    simp only [R,L,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  refine ⟨hSelected,?_⟩
  have haR : a ∈ R := by rw [ha]; simp
  refine ⟨a,(hRiff a).mp haR,?_⟩
  intro x hx
  have hxR := (hRiff x).mpr hx
  simpa [ha] using hxR
#print axioms thirteen_ten_grade_nine_root_high_neighbors_selected_round4
end
end Erdos151.Order67.ElevenHighThirteen
