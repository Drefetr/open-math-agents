import Order67ThirteenHighTenMAtMostTwoNoSelectedRootPrivateRound4
/-! A pinned grade-eight mark has at most one other ordinary K-neighbor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_grade_nine_root_pinned_mark_contacts_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} {v z w : Fin 67}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10) (hvK : v ∉ K)
    (hv6 : spokes G H v = 6) (hKeep : 8 ≤ bareContacts G K v)
    (hKeepLow : 5 ≤ bareContacts G (K \ H) v)
    (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8) (hWidth : (K ∩ H).card = 5)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hzH : z ∈ H) (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w) :
    K.filter (G.Adj z) = insert w ((K \ H).filter (G.Adj z)) ∧
      ((K \ H).filter (G.Adj z)).card ≤ 1 := by
  have hwK := (mem_inter.mp hw).1
  have hwH := (mem_inter.mp hw).2
  obtain ⟨_,_,hOther⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hB hK hK10 hvK hKeep hKeepLow hwK hwH hw8 hWidth
  have hzK : z ∉ K := fun hz => hNoSel z (mem_inter.mpr ⟨hz,hzH⟩) hz7
  have hzv : z ≠ v := by intro he; subst z; omega
  have hContact : bareContacts G K z ≤ 2 := hOther z hzK hzv
  have hPure := thirteen_ten_seven_spoke_grade_eight_pure hG hNo14 hAlpha hLow hB hzH hz7 hz8
  have hHighCard : (H.filter (Bare G z)).card = 1 := by
    have hh := bare_grade_spoke_split (G := G) (H := H) z
    change bareDegree G z = spokes G H z + (H.filter (Bare G z)).card at hh
    omega
  have hwZ : w ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hwH,hzw⟩
  have hHighEq : H.filter (Bare G z) = {w} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hHighCard
    have he : w = a := by simpa [ha] using hwZ
    simpa [he] using ha
  let L := (K \ H).filter (G.Adj z)
  have hEq : K.filter (G.Adj z) = insert w L := by
    ext x
    constructor
    · intro hx
      have hxK := (mem_filter.mp hx).1
      have hzx := (mem_filter.mp hx).2
      by_cases hxH : x ∈ H
      · have hxZ : x ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hxH,hPure x hzx⟩
        have he : x = w := by simpa [hHighEq] using hxZ
        simp [he]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK,hxH⟩,hzx⟩)
    · intro hx
      rcases mem_insert.mp hx with rfl | hxL
      · exact mem_filter.mpr ⟨hwK,hzw.1⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxL).1).1,(mem_filter.mp hxL).2⟩
  have hBareEq : K.filter (G.Adj z) = K.filter (Bare G z) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,ha⟩; exact ⟨hx,hPure x ha⟩
    · rintro ⟨hx,hb⟩; exact ⟨hx,hb.1⟩
  have hOrd : (K.filter (G.Adj z)).card ≤ 2 := by
    rw [hBareEq]
    exact hContact
  have hwL : w ∉ L := fun hw' => (mem_sdiff.mp (mem_filter.mp hw').1).2 hwH
  rw [hEq,card_insert_of_notMem hwL] at hOrd
  refine ⟨hEq,?_⟩
  change L.card ≤ 1
  omega
#print axioms thirteen_ten_grade_nine_root_pinned_mark_contacts_round4
end
end Erdos151.Order67.ElevenHighThirteen
