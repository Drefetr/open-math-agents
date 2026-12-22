import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowNewSuccessorExtraEdgeRound4
/-! A maximum row selecting the two-low mark has an extra old-low crossing missing both centers. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K J B : Finset (Fin 67)} {v z : Fin 67}
open Classical in
theorem thirteen_ten_two_low_mark_selected_extra_crossing_round4
    (hAlpha : G.indepNum = 10) (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hBK : B ⊆ K) (hB2 : B.card = 2) (hzK : z ∉ K) (hzJ : z ∈ J)
    (hZB : ∀ b ∈ B, Bare G z b) (hVB : ∀ b ∈ B, Bare G v b) :
    B ⊆ K \ J ∧
    ∃ x ∈ (J \ K).erase z, ∃ b ∈ B, G.Adj x b ∧ ¬ G.Adj v x ∧ ¬ G.Adj z x := by
  have hBnoJ : B ⊆ K \ J := by
    intro b hb
    have hbJ : b ∉ J := fun hbJ => hJ hzJ hbJ (hZB b hb).1.ne (hZB b hb).1
    exact mem_sdiff.mpr ⟨hBK hb,hbJ⟩
  have hzJK : z ∈ J \ K := mem_sdiff.mpr ⟨hzJ,hzK⟩
  obtain ⟨x,hx,b,hb,hxb⟩ :=
    thirteen_ten_two_low_new_successor_extra_old_low_edge_round4 hAlpha hK hK10 hJ hJ10 hBnoJ hB2 hzJK
  have hvb := hVB b hb
  have hvx : ¬ G.Adj v x := fun hvx => hvb.2 ⟨x,hvx.symm,hxb⟩
  have hxJ := (mem_sdiff.mp (mem_erase.mp hx).2).1
  have hzx : ¬ G.Adj z x := fun hzx => hJ hzJ hxJ hzx.ne hzx
  exact ⟨hBnoJ,x,hx,b,hb,hxb,hvx,hzx⟩
#print axioms thirteen_ten_two_low_mark_selected_extra_crossing_round4
end
end Erdos151.Order67.ElevenHighThirteen
