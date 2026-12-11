import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowMarkSelectedCrossingRound4
/-! A nonbare extra crossing has a witness outside both independent rows and missing both centers. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K I : Finset (Fin 67)} {v z x b : Fin 67}
open Classical in
theorem thirteen_ten_two_low_crossing_nonbare_witness_round4
    (hK : G.IsIndepSet K) (hI : G.IsIndepSet I)
    (hbK : b ∈ K) (hxI : x ∈ I)
    (hvb : Bare G v b) (hzb : Bare G z b)
    (hxb : G.Adj x b) (hNotBare : ¬ Bare G x b) :
    ∃ c, G.Adj c x ∧ G.Adj c b ∧ ¬ G.Adj c v ∧ ¬ G.Adj c z ∧ c ∉ K ∧ c ∉ I := by
  have hWitness : ∃ c, G.Adj c x ∧ G.Adj c b := by
    by_contra hn
    exact hNotBare ⟨hxb,hn⟩
  obtain ⟨c,hcx,hcb⟩ := hWitness
  have hcv : ¬ G.Adj c v := fun hcv => hvb.2 ⟨c,hcv,hcb⟩
  have hcz : ¬ G.Adj c z := fun hcz => hzb.2 ⟨c,hcz,hcb⟩
  have hcK : c ∉ K := fun hcK => hK hcK hbK hcb.ne hcb
  have hcI : c ∉ I := fun hcI => hI hcI hxI hcx.ne hcx
  exact ⟨c,hcx,hcb,hcv,hcz,hcK,hcI⟩
#print axioms thirteen_ten_two_low_crossing_nonbare_witness_round4
end
end Erdos151.Order67.ElevenHighThirteen
