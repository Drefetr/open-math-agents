import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowNineOldPairRound4
/-! The only private outsiders at the inserted mark are the two original lows. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K B : Finset (Fin 67)} {z : Fin 67}
open Classical in
theorem thirteen_ten_two_low_nine_mark_private_exact_round4
    (hAlpha : G.indepNum = 10) (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hBK : B ⊆ K) (hB2 : B.card = 2) (hzK : z ∉ K)
    (hBare : ∀ t ∈ B, Bare G z t) :
    let I := insert z (K \ B)
    (∀ r, OrdinaryPrivateAt G I z r ↔ r ∈ B) ∧
      (∀ J : Finset (Fin 67), G.IsIndepSet J →
        OrdinaryEnlargementStep G I J → z ∉ J → J = K) := by
  intro I
  have hKloc := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hzI : z ∈ I := mem_insert_self _ _
  have hBpriv (r : Fin 67) (hrB : r ∈ B) : OrdinaryPrivateAt G I z r := by
    have hrK := hBK hrB
    have hrI : r ∉ I := by
      intro hrI
      change r ∈ insert z (K \ B) at hrI
      rcases mem_insert.mp hrI with he | he
      · subst z; exact hzK hrK
      · exact (mem_sdiff.mp he).2 hrB
    refine ⟨hrI,(hBare r hrB).1.symm,?_⟩
    intro t htI htz hrt
    change t ∈ insert z (K \ B) at htI
    rcases mem_insert.mp htI with he | he
    · exact htz he
    · exact hK hrK (mem_sdiff.mp he).1 hrt.ne hrt
  have hOnly (r : Fin 67) (hr : OrdinaryPrivateAt G I z r) : r ∈ B := by
    by_contra hrB
    have hrK : r ∉ K := by
      intro hrK
      exact hr.1 (mem_insert_of_mem (mem_sdiff.mpr ⟨hrK,hrB⟩))
    obtain ⟨t,htK,hrt⟩ := hKloc.1 r hrK
    by_cases htB : t ∈ B
    · have hzt := hBare t htB
      exact hzt.2 ⟨r,hr.2.1,hrt⟩
    · have htI : t ∈ I := mem_insert_of_mem (mem_sdiff.mpr ⟨htK,htB⟩)
      have htz : t ≠ z := fun he => hzK (he ▸ htK)
      exact hr.2.2 t htI htz hrt
  refine ⟨fun r => ⟨hOnly r,hBpriv r⟩,?_⟩
  intro J hJ hStep hzJ
  have hLost : z ∈ I \ J := mem_sdiff.mpr ⟨hzI,hzJ⟩
  have hRet (t : Fin 67) (htI : t ∈ I) (htz : t ≠ z) : t ∈ J := by
    by_contra htJ
    have hSub : ({z,t} : Finset (Fin 67)) ⊆ I \ J := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hLost
      · exact mem_sdiff.mpr ⟨htI,htJ⟩
    have hh := card_le_card hSub
    have hcard : ({z,t} : Finset (Fin 67)).card = 2 := by simp [Ne.symm htz]
    rw [hcard] at hh
    have hLoss := hStep.lost
    omega
  have hJsub : J ⊆ K := by
    intro r hrJ
    by_contra hrK
    have hrI : r ∉ I := by
      intro hrI
      change r ∈ insert z (K \ B) at hrI
      rcases mem_insert.mp hrI with he | he
      · subst r; exact hzJ hrJ
      · exact hrK (mem_sdiff.mp he).1
    have hrNew : r ∈ J \ I := mem_sdiff.mpr ⟨hrJ,hrI⟩
    have hrz := hStep.replacement_adj z hLost r hrNew
    have hrPriv : OrdinaryPrivateAt G I z r := by
      refine ⟨hrI,hrz,?_⟩
      intro t htI htz hrt
      have htJ := hRet t htI htz
      have hrtNe : r ≠ t := fun he => hrI (he ▸ htI)
      exact hJ hrJ htJ hrtNe hrt
    exact hrK (hBK (hOnly r hrPriv))
  have hzNot : z ∉ K \ B := fun h => hzK (mem_sdiff.mp h).1
  have hI9 : I.card = 9 := by
    change (insert z (K \ B)).card = 9
    rw [card_insert_of_notMem hzNot,card_sdiff_of_subset hBK,hK10,hB2]
  have hJ10 : J.card = 10 := by have hh := hStep.size; omega
  exact eq_of_subset_of_card_le hJsub (by omega)
#print axioms thirteen_ten_two_low_nine_mark_private_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
