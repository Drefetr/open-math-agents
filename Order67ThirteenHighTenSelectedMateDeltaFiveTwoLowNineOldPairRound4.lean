import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkTwoLowNineRowRound4
/-! The two removed old lows are a nonadjacent private pair at the inserted mark. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K B : Finset (Fin 67)} {z : Fin 67}
open Classical in
theorem thirteen_ten_two_low_nine_row_old_pair_round4
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hBK : B ⊆ K) (hB2 : B.card = 2) (hzK : z ∉ K)
    (hBare : ∀ t ∈ B, Bare G z t) :
    let I := insert z (K \ B)
    ¬ OrdinaryLocal G I ∧ OrdinaryEnlargementStep G I K := by
  intro I
  obtain ⟨b,c,hbc,hB⟩ := card_eq_two.mp hB2
  have hbB : b ∈ B := by rw [hB]; simp
  have hcB : c ∈ B := by rw [hB]; simp
  have hbK := hBK hbB
  have hcK := hBK hcB
  have hbI : b ∉ I := by
    intro hbI
    change b ∈ insert z (K \ B) at hbI
    rcases mem_insert.mp hbI with he | he
    · subst z; exact hzK hbK
    · exact (mem_sdiff.mp he).2 hbB
  have hcI : c ∉ I := by
    intro hcI
    change c ∈ insert z (K \ B) at hcI
    rcases mem_insert.mp hcI with he | he
    · subst z; exact hzK hcK
    · exact (mem_sdiff.mp he).2 hcB
  have hzI : z ∈ I := mem_insert_self _ _
  have hPriv (t : Fin 67) (htB : t ∈ B) (htI : t ∉ I) : OrdinaryPrivateAt G I z t := by
    refine ⟨htI,(hBare t htB).1.symm,?_⟩
    intro s hsI hsz hts
    change s ∈ insert z (K \ B) at hsI
    rcases mem_insert.mp hsI with he | he
    · exact hsz he
    · exact hK (hBK htB) (mem_sdiff.mp he).1 hts.ne hts
  have hbPriv := hPriv b hbB hbI
  have hcPriv := hPriv c hcB hcI
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLoc
    have hh := hLoc.2 z hzI b c hbPriv hcPriv hbc
    exact hK hbK hcK hbc hh
  have hzNot : z ∉ K \ B := fun h => hzK (mem_sdiff.mp h).1
  have hI9 : I.card = 9 := by
    change (insert z (K \ B)).card = 9
    rw [card_insert_of_notMem hzNot,card_sdiff_of_subset hBK,hK10,hB2]
  have hLost : (I \ K).card ≤ 1 := by
    have hSub : I \ K ⊆ {z} := by
      intro t ht
      have htI := (mem_sdiff.mp ht).1
      have htK := (mem_sdiff.mp ht).2
      change t ∈ insert z (K \ B) at htI
      rcases mem_insert.mp htI with he | he
      · exact mem_singleton.mpr he
      · exact False.elim (htK (mem_sdiff.mp he).1)
    have hh := card_le_card hSub
    simp only [card_singleton] at hh
    exact hh
  have hAdj : ∀ a ∈ I \ K, ∀ t ∈ K \ I, G.Adj t a := by
    intro a ha t ht
    have haI := (mem_sdiff.mp ha).1
    have haK := (mem_sdiff.mp ha).2
    change a ∈ insert z (K \ B) at haI
    have haZ : a = z := by
      rcases mem_insert.mp haI with he | he
      · exact he
      · exact False.elim (haK (mem_sdiff.mp he).1)
    subst a
    have htK := (mem_sdiff.mp ht).1
    have htI := (mem_sdiff.mp ht).2
    have htB : t ∈ B := by
      by_contra htB
      exact htI (mem_insert_of_mem (mem_sdiff.mpr ⟨htK,htB⟩))
    exact (hBare t htB).1.symm
  exact ⟨hNonlocal,⟨by omega,hLost,hAdj⟩⟩
#print axioms thirteen_ten_two_low_nine_row_old_pair_round4
end
end Erdos151.Order67.ElevenHighThirteen
