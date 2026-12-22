import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkExactRootRound4
/-! Two old low contacts create a concrete nine-row containing the omitted mark. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v z : Fin 67}
open Classical in
theorem thirteen_ten_omitted_mark_two_low_nine_row_round4
    (hK : G.IsIndepSet K) (hK10 : K.card = 10) (hWidth : (K ∩ H).card = 5)
    (hKraw : (∑ t ∈ K, bareDegree G t) = 69)
    (hRootOld : ∀ t ∈ K \ H, bareDegree G t = 5 ∧ Bare G v t)
    (hvK : v ∉ K) (hRoot8 : bareContacts G K v = 8)
    (hzH : z ∈ H) (hzK : z ∉ K) (hzv : z ≠ v) (hvz : ¬ Bare G v z)
    (hz8 : bareDegree G z = 8) (hzPure : PureAt G z)
    (hzHigh0 : bareContacts G (K ∩ H) z = 0)
    (hzLow2 : bareContacts G (K \ H) z = 2) :
    ∃ B : Finset (Fin 67), B ⊆ K \ H ∧ B.card = 2 ∧
      (∀ t ∈ B, Bare G z t) ∧
      let I := insert z (K \ B)
      G.IsIndepSet I ∧ I.card = 9 ∧ (I ∩ H).card = 6 ∧ v ∉ I ∧
      bareContacts G I v = 6 ∧ (∑ t ∈ I, bareDegree G t) = 67 ∧
      (OrdinaryLocal G I ∨ ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
        OrdinaryEnlargementStep G I J ∧ J.card = 10) := by
  let B := (K \ H).filter (Bare G z)
  have hB2 : B.card = 2 := hzLow2
  have hBL : B ⊆ K \ H := filter_subset _ _
  have hBK : B ⊆ K := hBL.trans sdiff_subset
  have hBbare : ∀ t ∈ B, Bare G z t := fun t ht => (mem_filter.mp ht).2
  have hBroot : B ⊆ K.filter (Bare G v) := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_sdiff.mp (hBL ht)).1,(hRootOld t (hBL ht)).2⟩
  have hZK : K.filter (Bare G z) = B := by
    ext t
    constructor
    · intro ht
      have htK := (mem_filter.mp ht).1
      have hzt := (mem_filter.mp ht).2
      have htNotH : t ∉ H := by
        intro htH
        have hh : 0 < bareContacts G (K ∩ H) z :=
          card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_inter.mpr ⟨htK,htH⟩,hzt⟩⟩
        omega
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨htK,htNotH⟩,hzt⟩
    · intro ht
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  let I := insert z (K \ B)
  have hMiss : ∀ t ∈ K \ B, ¬ G.Adj z t := by
    intro t ht hzt
    have htK := (mem_sdiff.mp ht).1
    have htNotB := (mem_sdiff.mp ht).2
    have hztBare := hzPure t hzt
    have htF : t ∈ K.filter (Bare G z) := mem_filter.mpr ⟨htK,hztBare⟩
    rw [hZK] at htF
    exact htNotB htF
  have hI : G.IsIndepSet I :=
    indep_insert_of_misses (hK.mono (coe_subset.mpr sdiff_subset)) hMiss
  have hKB8 : (K \ B).card = 8 := by rw [card_sdiff_of_subset hBK,hK10,hB2]
  have hzKB : z ∉ K \ B := fun h => hzK (mem_sdiff.mp h).1
  have hI9 : I.card = 9 := by change (insert z (K \ B)).card = 9; rw [card_insert_of_notMem hzKB,hKB8]
  have hHigh : I ∩ H = insert z (K ∩ H) := by
    ext t
    simp only [I,mem_inter,mem_insert,mem_sdiff]
    constructor
    · rintro ⟨he | ⟨htK,htB⟩,htH⟩
      · exact Or.inl he
      · exact Or.inr ⟨htK,htH⟩
    · rintro (rfl | ⟨htK,htH⟩)
      · exact ⟨Or.inl rfl,hzH⟩
      · have htB : t ∉ B := fun htB => (mem_sdiff.mp (hBL htB)).2 htH
        exact ⟨Or.inr ⟨htK,htB⟩,htH⟩
  have hzKH : z ∉ K ∩ H := fun h => hzK (mem_inter.mp h).1
  have hI6 : (I ∩ H).card = 6 := by rw [hHigh,card_insert_of_notMem hzKH,hWidth]
  have hvI : v ∉ I := by
    intro hvI
    change v ∈ insert z (K \ B) at hvI
    rcases mem_insert.mp hvI with he | he
    · exact hzv he.symm
    · exact hvK (mem_sdiff.mp he).1
  have hVfilter : I.filter (Bare G v) = (K.filter (Bare G v)) \ B := by
    ext t
    simp only [I,mem_filter,mem_insert,mem_sdiff]
    constructor
    · rintro ⟨he | ⟨htK,htB⟩,hvt⟩
      · subst t; exact False.elim (hvz hvt)
      · exact ⟨⟨htK,hvt⟩,htB⟩
    · rintro ⟨⟨htK,hvt⟩,htB⟩
      exact ⟨Or.inr ⟨htK,htB⟩,hvt⟩
  have hV6 : bareContacts G I v = 6 := by
    change (I.filter (Bare G v)).card = 6
    rw [hVfilter,card_sdiff_of_subset hBroot]
    change bareContacts G K v - B.card = 6
    omega
  have hBsum : (∑ t ∈ B, bareDegree G t) = 10 := by
    calc
      _ = ∑ _t ∈ B, (5 : Nat) := sum_congr rfl (fun t ht => (hRootOld t (hBL ht)).1)
      _ = 10 := by simp [hB2]
  have hRaw : (∑ t ∈ I, bareDegree G t) = 67 := by
    have hPart := sum_sdiff (f := bareDegree G) hBK
    change (∑ t ∈ insert z (K \ B), bareDegree G t) = 67
    rw [sum_insert hzKB]
    omega
  have hNext : OrdinaryLocal G I ∨ ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      OrdinaryEnlargementStep G I J ∧ J.card = 10 := by
    by_cases hl : OrdinaryLocal G I
    · exact Or.inl hl
    · obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hl
      exact Or.inr ⟨J,hJ,hStep,by have hh := hStep.size; omega⟩
  exact ⟨B,hBL,hB2,hBbare,hI,hI9,hI6,hvI,hV6,hRaw,hNext⟩
#print axioms thirteen_ten_omitted_mark_two_low_nine_row_round4
end
end Erdos151.Order67.ElevenHighThirteen
