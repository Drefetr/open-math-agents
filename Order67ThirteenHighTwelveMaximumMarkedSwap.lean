import Order67ThirteenHighTwelveMarkedMaximumContacts

/-! Maximising the number of selected marks among genuine twelve-sets forces two low contacts at each omitted mark. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

set_option maxRecDepth 8000 in
theorem exists_maximum_with_two_contacts_per_omitted_mark {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 12 ∧
      (∀ x ∈ M \ I, 2 ≤ bareContacts G (I \ H) x) ∧
      (M.card = 3 → 2 ≤ (I ∩ M).card) := by
  intro M
  let A := (univ : Finset (Finset (Fin 67))).filter (fun S : Finset (Fin 67) => G.IsIndepSet S ∧ S.card = 12)
  obtain ⟨S,hS⟩ := G.exists_isNIndepSet_indepNum
  have hNE : A.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hS.isIndepSet,hS.card_eq.trans ha⟩⟩
  obtain ⟨I,hIA,hBest⟩ := exists_max_image A (fun J => (J ∩ M).card) hNE
  obtain ⟨hI,hn⟩ := (mem_filter.mp hIA).2
  have hTwo (x : Fin 67) (hx : x ∈ M \ I) : 2 ≤ bareContacts G (I \ H) x := by
    obtain ⟨hxM,hxI⟩ := mem_sdiff.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxM
    by_contra! hSmall
    have hp := (marked_maximum_contact_bounds ctx hH ha hP h hI hn x hx).1
    have he : ((I \ H).filter (Bare G x)).card = 1 := by change bareContacts G (I \ H) x = 1; omega
    obtain ⟨l,hl⟩ := card_eq_one.mp he
    have hlIn : l ∈ (I \ H).filter (Bare G x) := hl.symm ▸ mem_singleton_self l
    obtain ⟨hlI,hlH⟩ := mem_sdiff.mp (mem_filter.mp hlIn).1
    have hlM : l ∉ M := fun hM => hlH (mem_filter.mp hM).1
    have hMiss (v : Fin 67) (hv : v ∈ I.erase l) : ¬ G.Adj x v := by
      intro hadj
      obtain ⟨hvl,hvI⟩ := mem_erase.mp hv
      have hvH : v ∉ H := fun hvH => (h.1 x hxH hx8).1 v hvH hadj
      have hBare := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH ha hP hx8 hvH hadj
      have hvF : v ∈ (I \ H).filter (Bare G x) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI,hvH⟩,hBare⟩
      rw [hl,mem_singleton] at hvF
      exact hvl hvF
    let J := insert x (I.erase l)
    have hJI : G.IsIndepSet J := indep_insert_of_misses
      (hI.mono (coe_subset.mpr (erase_subset _ _))) hMiss
    have hxE : x ∉ I.erase l := fun hv => hxI (mem_erase.mp hv).2
    have hJn : J.card = 12 := by
      change (insert x (I.erase l)).card = 12
      rw [card_insert_of_notMem hxE,card_erase_of_mem hlI,hn]
    have hScore := hBest J (mem_filter.mpr ⟨mem_univ _,hJI,hJn⟩)
    have hSet : J ∩ M = insert x (I ∩ M) := by
      ext y
      by_cases hy : y = x
      · subst y
        simp [J,hxM]
      · by_cases hv : y = l
        · subst y
          simp [J,hlM,hy]
        · simp [J,hy,hv]
    change (J ∩ M).card ≤ (I ∩ M).card at hScore
    rw [hSet,card_insert_of_notMem (fun hh => hxI (mem_inter.mp hh).1)] at hScore
    omega
  refine ⟨I,hI,hn,hTwo,?_⟩
  intro hm
  by_contra! hSmall
  have he := card_sdiff_add_card_inter M I
  rw [inter_comm] at he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M \ I).card by omega)
  have ht := hTwo x hx
  have hb := (marked_maximum_contact_bounds ctx hH ha hP h hI hn x hx).2
  change _ + 2*M.card ≤ 4+3*(I ∩ M).card at hb
  omega

#print axioms exists_maximum_with_two_contacts_per_omitted_mark
end Erdos151.Order67.AfterIsolation
