import Order67ThirteenHighTwelveNoEightTwoDTwoPSelectedACap

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_d_common_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs6 : spokes G H s = 6) (hqs : q ≠ s)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (haq : Bare G a q) (has : Bare G a s)
    (hEdges : 2 ≤ bareContacts G {q,s} p + bareContacts G {q,s} r)
    (hRest : (((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) \
      (((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G p)) ∪
       ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (Bare G r)))).filter
      (fun x => ¬ Bare G q x ∧ ¬ Bare G s x)).card ≤ 1) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hpqNe : p ≠ q := by intro he; subst q; omega
  have hpsNe : p ≠ s := by intro he; subst s; omega
  have hrqNe : r ≠ q := by intro he; subst q; omega
  have hrsNe : r ≠ s := by intro he; subst s; omega
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hqA : q ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hsA : s ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA9' : A.card = 9 := hA9
  have hOut4 : (H \ A).card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hPairSub : ({p,r,q,s} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, hpA⟩
    . exact mem_sdiff.mpr ⟨hrH, hrA⟩
    . exact mem_sdiff.mpr ⟨hqH, hqA⟩
    . exact mem_sdiff.mpr ⟨hsH, hsA⟩
  have hPair4 : ({p,r,q,s} : Finset (Fin 67)).card = 4 := by
    simp [hpr, hpqNe, hpsNe, hrqNe, hrsNe, hqs]
  have hOut : H \ A = {p,r,q,s} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have haA : a ∈ A := mem_filter.mpr ⟨haH, ha9, ha7⟩
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haq⟩, hqH⟩)
  have hsJ : s ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, has⟩, hsH⟩)
  have hpJ : p ∉ J := by
    intro hpJ
    have hSupp := rank_twelve_no_eight_nine_a_two_p_two_d_selected_p_support c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs haH ha9 ha7 hJ hJ11 hWidth hRet hpJ
    have hqSel : q ∈ (J ∩ H) \ {p} := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ,hqH⟩, by simp [Ne.symm hpqNe]⟩
    exact hqA (hSupp.1 hqSel)
  have hrJ : r ∉ J := by
    intro hrJ
    have hSupp := rank_twelve_no_eight_nine_a_two_p_two_d_selected_p_support c hH hAlpha hSpokes hA9
      hrH hr10 hpH hp10 hpr.symm hqH hq9 hq6 hsH hs9 hs6 hqs haH ha9 ha7 hJ hJ11 hWidth hRet hrJ
    have hqSel : q ∈ (J ∩ H) \ {r} := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ,hqH⟩, by simp [Ne.symm hrqNe]⟩
    exact hqA (hSupp.1 hqSel)
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hPure : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . have ht := (mem_filter.mp hxA).2.1; omega
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with rfl | rfl | rfl | rfl
      . exact False.elim (hpJ hxJ)
      . exact False.elim (hrJ hxJ)
      . omega
      . omega
  have hpa : p ≠ a := by intro he; subst a; omega
  have hra : r ≠ a := by intro he; subst a; omega
  have hpCapJ := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH hJ hLocal hJ11 hWidth hRet hTotal hPure hpJ hpa
  have hrCapJ := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH hJ hLocal hJ11 hWidth hRet hTotal hPure hrJ hra
  let C := J ∩ H
  have hpCap : bareContacts G C p ≤ 2 := (card_le_card (filter_subset_filter (Bare G p) inter_subset_left)).trans hpCapJ
  have hrCap : bareContacts G C r ≤ 2 := (card_le_card (filter_subset_filter (Bare G r) inter_subset_left)).trans hrCapJ
  have hqC : q ∈ C := mem_inter.mpr ⟨hqJ, hqH⟩
  have hsC : s ∈ C := mem_inter.mpr ⟨hsJ, hsH⟩
  have hPcap := two_d_two_p_selected_a_contact_cap (Np := Np) (Nr := Nr) hqC hsC
    (by simp [Np, hqA]) (by simp [Np, hsA]) (by simp [Nr, hqA]) (by simp [Nr, hsA])
    (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2) hpCap hrCap hEdges
  have hRestCap : (C ∩ (A \ (Np ∪ Nr))).card ≤ 1 := by
    have hSub : C ∩ (A \ (Np ∪ Nr)) ⊆
        (A \ (Np ∪ Nr)).filter (fun x => ¬ Bare G q x ∧ ¬ Bare G s x) := by
      intro x hx
      have hxJ := (mem_inter.mp (mem_inter.mp hx).1).1
      have hxRest := (mem_inter.mp hx).2
      have hqx : q ≠ x := by intro he; subst x; exact hqA (mem_sdiff.mp hxRest).1
      have hsx : s ≠ x := by intro he; subst x; exact hsA (mem_sdiff.mp hxRest).1
      apply mem_filter.mpr
      refine ⟨hxRest, ?_, ?_⟩
      . intro h
        exact (hJ hqJ hxJ hqx) h.1
      . intro h
        exact (hJ hsJ hxJ hsx) h.1
    have hc := card_le_card hSub
    change ((A \ (Np ∪ Nr)).filter (fun x => ¬ Bare G q x ∧ ¬ Bare G s x)).card ≤ 1 at hRest
    omega
  have hSupport : C ⊆ insert q (insert s A) := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem hxA)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with rfl | rfl | rfl | rfl
      . exact False.elim (hpJ hxJ)
      . exact False.elim (hrJ hxJ)
      . simp
      . simp
  have hCap := two_d_terminal_support_at_most_five A Np Nr C q s hSupport hRestCap hPcap
  change C.card = 6 at hWidth
  omega

#print axioms rank_twelve_no_eight_nine_a_two_d_common_terminal_impossible
end Erdos151.Order67
