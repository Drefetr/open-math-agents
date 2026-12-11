import Order67ThirteenHighTwelveNoEightNineATwoPRDSaturation
import Order67ThirteenHighTwelveNoEightRDTerminalPContactCap
import Order67ThirteenHighTwelveNoEightANoFiveAndDeficient

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_no_two_p_r_d
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 5)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs6 : spokes G H s = 6) (hqs : q ≠ s)
    : False := by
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
  let Nq := A.filter (Bare G q)
  let Ns := A.filter (Bare G s)
  have hSat := rank_twelve_no_eight_nine_a_two_p_r_d_saturation c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  change Np.card = 3 ∧ Nr.card = 3 ∧ Nq.card = 2 ∧ Ns.card = 1 ∧
    A = (Np ∪ Nr) ∪ (Nq ∪ Ns) ∧
    bareContacts G (H \ A) p = 2 ∧ bareContacts G (H \ A) r = 2 ∧
    bareContacts G (H \ A) q = 2 ∧ bareContacts G (H \ A) s = 2 at hSat
  obtain ⟨hpN, hrN, hqN, hsN, hAeq, hpO, hrO, hqO, hsO⟩ := hSat
  obtain ⟨a, haNq⟩ := card_pos.mp (by omega : 0 < Nq.card)
  have haA := (mem_filter.mp haNq).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have haq := hSym q a (mem_filter.mp haNq).2
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
  have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haq⟩, hqH⟩)
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 haH haType.1 haType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 haH haType.1 haType.2).2
  have hClass : ∀ z ∈ H, z ≠ q → z ∉ A → spokes G H z ≤ 6 := by
    intro z hz hzq hzA
    have hzOut : z ∈ H \ A := mem_sdiff.mpr ⟨hz,hzA⟩
    rw [hOut] at hzOut
    simp only [mem_insert, mem_singleton] at hzOut
    rcases hzOut with rfl | rfl | rfl | rfl
    . omega
    . omega
    . exact False.elim (hzq rfl)
    . omega
  have hSupp := five_spoke_selected_high_support hAsub hqA hqH hqJ (by omega) hWidth hDelta hClass
  have hpJ : p ∉ J := by
    intro hpJ
    have hpSel : p ∈ (J ∩ H) \ {q} := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hpJ,hpH⟩, by simp [hpqNe]⟩
    exact hpA (hSupp.1 hpSel)
  have hrJ : r ∉ J := by
    intro hrJ
    have hrSel : r ∈ (J ∩ H) \ {q} := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hrJ,hrH⟩, by simp [hrqNe]⟩
    exact hrA (hSupp.1 hrSel)
  have hsJ : s ∉ J := by
    intro hsJ
    have hsSel : s ∈ (J ∩ H) \ {q} := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hsJ,hsH⟩, by simp [Ne.symm hqs]⟩
    exact hsA (hSupp.1 hsSel)
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  let C := J ∩ H
  have hqC : q ∈ C := mem_inter.mpr ⟨hqJ,hqH⟩
  have hSupport : C ⊆ insert q A := by
    intro z hz
    by_cases he : z = q
    . exact mem_insert.mpr (Or.inl he)
    . exact mem_insert_of_mem (hSupp.1 (mem_sdiff.mpr ⟨hz, by simp [he]⟩))
  have hPure : ∀ z ∈ J ∩ H, bareDegree G z ≤ 9 := by
    intro z hz
    rcases mem_insert.mp (hSupport hz) with he | hzA
    . subst z; omega
    . have ht := (mem_filter.mp hzA).2.1; omega
  have hpa : p ≠ a := by intro he; subst a; omega
  have hra : r ≠ a := by intro he; subst a; omega
  have hsa : s ≠ a := by intro he; subst a; omega
  have hpCapJ := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH hJ hLocal hJ11 hWidth hRet hTotal hPure hpJ hpa
  have hrCapJ := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH hJ hLocal hJ11 hWidth hRet hTotal hPure hrJ hra
  have hpCap : bareContacts G C p ≤ 2 := (card_le_card (filter_subset_filter (Bare G p) inter_subset_left)).trans hpCapJ
  have hrCap : bareContacts G C r ≤ 2 := (card_le_card (filter_subset_filter (Bare G r) inter_subset_left)).trans hrCapJ
  have hShort := rank_twelve_no_eight_five_spoke_a_terminal_zero_shortage c hH hAlpha hSpokes
    hqH (by omega) haH haType.1 haType.2 haq hJ hLocal hJ11 hWidth hKeep hRet
  have hsTwo : 2 ≤ bareContacts G C s := hShort.2 s (mem_sdiff.mpr ⟨hsH,hsJ⟩) hsa
  have hsq : Bare G s q := by
    by_contra hNot
    have hSub : C.filter (Bare G s) ⊆ Ns := by
      intro z hz
      have hzC := (mem_filter.mp hz).1
      have hsz := (mem_filter.mp hz).2
      rcases mem_insert.mp (hSupport hzC) with he | hzA
      . subst z; exact False.elim (hNot hsz)
      . exact mem_filter.mpr ⟨hzA,hsz⟩
    have hc := card_le_card hSub
    change 2 ≤ (C.filter (Bare G s)).card at hsTwo
    omega
  have hTouch : Bare G p q ∨ Bare G r q := by
    by_contra hn
    have hpq : ¬ Bare G p q := fun he => hn (Or.inl he)
    have hrq : ¬ Bare G r q := fun he => hn (Or.inr he)
    have hSub : (H \ A).filter (Bare G q) ⊆ {s} := by
      intro z hz
      have hzO := (mem_filter.mp hz).1
      have hqz := (mem_filter.mp hz).2
      rw [hOut] at hzO
      simp only [mem_insert, mem_singleton] at hzO
      rcases hzO with rfl | rfl | rfl | rfl
      . exact False.elim (hpq (hSym _ _ hqz))
      . exact False.elim (hrq (hSym _ _ hqz))
      . exact False.elim (hqz.1.ne rfl)
      . exact mem_singleton_self _
    have hc := card_le_card hSub
    change ((H \ A).filter (Bare G q)).card = 2 at hqO
    simp only [card_singleton] at hc
    omega
  have hpCapA := r_d_terminal_selected_p_contacts_at_most_three (Np := Np) (Nr := Nr) hqC
    (by simp [Np,hqA]) (by simp [Nr,hqA])
    (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2) hpCap hrCap hTouch
  have hQzero : (C ∩ Nq).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzC := (mem_inter.mp hz).1
    have hzN := (mem_inter.mp hz).2
    have hzJ := (mem_inter.mp hzC).1
    have hzA := (mem_filter.mp hzN).1
    have hqz : q ≠ z := by intro he; subst z; exact hqA hzA
    exact (hJ hqJ hzJ hqz) (mem_filter.mp hzN).2.1
  have hS : (C ∩ Ns).card ≤ 1 := by
    have hc := card_le_card (inter_subset_right : C ∩ Ns ⊆ Ns)
    omega
  have hPart : A ⊆ (Np ∪ Nr) ∪ (Nq ∪ Ns) := by rw [hAeq]
  have hCap := r_d_terminal_support_at_most_five A Np Nr Nq Ns C q hPart hSupport hQzero hS hpCapA
  change C.card = 6 at hWidth
  omega

#print axioms rank_twelve_no_eight_nine_a_no_two_p_r_d
end Erdos151.Order67
