import Order67ThirteenHighTwelveTwoMarkNineNeighbourCount
import Order67ThirteenHighTwelveNineSevenFourPrivate
import Order67ThirteenHighTwelveAfterIsolation
import Order67ElevenHighThirteenAfterNine

/-! A single physical two-mark probe and new probes at its neighbours force the entire bare
high graph to have maximum degree two. At least four omitted roots have four private lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem two_mark_six_columns_force_four_nines {G : SimpleGraph (Fin 67)} {H O A : Finset (Fin 67)}
    (hAH : A ⊆ H) (hOH : O ⊆ H) (ha : A.card=6) (ho : O.card=5)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) (hSeven : ∀ z ∈ A, spokes G H z=7)
    (hO : ∀ y ∈ O, 2 ≤ bareContacts G A y) :
    4 ≤ (A.filter (fun z => bareDegree G z=9)).card := by
  have hEach (z : Fin 67) (hz : z ∈ A) :
      bareContacts G O z ≤ 1+(if bareDegree G z=9 then 1 else 0) := by
    have hh : bareContacts G O z ≤ bareContacts G H z := card_le_card (filter_subset_filter _ hOH)
    have hg := hCap z (hAH hz)
    have hs := hSeven z hz
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    split <;> omega
  have hLo := sum_le_sum hO
  rw [sum_const,smul_eq_mul,ho,sum_bareContacts_comm] at hLo
  have hHi := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,ha] at hHi
  omega

theorem two_mark_nine_row_degree_and_private {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hH : H.card=13) (hi : G.IsIndepSet J) (h : Conclusion G H)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hNext : ∀ b ∈ H, bareDegree G b=9 → spokes G H b=7 →
      ∀ y ∈ H, Bare G b y → spokes G H y=7)
    (hPriv : ∀ b ∈ H, bareDegree G b=9 → spokes G H b=7 → 4 ≤ (privateHighLows G H b).card) :
    let M := H.filter fun z => spokes G H z=8
    let S := J ∩ H
    let A := S \ M
    let B := A.filter (fun z => bareDegree G z=9)
    let O := H \ S
    S.card=8 → A.card=6 → (∀ z ∈ A, spokes G H z=7) → 4 ≤ B.card →
    (∀ y ∈ O, 2 ≤ bareContacts G A y) →
    (∀ z ∈ H, bareContacts G H z ≤ 2) ∧ 4 ≤ (O.filter (fun y => 4 ≤ (privateHighLows G H y).card)).card := by
  intro M S A B O hs ha hA hb hO
  let R := O.filter (fun z => 0 < bareContacts G B z)
  have hSH : S ⊆ H := inter_subset_right
  have hAS : A ⊆ S := sdiff_subset
  have hBA : B ⊆ A := filter_subset _ _
  have hBH : B ⊆ H := hBA.trans (hAS.trans hSH)
  have hSel (b : Fin 67) (hbA : b ∈ A) : bareContacts G H b ≤ 2 := by
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) b
    have hs7 := hA b hbA
    have hg := hCap b (hSH (hAS hbA))
    omega
  have hMark (t : Fin 67) (ht : t ∈ S \ A) : t ∈ M := by
    by_contra hn
    exact (mem_sdiff.mp ht).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,hn⟩)
  have hNo (t : Fin 67) (ht : t ∈ S \ A) (z : Fin 67) (hz : z ∈ H) : ¬ Bare G z t := by
    have htM := hMark t ht
    exact fun hzt => (h.1 t (mem_filter.mp htM).1 (mem_filter.mp htM).2).1 z hz hzt.1.symm
  have hSend (b : Fin 67) (hbb : b ∈ B) : bareContacts G O b=2 := by
    have hbS := hAS (hBA hbb)
    have hZero : bareContacts G S b=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun z hz => hi (mem_inter.mp hbS).1 (mem_inter.mp (mem_filter.mp hz).1).1
        (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    have he := bareContacts_partition (G := G) (I := H) (H := S) b
    rw [inter_eq_right.mpr hSH,hZero,add_zero] at he
    have h9 := (mem_filter.mp hbb).2
    have h7 := hA b (hBA hbb)
    have hg := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) b
    change bareContacts G (H \ S) b=2
    omega
  have hNext7 (t : Fin 67) (ht : t ∈ B) (z : Fin 67) (hz : z ∈ H) (he : Bare G z t) :
      spokes G H z=7 := hNext t (hBH ht) (mem_filter.mp ht).2 (hA t (hBA ht)) z hz (flipBare he)
  have hNext2 (t : Fin 67) (ht : t ∈ B) (z : Fin 67) (hz : z ∈ H) (he : Bare G z t) :
      bareContacts G H z ≤ 2 := by
    have hs7 := hNext7 t ht z hz he
    have hg := hCap z hz
    have hh := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega
  have hR7 (z : Fin 67) (hz : z ∈ R) : spokes G H z=7 := by
    obtain ⟨hzO,hPos⟩ := mem_filter.mp hz
    obtain ⟨t,ht⟩ := card_pos.mp hPos
    exact hNext7 t (mem_filter.mp ht).1 z (mem_sdiff.mp hzO).1 (mem_filter.mp ht).2
  obtain ⟨hRc,hR2⟩ := two_mark_four_roots_reach_four hBH hb hSend (fun z hz hPos => by
    obtain ⟨t,ht⟩ := card_pos.mp hPos
    exact hNext2 t (mem_filter.mp ht).1 z (mem_sdiff.mp hz).1 (mem_filter.mp ht).2)
  have hO2 := two_mark_last_omitted_degree_le_two hH hs hSH hAS ha hBA hb
    (filter_subset _ _ : R ⊆ O) hRc (fun t ht => ⟨hR2 t ht,hO t (mem_filter.mp ht).1⟩) hNo hNext2
  constructor
  · intro z hzH
    by_cases hzS : z ∈ S
    · by_cases hzA : z ∈ A
      · exact hSel z hzA
      have htM := hMark z (mem_sdiff.mpr ⟨hzS,hzA⟩)
      have hg := marked_grade h z hzH (mem_filter.mp htM).2
      have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
      have h8 : spokes G H z=8 := (mem_filter.mp htM).2
      omega
    · exact hO2 z (mem_sdiff.mpr ⟨hzH,hzS⟩)
  · apply hRc.trans (card_le_card ?_)
    intro z hz
    have hzO := (mem_filter.mp hz).1
    have hTwo : 2 ≤ bareContacts G H z := (hO z hzO).trans (card_le_card (filter_subset_filter (Bare G z) (hAS.trans hSH)))
    have hCap2 := hR2 z hz
    have h7 := hR7 z hz
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    exact mem_filter.mpr ⟨hzO,hPriv z (mem_sdiff.mp hzO).1 (by omega) h7⟩

#print axioms two_mark_six_columns_force_four_nines
#print axioms two_mark_nine_row_degree_and_private
end Erdos151.Order67.AfterIsolation
