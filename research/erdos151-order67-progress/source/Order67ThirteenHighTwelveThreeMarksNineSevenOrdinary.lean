import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence
import Order67ThirteenHighTwelveThreeMarksNineSevenPure

/-! At least three other omitted highs miss all four selected lows ordinarily. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_all_nine_seven_root_ordinary_geometry
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧
      e.markCount = 3 ∧ e.retainedLow x = 4 ∧ G.IsIndepSet ((H \ e.J : Finset (Fin 67)) : Set (Fin 67)) ∧
      3 ≤ (((H \ e.J).erase x).filter fun y => ordinaryContacts G (e.J \ H) y = 0).card := by
  obtain ⟨e,hxJ,hn,hw,hk,hr,_,_,hCols,hCharge⟩ :=
    three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
  let O := H \ e.J
  let Q := O.erase x
  have hMcard : e.marks.card = 3 := hm
  have hAllMarks : e.marks ⊆ e.J := by
    have hh := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hh
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
    have hz : (e.marks \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hUnmarked (y : Fin 67) (hy : y ∈ O) : spokes G H y ≠ 8 := by
    have hyH := (mem_sdiff.mp hy).1
    have hyJ := (mem_sdiff.mp hy).2
    intro hy8
    exact hyJ (hAllMarks (mem_filter.mpr ⟨hyH,hy8⟩))
  have hPure (y : Fin 67) (hy : y ∈ O) : PureAt G y :=
    three_marks_all_nine_seven_unmarked_pure ctx hH hAlpha h hm hRows (mem_sdiff.mp hy).1 (hUnmarked y hy)
  have hOind : G.IsIndepSet O := by
    intro a ha b hb hab hAdj
    have haH := (mem_sdiff.mp ha).1
    have hbH := (mem_sdiff.mp hb).1
    have hbJ := (mem_sdiff.mp hb).2
    have haRows := hRows a haH (hUnmarked a ha)
    have haTotal : bareContacts G H a = 2 := by
      have hs : bareDegree G a = spokes G H a + bareContacts G H a := by
        simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
          (bareContacts_partition (I := univ) (H := H) (G := G) a).symm
      omega
    have haSel := hCols a ha
    have hEq : (e.J ∩ H).filter (Bare G a) = H.filter (Bare G a) := by
      apply eq_of_subset_of_card_le (filter_subset_filter _ inter_subset_right)
      change bareContacts G H a ≤ bareContacts G (e.J ∩ H) a
      omega
    have habBare := hPure a ha b hAdj
    have hbAll : b ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hbH,habBare⟩
    rw [← hEq] at hbAll
    exact hbJ (mem_inter.mp (mem_filter.mp hbAll).1).1
  have hOcard : O.card = 5 := by
    have hh := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at hh
    change O.card + e.width = H.card at hh
    omega
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hQcard : Q.card = 4 := by
    change (O.erase x).card = 4
    rw [card_erase_of_mem hxO,hOcard]
  have hOrdEq (y : Fin 67) (hy : y ∈ O) :
      ordinaryContacts G (e.J \ H) y = e.retainedLow y := by
    change ((e.J \ H).filter (G.Adj y)).card = ((e.J \ H).filter (Bare G y)).card
    apply congrArg Finset.card
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hz,hyz⟩
      exact ⟨hz,hPure y hy z hyz⟩
    · rintro ⟨hz,hyz⟩
      exact ⟨hz,hyz.1⟩
  let B := Q.filter fun y => e.retainedLow y ≠ 0
  have hEach (y : Fin 67) (hy : y ∈ B) : 1 ≤ e.retainedLow y := by
    have hh := (mem_filter.mp hy).2
    omega
  have hBadSum := sum_le_sum hEach
  have hConst : (∑ _y ∈ B, (1 : ℕ)) = B.card := by simp
  rw [hConst] at hBadSum
  have hBadSub : B ⊆ Q := filter_subset _ _
  have hBadLe := sum_le_sum_of_subset_of_nonneg hBadSub (fun _ _ _ => Nat.zero_le _)
    (f := e.retainedLow)
  change (∑ y ∈ B, e.retainedLow y) ≤ ∑ y ∈ Q, e.retainedLow y at hBadLe
  change (∑ y ∈ Q, e.retainedLow y) + e.lowExcess ≤ 1 at hCharge
  have hBad : B.card ≤ 1 := by omega
  let Z := Q.filter fun y => e.retainedLow y = 0
  have hPart := card_filter_add_card_filter_not (s := Q) (p := fun y => e.retainedLow y = 0)
  change Z.card + B.card = Q.card at hPart
  have hZ : 3 ≤ Z.card := by omega
  have hFilter : (Q.filter fun y => ordinaryContacts G (e.J \ H) y = 0) = Z := by
    ext y
    simp only [Z,mem_filter]
    constructor
    · rintro ⟨hyQ,hyZero⟩
      have hyO := (mem_erase.mp hyQ).2
      exact ⟨hyQ,(hOrdEq y hyO) ▸ hyZero⟩
    · rintro ⟨hyQ,hyZero⟩
      have hyO := (mem_erase.mp hyQ).2
      exact ⟨hyQ,(hOrdEq y hyO).symm ▸ hyZero⟩
  refine ⟨e,hxJ,hn,hw,hk,hr,hOind,?_⟩
  change 3 ≤ (Q.filter fun y => ordinaryContacts G (e.J \ H) y = 0).card
  rw [hFilter]
  exact hZ

#print axioms three_marks_all_nine_seven_root_ordinary_geometry
end Erdos151.Order67.AfterIsolation
