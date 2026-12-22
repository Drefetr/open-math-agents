import Order67ThirteenHighTwelveSelectedEightFourPrivate
import Order67ThirteenHighTwelvePrivateCapacitySplit
import Order67ThirteenHighTwelveMixedRegularGradeFloor
import Order67ThirteenHighTwelveCycleTenActualHighSupportUnique

/-! Physical eight-high supports for mixed two-regular configurations with three marks. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open scoped Classical

structure RegularCycleSupport (G : SimpleGraph (Fin 67)) (H M : Finset (Fin 67)) (x : Fin 67) where
  S : Finset (Fin 67)
  sub : S ⊆ H
  marks : M ⊆ S
  card : S.card = 8
  indep : G.IsIndepSet S
  omits : x ∉ S
  sixCount : (S.filter fun j => spokes G H j = 6).card ≤ 1
  nines : 4 ≤ (S.filter fun j => bareDegree G j = 9).card
  charge : (∃ j ∈ S, spokes G H j = 6) →
    4 ≤ (highBarePrivateFiber G H x).card ∧
      (∑ j ∈ S, (highBarePrivateFiber G H j).card) +
      2*(∑ j ∈ H \ S, (highBarePrivateFiber G H j).card) ≤ 50

theorem exists_regular_cycle_support {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hTwo : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2)
    {x : Fin 67} (hxH : x ∈ H) (hx9 : bareDegree G x = 9) :
    Nonempty (RegularCycleSupport G H (H.filter fun z => spokes G H z = 8) x) := by
  let M := H.filter fun z => spokes G H z = 8
  have hOff : spokes G H x ≠ 8 := fun h8 => (by omega : bareDegree G x ≠ 8) (marked_grade h x hxH h8)
  have hx2 := hTwo x hxH hOff
  have hxSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  obtain ⟨e,hOut,hn,hw,hk,hr,hd,_,_,_⟩ :=
    three_marks_two_regular_nine_seven_root_incidence ctx hH ha h hm hCap hTwo hxH hx9 (by omega)
  let S := e.J ∩ H
  have hsub : S ⊆ H := inter_subset_right
  have hcard : S.card = 8 := hw
  have hMS : M ⊆ S := by
    have hs : e.J ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by change M.card ≤ e.markCount; exact hm.le.trans hk.ge)
    intro j hj
    exact mem_inter.mpr ⟨(mem_inter.mp (hs.symm ▸ hj)).1,(mem_filter.mp hj).1⟩
  have hmFilter : S.filter (fun j => j ∈ M) = M :=
    Finset.ext (fun j => ⟨fun hj => (mem_filter.mp hj).2,fun hj => mem_filter.mpr ⟨hMS hj,hj⟩⟩)
  have hCount (j : Fin 67) (_ : j ∈ S) : (if spokes G H j = 6 then 1 else 0) ≤ 7-spokes G H j := by
    split <;> omega
  have hSix := sum_le_sum hCount
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hSix
  change _ ≤ e.deficit at hSix
  have hEach (j : Fin 67) (hj : j ∈ S) :
      1 ≤ (if j ∈ M then 1 else 0) + (if bareDegree G j = 9 then 1 else 0) + (7-spokes G H j) := by
    by_cases hjM : j ∈ M
    · simp only [hjM,if_true]; omega
    have hjOff : spokes G H j ≠ 8 := fun h8 => hjM (mem_filter.mpr ⟨hsub hj,h8⟩)
    have h2 := hTwo j (hsub hj) hjOff
    have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) j
    have h9 := hCap j (hsub hj)
    simp only [hjM,if_false,zero_add]
    split <;> omega
  have hNine := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hmFilter] at hNine
  simp only [sum_const,smul_eq_mul,mul_one,hcard] at hNine
  change 8 ≤ M.card + _ + e.deficit at hNine
  have hMass (j : Fin 67) (hj : j ∈ S) :
      7+(if j ∈ M then 1 else 0) ≤ spokes G H j + (7-spokes G H j) := by
    by_cases hmj : j ∈ M
    · simp [hmj,(mem_filter.mp hmj).2]
    · simp only [hmj,if_false,add_zero]; omega
  have hPay := sum_le_sum hMass
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,hmFilter] at hPay
  simp only [sum_const,smul_eq_mul,mul_one,hcard] at hPay
  change 8*7+M.card ≤ (∑ j ∈ S,spokes G H j)+e.deficit at hPay
  change M.card = 3 at hm
  refine ⟨⟨S,hsub,hMS,hcard,e.independent.mono (by intro j hj; exact (mem_inter.mp hj).1),
    fun hj => hOut (mem_inter.mp hj).1,by omega,by omega,?_⟩⟩
  rintro ⟨j,hj,h6⟩
  obtain ⟨hLoss,hP⟩ := six_spoke_in_twelve_support_forces_four_private ctx hH e hn hw hk hxH hr hj h6
  have hO : H \ S ⊆ H \ e.J := fun j hj => mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun hjJ =>
    (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨hjJ,(mem_sdiff.mp hj).1⟩)⟩
  have hSum := selected_spokes_private_capacity e (Subset.rfl : S ⊆ e.J ∩ H) hO
  change (∑ j ∈ S,spokes G H j) + (∑ j ∈ S,_) + 2*(∑ j ∈ H \ S,_) ≤ _ at hSum
  have hLow54 : (lows H).card = 54 := by simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  exact ⟨hP,by omega⟩

#print axioms exists_regular_cycle_support
end Erdos151.Order67.AfterIsolation
