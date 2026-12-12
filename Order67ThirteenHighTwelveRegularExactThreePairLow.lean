import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

/-! If a regular root has exactly three private lows, it has a two-owner low. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem regular_exact_three_pair_low
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8)
    (hExact : (highBarePrivateFiber G H x).card = 3) :
    ∃ l ∈ lows H, ∃ y ∈ H, y ≠ x ∧ spokes G H y ≠ 8 ∧
      Bare G x l ∧ Bare G y l ∧ (∀ z ∈ H, Bare G z l → z = x ∨ z = y) ∧
      ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ y ∉ e.J ∧
        l ∈ e.J ∧ e.width = 8 ∧ e.markCount = 3 := by
  obtain ⟨e,hxJ,hn,hw,hk,hr,_,_,_,hCharge⟩ :=
    three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
  let L := e.J \ H
  let Y := (H \ e.J).erase x
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hLcard : L.card = 4 := by omega
  have hLbare : L.filter (Bare G x) = L := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change L.card ≤ e.retainedLow x
    omega
  have hNotSub : ¬ L ⊆ highBarePrivateFiber G H x := by
    intro hSub
    have hh := card_le_card hSub
    omega
  obtain ⟨l,hlL,hlNot⟩ := not_subset.mp hNotSub
  have hlJ := (mem_sdiff.mp hlL).1
  have hlH := (mem_sdiff.mp hlL).2
  have hxBare : Bare G x l := (mem_filter.mp (hLbare.symm ▸ hlL : l ∈ L.filter (Bare G x))).2
  have hOther : ∃ y ∈ H, Bare G y l ∧ y ≠ x := by
    by_contra hNo
    apply hlNot
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hxBare,?_⟩
    intro z hzH hzBare
    by_contra hne
    exact hNo ⟨z,hzH,hzBare,hne⟩
  obtain ⟨y,hyH,hyBare,hyx⟩ := hOther
  have hyJ : y ∉ e.J := by
    intro hyJ
    exact e.independent hyJ hlJ hyBare.1.ne hyBare.1
  have hyY : y ∈ Y := mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hEm : e.marks.card = 3 := hm
  have hAllMarks : e.marks ⊆ e.J := by
    have hh := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hh
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
    have hz : (e.marks \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hy8 : spokes G H y ≠ 8 := fun hh => hyJ (hAllMarks (mem_filter.mpr ⟨hyH,hh⟩))
  have hyPos : 1 ≤ e.retainedLow y := by
    change 0 < bareContacts G L y
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hlL,hyBare⟩⟩
  have hOnly (z : Fin 67) (hzH : z ∈ H) (hzBare : Bare G z l) : z = x ∨ z = y := by
    by_cases hzx : z = x
    · exact Or.inl hzx
    · by_cases hzy : z = y
      · exact Or.inr hzy
      · exfalso
        have hzJ : z ∉ e.J := by
          intro hzJ
          exact e.independent hzJ hlJ hzBare.1.ne hzBare.1
        have hzY : z ∈ Y := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
        have hzPos : 1 ≤ e.retainedLow z := by
          change 0 < bareContacts G L z
          exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hlL,hzBare⟩⟩
        have hPairSub : ({y,z} : Finset (Fin 67)) ⊆ Y := by
          intro t ht
          simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        have hPair := sum_le_sum_of_subset_of_nonneg (f := fun v => e.retainedLow v) hPairSub
          (fun _ _ _ => Nat.zero_le _)
        have hPair2 : 2 ≤ (∑ v ∈ ({y,z} : Finset (Fin 67)), e.retainedLow v) := by
          simp [Ne.symm hzy,hyPos,hzPos]
          omega
        change (∑ v ∈ Y, e.retainedLow v) + e.lowExcess ≤ 1 at hCharge
        omega
  exact ⟨l,mem_sdiff.mpr ⟨mem_univ _,hlH⟩,y,hyH,hyx,hy8,hxBare,hyBare,hOnly,e,hxJ,hyJ,hlJ,hw,hk⟩

#print axioms regular_exact_three_pair_low
end Erdos151.Order67.AfterIsolation
