import Order67ThirteenHighTwelveAfterIsolationGradeSums
import Order67ThirteenHighTwelveAfterIsolation
import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveLocalEndpointSaturation

/-! The tight four-mark order-ten profile has exactly two (10,5) highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem four_marks_ten_profile_two_grade_tens
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hTop : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNoTenSix : ∀ z ∈ H, bareDegree G z = 10 → spokes G H z ≠ 6)
    (e : LocalEndpoint.Endpoint G H I) (hn : e.J.card = 10) (hw : e.width = 4)
    (hk : e.markCount = 1) (hr : e.raw = 67) (hd : e.deficit ≤ 4) :
    ((e.J ∩ H).filter fun z => bareDegree G z = 10).card = 2 ∧ e.deficit = 4 ∧
      ∀ z ∈ (e.J ∩ H).filter (fun z => bareDegree G z = 10), spokes G H z = 5 := by
  let S := e.J ∩ H
  let T := S.filter fun z => bareDegree G z = 10
  have hMark : ∀ z ∈ H, spokes G H z = 8 → bareDegree G z = 8 := marked_grade h
  obtain ⟨hRaw,_⟩ := e.raw_with_grade_ten_count ctx hMark hTop hGrade
  change e.raw + e.markCount ≤ 5 * e.J.card + 4 * e.width + T.card at hRaw
  have hT2 : 2 ≤ T.card := by omega
  have hCost (z : Fin 67) (hz : z ∈ S) :
      (if bareDegree G z = 10 then 2 else 0) ≤ 7 - spokes G H z := by
    by_cases hz10 : bareDegree G z = 10
    · have hzH := (mem_inter.mp hz).2
      have hh := hGrade z hzH
      have hn6 := hNoTenSix z hzH hz10
      simp only [hz10,if_true]
      omega
    · simp [hz10]
  have hSum := sum_le_sum hCost
  have hTsum : (∑ z ∈ S, if bareDegree G z = 10 then 2 else 0) = 2 * T.card := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    change T.card * 2 = 2 * T.card
    omega
  rw [hTsum] at hSum
  change 2 * T.card ≤ e.deficit at hSum
  have hExact : T.card = 2 ∧ e.deficit = 4 := by omega
  refine ⟨hExact.1,hExact.2,?_⟩
  intro z hz
  have hzT : z ∈ T := hz
  have hzH := (mem_inter.mp (mem_filter.mp hzT).1).2
  have hz10 := (mem_filter.mp hzT).2
  have hErase : (T.erase z).card = 1 := by rw [card_erase_of_mem hzT,hExact.1]
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (T.erase z).card)
  have hyNe := (mem_erase.mp hy).1
  have hyT := (mem_erase.mp hy).2
  have hzS := (mem_filter.mp hzT).1
  have hyS := (mem_filter.mp hyT).1
  have hPair : ({z,y} : Finset (Fin 67)) ⊆ S := insert_subset hzS (singleton_subset_iff.mpr hyS)
  have hh := sum_le_sum_of_subset_of_nonneg hPair (fun _ _ _ => Nat.zero_le _)
    (f := fun t => 7 - spokes G H t)
  rw [sum_insert (by simp [Ne.symm hyNe]),sum_singleton] at hh
  change (7 - spokes G H z) + (7 - spokes G H y) ≤ e.deficit at hh
  have hyCost := hCost y hyS
  have hy10 := (mem_filter.mp hyT).2
  simp [hy10] at hyCost
  have hzCost := hCost z hzS
  simp [hz10] at hzCost
  have hzCap := ctx.spokesCap z hzH
  omega

#print axioms four_marks_ten_profile_two_grade_tens
end Erdos151.Order67.AfterIsolation

/-! Tight four-mark order-ten endpoints have no omitted nonmark high shortage. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_omitted_nonmark_two_high_contacts
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hk : e.markCount = 1) (hr : e.retainedLow u = 6) (hd : e.deficit = 4)
    (y : Fin 67) (hyH : y ∈ H) (hyJ : y ∉ e.J) (hy8 : spokes G H y ≠ 8) :
    2 ≤ bareContacts G (e.J ∩ H) y := by
  let O := (H \ e.J).erase u
  let M := (e.marks \ e.J).erase u
  have huM : u ∈ e.marks \ e.J := by
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,huJ⟩
  have hPart := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hPart
  change (e.marks \ e.J).card + e.markCount = e.marks.card at hPart
  have hMcard : M.card = 2 := by
    dsimp [M]
    rw [card_erase_of_mem huM]
    omega
  have hSub : M ⊆ O := by
    intro z hz
    have hz' := mem_erase.mp hz
    have hzM := mem_sdiff.mp hz'.2
    exact mem_erase.mpr ⟨hz'.1, mem_sdiff.mpr ⟨(mem_filter.mp hzM.1).1,hzM.2⟩⟩
  have hyu : y ≠ u := by intro heq; subst y; exact hy8 hu8
  have hyO : y ∈ O := mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hyM : y ∉ M := by
    intro hy
    exact hy8 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hy).2).1).2
  have hMark (z : Fin 67) (hz : z ∈ M) : bareContacts G (e.J ∩ H) z = 0 := by
    have hzM := (mem_sdiff.mp (mem_erase.mp hz).2).1
    have hzH := (mem_filter.mp hzM).1
    have hz8 := (mem_filter.mp hzM).2
    have hIso : bareContacts G H z = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun w hw =>
        (h.1 z hzH hz8).1 w (mem_filter.mp hw).1 (mem_filter.mp hw).2.1)
    have hLe : bareContacts G (e.J ∩ H) z ≤ bareContacts G H z :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hMsum : (∑ z ∈ M, (2 - bareContacts G (e.J ∩ H) z)) = 4 := by
    calc
      _ = ∑ _z ∈ M, (2 : ℕ) := sum_congr rfl (by intro z hz; simp [hMark z hz])
      _ = 4 := by simp [hMcard]
  have hBudget := e.rooted_budget ctx hH huH huJ
  have hFloor : e.floor = 63 := by simp [LocalEndpoint.Endpoint.floor,hn]
  rw [hFloor] at hBudget
  have hAll := sum_le_sum_of_subset_of_nonneg (insert_subset hyO hSub)
    (fun _ _ _ => Nat.zero_le _) (f := fun z => 2 - bareContacts G (e.J ∩ H) z)
  rw [sum_insert hyM,hMsum] at hAll
  change _ + (∑ z ∈ O, _) ≤ _ at hBudget
  omega

#print axioms four_marks_ten_omitted_nonmark_two_high_contacts
end Erdos151.Order67.AfterIsolation

/-! A tight root raw inequality caps every other outside bare column. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem raw_root_tight_other_contacts_at_most_two
    (ctx : ManyHigh.Context G H) (e : LocalEndpoint.Endpoint G H I)
    (huJ : u ∉ e.J) (hRaw : e.raw ≤ e.floor + (e.totalContacts u - 2))
    (y : Fin 67) (hyJ : y ∉ e.J) (hyu : y ≠ u) :
    e.totalContacts y ≤ 2 := by
  have hFloor := e.floor_le ctx
  have hJRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = ElevenHighThirteen.effective G e.J +
    (∑ z ∈ univ \ e.J, (e.totalContacts z - 2)) at hJRaw
  have huOut : u ∈ univ \ e.J := mem_sdiff.mpr ⟨mem_univ _,huJ⟩
  rw [← sum_erase_add _ (fun z => e.totalContacts z - 2) huOut] at hJRaw
  have hZero : (∑ z ∈ (univ \ e.J).erase u, (e.totalContacts z - 2)) = 0 := by omega
  have hyOut : y ∈ (univ \ e.J).erase u :=
    mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨mem_univ _,hyJ⟩⟩
  have hyLe := single_le_sum (s := (univ \ e.J).erase u)
    (f := fun z => e.totalContacts z - 2) (fun _ _ => Nat.zero_le _) hyOut
  omega

#print axioms raw_root_tight_other_contacts_at_most_two
end Erdos151.Order67.AfterIsolation

/-! The tight four-mark profile makes each omitted nonmark high column exact. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_omitted_nonmark_exact
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hk : e.markCount = 1) (hr : e.retainedLow u = 6) (hd : e.deficit = 4)
    (hRaw : e.raw = 67)
    (y : Fin 67) (hyH : y ∈ H) (hyJ : y ∉ e.J) (hy8 : spokes G H y ≠ 8) :
    bareContacts G (e.J ∩ H) y = 2 ∧ e.retainedLow y = 0 := by
  have hyu : y ≠ u := by intro heq; subst y; exact hy8 hu8
  have hRootLow : e.retainedLow u ≤ e.totalContacts u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hFloor : e.floor = 63 := by simp [LocalEndpoint.Endpoint.floor,hn]
  have hBound : e.raw ≤ e.floor + (e.totalContacts u - 2) := by omega
  have hUpper := raw_root_tight_other_contacts_at_most_two ctx e huJ hBound y hyJ hyu
  have hLower := four_marks_ten_omitted_nonmark_two_high_contacts ctx hH h e huH hu8 huJ hm hn hk hr hd y hyH hyJ hy8
  have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) y
  change e.retainedLow y + bareContacts G (e.J ∩ H) y = e.totalContacts y at hPart
  omega

#print axioms four_marks_ten_omitted_nonmark_exact
end Erdos151.Order67.AfterIsolation

/-! Selected lows only meet omitted marks by bare high edges. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_selected_low_bare_highs_are_omitted_marks
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hk : e.markCount = 1) (hr : e.retainedLow u = 6) (hd : e.deficit = 4)
    (hRaw : e.raw = 67) (l : Fin 67) (hl : l ∈ e.J \ H) :
    (H.filter (Bare G l)) ⊆ e.marks \ e.J ∧ bareContacts G H l ≤ 3 := by
  have hSub : (H.filter (Bare G l)) ⊆ e.marks \ e.J := by
    intro y hy
    obtain ⟨hyH,hly⟩ := mem_filter.mp hy
    have hyJ : y ∉ e.J := by
      intro hyJ
      exact e.independent (mem_sdiff.mp hl).1 hyJ hly.1.ne hly.1
    have hyM : y ∈ e.marks := by
      by_contra hyM
      have hy8 : spokes G H y ≠ 8 := by
        intro hy8
        exact hyM (mem_filter.mpr ⟨hyH,hy8⟩)
      have hZero := (four_marks_ten_omitted_nonmark_exact ctx hH h e huH hu8 huJ hm hn hk hr hd hRaw y hyH hyJ hy8).2
      have hHit : 0 < e.retainedLow y := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,flipBare hly⟩⟩
      omega
    exact mem_sdiff.mpr ⟨hyM,hyJ⟩
  have hMarkPart := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hMarkPart
  change (e.marks \ e.J).card + e.markCount = e.marks.card at hMarkPart
  have hLe := card_le_card hSub
  change bareContacts G H l ≤ (e.marks \ e.J).card at hLe
  exact ⟨hSub,by omega⟩

#print axioms four_marks_ten_selected_low_bare_highs_are_omitted_marks
end Erdos151.Order67.AfterIsolation
