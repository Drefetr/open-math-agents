import Order67ThirteenHighTenBareEightSpokesSix
import Order67TwelveHighTenInitialFoundation
import Order67PrivateGroups

/-! Low eight-set support lemmas for the grade-at-most-eight branch. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_card_le_two fiber_private oneContact ordinaryContacts
  sum_fiber_sizes swap_two)
open ElevenHighThirteen (lows)
open Erdos151.Order67.ThirteenHighTen
open Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem grade_eight_bare_sum_cap
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 8)
    (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5*I.card+3*(I∩H).card := by
  have hHighSum : (∑ v ∈ I∩H, bareDegree G v) ≤ 8*(I∩H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I∩H) (fun v hv => hHigh v (mem_inter.mp hv).2)
  have hLowSum : (∑ v ∈ I\H, bareDegree G v) ≤ 5*(I\H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I\H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hSplit := sum_sdiff (f := bareDegree G) (show I∩H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_sdiff_add_card_inter I H
  omega

private theorem effective_le_bare_sum {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    AtMostFiveHigh.effective G I ≤ ∑ v ∈ I, bareDegree G v := by
  have h := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = AtMostFiveHigh.effective G I + _ at h
  omega

/-- An independent low eight-set cannot retain five bare spokes of a high. -/
theorem low_eight_no_five_spokes
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hJL : J ⊆ lows H) {u : Fin 67} (huH : u ∈ H)
    (hKeep : 5 ≤ bareContacts G J u) : False := by
  have hLow : ∀ v ∉ H, bareDegree G v ≤ 5 := ctx.lowGrade
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    have hSafe := Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree v
    have h := ctx.no14 (G.neighborFinset v) hSafe
    simpa using h
  have hDomLow : ∀ x ∉ J, x ∈ lows H → ∃ a ∈ J, G.Adj x a := by
    intro x hxJ hxL
    by_contra hmiss
    push Not at hmiss
    have hIns : G.IsIndepSet (↑(insert x J) : Set (Fin 67)) := by
      simpa using indep_insert_of_misses hJ hmiss
    have hInsLow : insert x J ⊆ lows H := insert_subset hxL hJL
    have hIns9 : (insert x J).card = 9 := by rw [card_insert_of_notMem hxJ,hJ8]
    exact (by omega : ¬ (insert x J).card ≤ 8)
      (ElevenHighThirteen.ten_low_independence_le_eight_of_low_grades ctx.fourFree ctx.no14 hAlpha
        hLow hIns hInsLow)
  have hDomHigh : ∀ x ∉ J, x ∈ H → ∃ a ∈ J, G.Adj x a := by
    intro x hxJ hxH
    by_contra hmiss
    push Not at hmiss
    have hIns : G.IsIndepSet (↑(insert x J) : Set (Fin 67)) := by
      simpa using indep_insert_of_misses hJ hmiss
    have hIns9 : (insert x J).card = 9 := by rw [card_insert_of_notMem hxJ,hJ8]
    have hWidth : ((insert x J)∩H).card ≤ 1 := by
      have hsub : (insert x J)∩H ⊆ {x} := by
        intro z hz
        obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzI with rfl | hzJ
        · exact mem_singleton_self _
        · exact absurd hzH ((mem_sdiff.mp (hJL hzJ)).2)
      exact card_le_card hsub |>.trans_eq (card_singleton x)
    have hRaw9 := grade_eight_bare_sum_cap hLow hGrade (insert x J)
    have hNonlocal : ¬ OrdinaryLocal G (insert x J) := by
      intro hLoc
      have hFloor := effective_floor_at_local_nine ctx.fourFree ctx.no14 hIns hLoc hIns9
      have hEff := effective_le_bare_sum hIns
      have hFloor' : 52 ≤ ∑ v ∈ univ \ insert x J, min (bareContacts G (insert x J) v) 2 := hFloor
      change (∑ v ∈ univ \ insert x J, min (bareContacts G (insert x J) v) 2) ≤
        ∑ v ∈ insert x J, bareDegree G v at hEff
      omega
    obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hIns hNonlocal
    have hK10 : K.card = 10 := by rw [hStep.size,hIns9]
    have hKLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
    have hKFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hK hKLocal hK10
    have hKFloor' : 63 ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := hKFloor
    have hKWidth : (K∩H).card ≤ 4 := by
      have hStepWidth := AtMostFiveHigh.step_high_bound (H := H) hStep
      have hxIH : x ∈ insert x J ∩ H := mem_inter.mpr ⟨mem_insert_self x J,hxH⟩
      have hInsWidth : 1 ≤ (insert x J ∩ H).card := one_le_card.mpr ⟨x,hxIH⟩
      calc
        (K∩H).card ≤ (insert x J ∩ H).card + 2 := hStepWidth
        _ ≤ 1 + 2 := by omega
        _ ≤ 4 := by omega
    have hKRaw := grade_eight_bare_sum_cap hLow hGrade K
    have hKEff := effective_le_bare_sum hK
    change (∑ v ∈ univ \ K, min (bareContacts G K v) 2) ≤
      ∑ v ∈ K, bareDegree G v at hKEff
    omega
  have hDom : ∀ x ∉ J, ∃ a ∈ J, G.Adj x a := by
    intro x hx
    by_cases hxH : x∈H
    · exact hDomHigh x hx hxH
    · exact hDomLow x hx (mem_sdiff.mpr ⟨mem_univ _,hxH⟩)
  have hPrivAdj {a x y : Fin 67} (ha : a∈J)
      (hx : OrdinaryPrivateAt G J a x) (hy : OrdinaryPrivateAt G J a y)
      (hxy : x ≠ y) : G.Adj x y := by
    by_contra hNot
    let I := insert x (insert y (J.erase a))
    obtain ⟨hI,hSize⟩ := swap_two hJ ha hx hy hxy hNot
    have hI9 : I.card=9 := by dsimp [I]; rw [hSize,hJ8]
    have hWidth : (I∩H).card≤2 := by
      have hsub : I∩H ⊆ {x,y} := by
        intro z hz
        obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
        dsimp [I] at hzI
        rcases mem_insert.mp hzI with rfl | hzI
        · exact mem_insert_self _ _
        rcases mem_insert.mp hzI with rfl | hzJ
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact absurd hzH ((mem_sdiff.mp (hJL (mem_of_mem_erase hzJ))).2)
      exact card_le_card hsub |>.trans (by simp [hxy])
    have hRaw9 := grade_eight_bare_sum_cap hLow hGrade I
    have hNonlocal : ¬ OrdinaryLocal G I := by
      intro hLoc
      have hFloor := effective_floor_at_local_nine ctx.fourFree ctx.no14 hI hLoc hI9
      have hEff := effective_le_bare_sum hI
      have hFloor' : 52 ≤ ∑ v ∈ univ \ I, min (bareContacts G I v) 2 := hFloor
      change (∑ v ∈ univ \ I, min (bareContacts G I v) 2) ≤
        ∑ v ∈ I, bareDegree G v at hEff
      omega
    obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
    have hK10 : K.card=10 := by rw [hStep.size,hI9]
    have hKLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
    have hKFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hK hKLocal hK10
    have hKFloor' : 63 ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := hKFloor
    have hKWidth : (K∩H).card≤4 := by
      have hStepWidth := AtMostFiveHigh.step_high_bound (H := H) hStep
      calc
        (K∩H).card ≤ (I∩H).card + 2 := hStepWidth
        _ ≤ 2 + 2 := by omega
    have hKRaw := grade_eight_bare_sum_cap hLow hGrade K
    have hKEff := effective_le_bare_sum hK
    change (∑ v ∈ univ \ K, min (bareContacts G K v) 2) ≤
      ∑ v ∈ K, bareDegree G v at hKEff
    omega
  have hPriv : (oneContact G J (univ\J)).card ≤ 16 := by
    rw [← sum_fiber_sizes]
    have hFib (a : Fin 67) (ha : a∈J) : (fiber G J (univ\J) a).card ≤ 2 := by
      apply fiber_card_le_two ctx.fourFree
      intro x hx y hy hxy
      exact hPrivAdj ha
        (fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2)
        (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2) hxy
    simpa [hJ8] using sum_le_sum (s := J) hFib
  have hOneContact := ordinary_private_card_add_degree_sum hJ hDom
  change (∑ v ∈ J, G.degree v) + (oneContact G J (univ\J)).card =
      2*(67-J.card)+∑ v ∈ univ\J, ((J.filter (G.Adj v)).card-2) at hOneContact
  have huJ : u∉J := fun h => (mem_sdiff.mp (hJL h)).2 huH
  have hEx := single_le_sum (s := univ\J) (f := fun v => (J.filter (G.Adj v)).card-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hContacts : 5 ≤ (J.filter (G.Adj u)).card := by
    have hsub : J.filter (Bare G u) ⊆ J.filter (G.Adj u) := fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
    exact hKeep.trans (card_le_card hsub)
  have hDeg := sum_le_sum (s := J) (fun v hv => hDegree v)
  simp only [sum_const,smul_eq_mul,hJ8] at hDeg
  have hEffLower : 17 ≤ (oneContact G J (univ\J)).card := by omega
  omega

end Erdos151.Order67.RankTenLowDegreeLuna
