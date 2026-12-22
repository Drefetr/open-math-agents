import Order67ThirteenHighElevenZeroGradeEightLowNear

/-! The seven-spoke row at grade at most eight forces a narrow independent nine-set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts oneContact enlargesIn induced_local_of_no_enlargement
  induced_incidence_bound sum_fiber_sizes fiber_card_le_two)

open Classical in
theorem rank_eleven_grade_eight_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) : False := by
  apply rank_eleven_grade_eight_six_spokes_impossible c hH hAlpha hGrade
  intro u hu
  by_contra! hn
  let C := (lows H).filter (Bare G u)
  have hC7 : C.card = 7 := by
    change C.card ≥ 7 at hn
    have h := hSp u hu
    change C.card ≤ 7 at h
    omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCA : C ⊆ bareRow G u := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hCI : G.IsIndepSet C := fun x hx y hy hne =>
    TwelveHighUpper.bare_row_independent (G := G) u (hCA hx) (hCA hy) hne
  have hContact {I : Finset (Fin 67)} : (C ∩ I).card ≤ ordinaryContacts G I u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hxI, (mem_filter.mp hxC).2.1⟩
  have hNo : ¬ enlargesIn G C (lows H) := by
    rintro ⟨I,hIL,hI,hIcard,hLost⟩
    have hSplit := card_inter_add_card_sdiff C I
    have hKeep := hContact (I := I)
    exact rank_eleven_grade_eight_no_low_eight_near_high c hAlpha hGrade hu hI
      (by omega) hIL (by omega)
  obtain ⟨hDom,hFib⟩ := induced_local_of_no_enlargement hCI hCL hNo
  have hInc := induced_incidence_bound hCI hCL hDom
  have hLow : (lows H).card = 54 := by
    simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  rw [hLow,hC7] at hInc
  have hPriv : (oneContact G C (lows H \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    have h := sum_le_sum (s := C) (fun a ha => fiber_card_le_two c.fourFree (hFib a ha))
    simpa [hC7] using h
  have hNoSafe : ¬ ∃ X : Finset (Fin 67), 14 ≤ X.card ∧ Safe G X :=
    fun ⟨X,hX,hS⟩ => by have := c.no14 X hS; omega
  have hDeg : (∑ a ∈ C, G.degree a) ≤ 91 := by
    simpa [hC7] using (sum_le_sum (s := C)
      (fun a _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe a))
  have hSplit : (∑ a ∈ C, ordinaryContacts G (lows H) a) +
      (∑ a ∈ C, ordinaryContacts G H a) = ∑ a ∈ C, G.degree a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
  have hSwap : (∑ a ∈ C, ordinaryContacts G H a) = ∑ v ∈ H, ordinaryContacts G C v := by
    calc
      _ = ∑ a ∈ C, (H.bipartiteAbove G.Adj a).card := by simp [ordinaryContacts,bipartiteAbove]
      _ = ∑ v ∈ H, (C.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        congr 1
        ext a
        simp [bipartiteBelow,G.adj_comm v a]
  rw [hSwap] at hSplit
  have hu7 : 7 ≤ ordinaryContacts G C u := by simpa [hC7] using (hContact (I := C))
  have hus := sum_erase_add H (ordinaryContacts G C) hu
  let S := (H.erase u).filter (fun x => 0 < ordinaryContacts G C x)
  have hS : S.card ≤ ∑ v ∈ H.erase u, ordinaryContacts G C v := by
    rw [← sum_filter_add_sum_filter_not (s := H.erase u) (p := fun x => 0 < ordinaryContacts G C x)]
    have h := sum_le_sum (s := S) (f := fun _ => 1)
      (fun x hx => (mem_filter.mp hx).2)
    simp only [sum_const,smul_eq_mul] at h
    change S.card * 1 ≤ ∑ x ∈ (H.erase u).filter (fun x => 0 < ordinaryContacts G C x), ordinaryContacts G C x at h
    rw [Nat.mul_one] at h
    omega
  let M := (H.erase u) \ S
  have hM : 4 ≤ M.card := by
    have h := card_sdiff_add_card_eq_card (filter_subset (fun x => 0 < ordinaryContacts G C x) (H.erase u))
    change M.card + S.card = (H.erase u).card at h
    rw [card_erase_of_mem hu,hH] at h
    omega
  have hMiss (v : Fin 67) (hv : v ∈ M) (a : Fin 67) (ha : a ∈ C) : ¬ G.Adj v a := by
    intro hn
    have hp : 0 < ordinaryContacts G C v := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hn⟩⟩
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hp⟩)
  obtain ⟨x,hx,y,hy,hxy,hn⟩ : ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    obtain ⟨Q,hQM,hQ4⟩ := exists_subset_card_eq hM
    exact c.fourFree Q ⟨fun x hx y hy hne => h x (hQM hx) y (hQM hy) hne,hQ4⟩
  have hxH := mem_of_mem_erase (mem_sdiff.mp hx).1
  have hyH := mem_of_mem_erase (mem_sdiff.mp hy).1
  have hxC : x ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hxH
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hyH
  let I := insert x (insert y C)
  have hI : G.IsIndepSet I := indep_insert_of_misses
    (indep_insert_of_misses hCI (hMiss y hy)) (fun a ha =>
      (mem_insert.mp ha).elim (fun h => h ▸ hn) (hMiss x hx a))
  have hI9 : I.card = 9 := by
    change (insert x (insert y C)).card = 9
    rw [card_insert_of_notMem (by simp [hxy,hxC]),card_insert_of_notMem hyC,hC7]
  have hWidth : (I ∩ H).card ≤ 2 := by
    refine (card_le_card (show I ∩ H ⊆ {x,y} from ?_)).trans (card_pair hxy).le
    intro a ha
    obtain ⟨haI,haH⟩ := mem_inter.mp ha
    simp only [I,mem_insert] at haI
    rcases haI with rfl | rfl | h
    · simp
    · simp
    · exact ((mem_sdiff.mp (hCL h)).2 haH).elim
  exact rank_eleven_grade_eight_no_nine_with_two_highs c hAlpha hGrade hI hI9 hWidth

#print axioms rank_eleven_grade_eight_impossible
end Erdos151.Order67
