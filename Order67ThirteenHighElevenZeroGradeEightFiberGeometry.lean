import Order67ThirteenHighElevenZeroGradeEightPure
import Order67AtMostFiveHighCommon

/-! Ordinary private fibers in the bare neighborhood of a grade-eight high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (fiber fiber_private)

open Classical in
theorem rank_eleven_grade_eight_fiber_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hu8 : bareDegree G u = 8) (hu6 : 6 ≤ spokes G H u) :
    let A := bareRow G u
    (∀ x ∉ A, ∃ a ∈ A, G.Adj x a) ∧
    (∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ≠ y → (x ∉ H ∨ y ∉ H) → G.Adj x y) ∧
    (∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 → (∀ x ∈ T, OrdinaryPrivateAt G A a x) →
      G.IsIndepSet T → False) := by
  intro A
  have hA := TwelveHighUpper.bare_row_independent (G := G) u
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hAhi : (A ∩ H).card ≤ 2 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hRet (X I : Finset (Fin 67)) (hXA : X ⊆ A) (hX : X ⊆ I) : X.card ≤ bareContacts G I u :=
    card_le_card (fun x hx => mem_filter.mpr ⟨hX hx,(mem_filter.mp (hXA hx)).2⟩)
  have hReplace (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67))
      (hT : ∀ x ∈ T, OrdinaryPrivateAt G A a x) (hTI : G.IsIndepSet T)
      (hWidthT : (T ∩ H).card + 3 ≤ 2 * T.card) (hSizeT : 2 ≤ T.card) : False := by
    let I := A.erase a ∪ T
    have hDis : Disjoint (A.erase a) T := disjoint_left.mpr fun x hx hy =>
      (hT x hy).1 (mem_of_mem_erase hx)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => (hT y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) h.symm
      · exact (hT x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
      · exact hTI hx hy hne
    have hIC : I.card = 7 + T.card := by
      change (A.erase a ∪ T).card = 7 + T.card
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hA8]
    have hSub : I ∩ H ⊆ (A ∩ H) ∪ (T ∩ H) := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      exact (mem_union.mp hxI).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase h,hxH⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨h,hxH⟩))
    have hCard := (card_le_card hSub).trans (card_union_le _ _)
    have hr := hRet (A.erase a) I (erase_subset _ _) (subset_union_left)
    rw [card_erase_of_mem ha,hA8] at hr
    exact rank_eleven_grade_eight_narrow_start_impossible (u := u) c hAlpha hGrade hI
      (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_contra! hn
    let I := insert x A
    have hI : G.IsIndepSet I := indep_insert_of_misses hA hn
    have hI9 : I.card = 9 := by rw [card_insert_of_notMem hx,hA8]
    have hSub : I ∩ H ⊆ insert x (A ∩ H) := by
      intro y hy
      obtain ⟨hyI,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyI with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨h,hyH⟩)
    have hT := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
    have hR := hRet A I Subset.rfl (subset_insert _ _)
    exact rank_eleven_grade_eight_narrow_start_impossible (u := u) c hAlpha hGrade hI
      (by omega) (by omega) (by omega)
  · intro a ha x y hx hy hxy hLow
    by_contra hn
    let T : Finset (Fin 67) := {x,y}
    have hT : ∀ z ∈ T, OrdinaryPrivateAt G A a z := by
      intro z hz
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hTI : G.IsIndepSet T := indep_insert_of_misses
      (by simp : G.IsIndepSet ({y} : Finset (Fin 67))) (fun z hz => by rw [mem_singleton.mp hz]; exact hn)
    have hT2 : T.card = 2 := card_pair hxy
    have hSmall : (T ∩ H).card ≤ 1 := by
      rcases hLow with hxH | hyH
      · have hSub : T ∩ H ⊆ {y} := by
          intro z hz
          obtain ⟨hzT,hzH⟩ := mem_inter.mp hz
          simp only [T,mem_insert,mem_singleton] at hzT
          exact mem_singleton.mpr (hzT.resolve_left (fun h => hxH (h ▸ hzH)))
        simpa using card_le_card hSub
      · have hSub : T ∩ H ⊆ {x} := by
          intro z hz
          obtain ⟨hzT,hzH⟩ := mem_inter.mp hz
          simp only [T,mem_insert,mem_singleton] at hzT
          exact mem_singleton.mpr (hzT.resolve_right (fun h => hyH (h ▸ hzH)))
        simpa using card_le_card hSub
    exact hReplace a ha T hT hTI (by omega) (by omega)
  · intro a ha T hT3 hPriv hInd
    have h := card_le_card (inter_subset_left : T ∩ H ⊆ T)
    exact hReplace a ha T hPriv hInd (by omega) (by omega)

#print axioms rank_eleven_grade_eight_fiber_geometry
end Erdos151.Order67
