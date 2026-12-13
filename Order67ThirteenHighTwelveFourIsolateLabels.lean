import Order67ThirteenHighTwelveThreeMarkUnmarkedWord

/-! Label four bare-isolated highs, placing the actual marks first. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem four_bare_isolates_have_nine_core {G : SimpleGraph (Fin 67)} {H M Z : Finset (Fin 67)}
    (hH : H.card=13) (hMZ : M ⊆ Z) (hZH : Z ⊆ H) (h1 : 1 ≤ M.card) (h3 : M.card ≤ 3)
    (h4 : 4 ≤ Z.card) (hIso : ∀ z ∈ Z, ∀ y ∈ H, ¬ Bare G z y) :
    ∃ (k : Fin 1897) (e : Fin 13 ↪ Fin 67) (F : SimpleGraph (Fin 13)),
      univ.map e = H ∧ e 9 ∈ M ∧
      (∀ i : Fin 13, e i ∈ M → 9 ≤ i.val ∧ i.val < 12) ∧
      (∀ i : Fin 13, 9 ≤ i.val → e i ∈ Z) ∧
      (∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) ∧
      RowsFor (fun i => row (nineConeRows (nineCoreRows k) 0) i) F := by
  obtain ⟨P,hMP,hPZ,hP4⟩ := exists_subsuperset_card_eq hMZ (by omega : M.card ≤ 4) h4
  have hPH := hPZ.trans hZH
  let B : SimpleGraph (Fin 67) :=
    { Adj := Bare G
      symm := ⟨fun _ _ => RankTwelveCrossing.flipBare⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hBB (i j : Fin 67) : Bare B i j ↔ Bare G i j :=
    ⟨fun h => h.1, fun h => ⟨h,fun ⟨z,hi,hj⟩ => h.2 ⟨z,hi.1,hj.1⟩⟩⟩
  have hi : B.IsIndepSet P := fun x hx y hy _ => hIso x (hPZ hx) y (hPH hy)
  have h9 : (H \ P).card=9 := by rw [card_sdiff_of_subset hPH,hH,hP4]
  obtain ⟨k,o,ho,hB⟩ := HighCut.label_bare_cut (G := B) h9 atlasGraphAtNine every_triangle_free_fin9_is_atlas_representative
  let hw : 9+4=13 := by decide
  have hPI : P ∩ H = P := inter_eq_left.mpr hPH
  obtain ⟨m,e,_,hm,hImg,hAdj,hOut,hIn,_,hPre,_⟩ := sorted_marked_incidence_cut
    hw (hPI.symm ▸ hP4) hi (hPI.symm ▸ hMP) (fun x hx => hIso x (hMZ hx)) ho hB
  have heH (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have heZ (j : Fin 4) : e (insideLabel hw j) ∈ Z := hPZ (mem_inter.mp (hIn j)).1
  have hZero (j : Fin 4) : m j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro l
    rw [Nat.zero_testBit]
    by_cases hl : l<9
    · let i : Fin 9 := ⟨l,hl⟩
      apply Bool.eq_false_iff.mpr
      intro hb
      have hc : (indexedCut hw (atlasGraphAtNine k) m).Adj (insideLabel hw j) (cutIndex hw (.inl i)) := by
        change (cutGraph _ m).Adj ((cutIndex hw).symm ((cutIndex hw) (.inr j))) ((cutIndex hw).symm ((cutIndex hw) (.inl i)))
        simpa only [Equiv.symm_apply_apply] using (show (cutGraph (atlasGraphAtNine k) m).Adj (.inr j) (.inl i) from hb)
      exact hIso _ (heZ j) _ (heH _) ((hAdj _ _).mp hc).1
    · exact Nat.testBit_lt_two_pow ((hm j).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤l)))
  refine ⟨k,e,indexedCut hw (atlasGraphAtNine k) m,hImg,(hPre 0).mpr h1,?_,?_,?_,?_⟩
  · intro i him
    obtain ⟨a,rfl⟩ := (cutIndex hw).surjective i
    cases a with
    | inl j =>
      rw [hOut] at him
      have hj : o j ∈ H \ P := ho ▸ mem_map.mpr ⟨j,mem_univ _,rfl⟩
      exact ((mem_sdiff.mp hj).2 (hMP him)).elim
    | inr j =>
      have hp := (hPre j).mp him
      change 9 ≤ 9+j.val ∧ 9+j.val < 12
      omega
  · intro i hh
    obtain ⟨a,rfl⟩ := (cutIndex hw).surjective i
    cases a with
    | inl j => change 9 ≤ j.val at hh; exact (Nat.not_le_of_lt j.isLt hh).elim
    | inr j => exact heZ j
  · exact fun i j => (hAdj i j).trans (hBB _ _)
  · apply cutWords_correct
    · exact nine_core_rows_correct k
    · intro j
      rw [hZero]
      fin_cases j <;> rfl

#print axioms four_bare_isolates_have_nine_core
end Erdos151.Order67.RankTwelveSupport
