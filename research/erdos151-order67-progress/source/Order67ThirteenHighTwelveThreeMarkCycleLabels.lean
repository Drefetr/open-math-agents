import Order67ThirteenHighTwelveThreeMarkCyclePatterns
import Order67ThirteenHighTwelveMaximumCutLabels
import Order67ThirteenHighTwelveWordCounts

/-! Turn a genuine two-regular five-by-five bare cut into cycle labels on its ten original vertices. -/
namespace Erdos151.Order67.ThreeMarkCycles
open Finset SimpleGraph
open RankTwelveSupport (encodeRow encodeRow_test encodeRow_lt columnCount)
open RankTwelveWord (pop13)
open scoped Classical

private theorem count5 : ∀ n : Fin 32,
    pop13 n.val = ((univ : Finset (Fin 5)).filter (fun j : Fin 5 => n.val.testBit j.val = true)).card := by decide +kernel

private theorem enumerated_contacts {G : SimpleGraph (Fin 67)} {D : Finset (Fin 67)}
    (f : Fin 5 ≃ D) (x : Fin 67) :
    (univ.filter (fun j : Fin 5 => Bare G x (f j).val)).card = bareContacts G D x := by
  let e := f.toEmbedding.trans (Function.Embedding.subtype (fun v => v ∈ D))
  have hD : univ.map e = D := by
    ext v
    constructor
    · rintro hv
      obtain ⟨j,_,rfl⟩ := mem_map.mp hv
      exact (f j).property
    · intro hv
      exact mem_map.mpr ⟨f.symm ⟨v,hv⟩,mem_univ _,by simp [e]⟩
  change _ = (D.filter (Bare G x)).card
  calc
    _ = ((univ.map e).filter (Bare G x)).card := by rw [filter_map,card_map]; rfl
    _ = _ := congrArg (fun A : Finset (Fin 67) => (A.filter (Bare G x)).card) hD

private theorem column_ofFn (m : Fin 5 → ℕ) (j : Fin 5) :
    columnCount (List.ofFn m) j = (univ.filter (fun i : Fin 5 => (m i).testBit j = true)).card := by
  have h := (List.nodup_finRange 5).card_eq_countP (P := fun i => (m i).testBit j = true)
  rw [columnCount,List.ofFn_eq_map,List.countP_map]
  simpa only [Function.comp_def,List.toFinset_finRange,Bool.decide_eq_true] using h.symm

theorem label_two_regular_five_cut {G : SimpleGraph (Fin 67)} (L R : Finset (Fin 67))
    (hLR : Disjoint L R) (hL : L.card = 5) (hR : R.card = 5)
    (dL : ∀ v ∈ L, bareContacts G R v = 2) (dR : ∀ v ∈ R, bareContacts G L v = 2) :
    ∃ (split : Bool) (f : Fin 10 ↪ Fin 67), univ.map f = L ∪ R ∧
      ∀ i, Bare G (f i) (f (step split i)) := by
  let l : Fin 5 ≃ L := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hL)).symm
  let o : Fin 5 ≃ R := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hR)).symm
  let raw (i : Fin 5) := encodeRow (fun j => decide (Bare G (o i).val (l j).val))
  let ρ := Tuple.sort raw
  let t : Fin 5 ≃ R := ρ.trans o
  let m := raw ∘ ρ
  have hBit (i j : Fin 5) : (m i).testBit j = true ↔ Bare G (t i).val (l j).val := by
    simp [m,raw,encodeRow_test,t]
  have hPair (v : ℕ) (hv : v ∈ List.ofFn m) : v ∈ pairMasks := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have hLt : m i < 32 := encodeRow_lt _
    apply two_bit_mask_mem_pairMasks ⟨m i,hLt⟩
    have hCount := count5 ⟨m i,hLt⟩
    change pop13 (m i) = _ at hCount ⊢
    rw [hCount]
    simp only [hBit]
    exact (enumerated_contacts l (t i).val).trans (dR _ (t i).property)
  have hCol (j : Fin 5) : columnCount (List.ofFn m) j = 2 := by
    rw [column_ofFn]
    have hFlip (i : Fin 5) : (m i).testBit j = true ↔ Bare G (l j).val (t i).val :=
      (hBit i j).trans ⟨RankTwelveCrossing.flipBare,RankTwelveCrossing.flipBare⟩
    simp only [hFlip]
    exact (enumerated_contacts t (l j).val).trans (dL _ (l j).property)
  obtain ⟨split,p,hp⟩ := regular_rows_cycle_labels (List.ofFn m) (by simp)
    (Tuple.monotone_sort raw).sortedLE_ofFn.pairwise hPair hCol
  let e : (Fin 5 ⊕ Fin 5) ↪ Fin 67 := {
    toFun := Sum.elim (fun i => (l i).val) (fun i => (t i).val)
    inj' := by
      intro a b he
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (l.injective (Subtype.ext he))
        | inr j =>
          change (l i).val = (t j).val at he
          exact False.elim (Finset.disjoint_left.mp hLR (l i).property (he.symm ▸ (t j).property))
      | inr i =>
        cases b with
        | inl j =>
          change (t i).val = (l j).val at he
          exact False.elim (Finset.disjoint_left.mp hLR (he.symm ▸ (l j).property) (t i).property)
        | inr j => exact congrArg Sum.inr (t.injective (Subtype.ext he)) }
  let g : Fin 10 ↪ Fin 67 := finSumFinEquiv.symm.toEmbedding.trans e
  have gl (j : Fin 5) : g (finSumFinEquiv (.inl j : Fin 5 ⊕ Fin 5)) = (l j).val := by simp [g,e]; rfl
  have gr (j : Fin 5) : g (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5)) = (t j).val := by simp [g,e]; rfl
  have hEdge (a b : Fin 10) (he : edge (List.ofFn m) a b = true) : Bare G (g a) (g b) := by
    obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := 5) (n := 5)).surjective a
    obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := 5) (n := 5)).surjective b
    have vl (j : Fin 5) : (finSumFinEquiv (.inl j : Fin 5 ⊕ Fin 5)).val = j.val := rfl
    have vr (j : Fin 5) : (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5)).val = 5+j.val := rfl
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [edge,vl,i.isLt,j.isLt,show ¬5 ≤ j.val by omega] at he
      | inr j =>
        rw [gl,gr]
        apply RankTwelveCrossing.flipBare
        apply (hBit j i).mp
        fin_cases j <;> simpa [edge,vl,vr,i.isLt] using he
    | inr i =>
      cases v with
      | inl j =>
        rw [gr,gl]
        apply (hBit i j).mp
        fin_cases i <;> simpa [edge,vl,vr,j.isLt] using he
      | inr j => simp [edge,vr] at he
  refine ⟨split,p.trans g,?_,fun i => hEdge _ _ (hp i)⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    change g (p i) ∈ L ∪ R
    obtain ⟨u,hu⟩ := (finSumFinEquiv (m := 5) (n := 5)).surjective (p i)
    rw [← hu]
    cases u with
    | inl j => rw [gl]; exact mem_union_left _ (l j).property
    | inr j => rw [gr]; exact mem_union_right _ (t j).property
  · intro hy
    have onto := Finite.surjective_of_injective p.injective
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨i,hi⟩ := onto (finSumFinEquiv (.inl (l.symm ⟨y,hy⟩) : Fin 5 ⊕ Fin 5))
      exact mem_map.mpr ⟨i,mem_univ _,by change g (p i) = y; rw [hi,gl]; simp⟩
    · obtain ⟨i,hi⟩ := onto (finSumFinEquiv (.inr (t.symm ⟨y,hy⟩) : Fin 5 ⊕ Fin 5))
      exact mem_map.mpr ⟨i,mem_univ _,by change g (p i) = y; rw [hi,gr]; simp⟩

#print axioms label_two_regular_five_cut
end Erdos151.Order67.ThreeMarkCycles
