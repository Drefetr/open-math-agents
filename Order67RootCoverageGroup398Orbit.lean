import Order67RootCoverageGroup398

/-! A row-count form of rooted isomorphism, allowing repeated rows. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph)

def swapWeak : outside ≃g outside where
  toEquiv := Equiv.swap 5 6
  map_rel_iff' := by
    intro i j
    have h : ∀ i j : Outside, outside.Adj ((Equiv.swap 5 6) i) ((Equiv.swap 5 6) j) ↔
      outside.Adj i j := by decide +kernel
    exact h i j

private theorem count_codes (rows : Rows) (p : Nat → Bool) :
    (List.ofFn (rootMaskCode ∘ rows)).countP p =
      (univ.filter fun i : Old => p (rootMaskCode (rows i))).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  rfl

theorem iso_of_row_counts {rows canonical : Rows}
    (q : outside ≃g outside) (hMono : Monotone (rootMaskCode ∘ canonical))
    (hCounts : ∀ c : Nat,
      (univ.filter fun i : Old => rootMaskCode ((rows i).map q.toEquiv.toEmbedding) = c).card =
        (univ.filter fun i : Old => rootMaskCode (canonical i) = c).card) :
    ∃ f : graph outside canonical ≃g graph outside rows, f 13 = 13 := by
  obtain ⟨sorted, p, hRows, hSorted⟩ := root_mask_exists_sorted_rows q rows
  have hList : List.ofFn (rootMaskCode ∘ sorted) = List.ofFn (rootMaskCode ∘ canonical) := by
    have hp : (List.ofFn (rootMaskCode ∘ sorted)).Perm (List.ofFn (rootMaskCode ∘ canonical)) := by
      apply List.perm_iff_count.mpr
      intro c
      simp only [List.count, count_codes, beq_iff_eq]
      rw [← hCounts]
      apply card_bij (fun i _ => p.symm i)
      · intro i hi
        have hi' := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hRows, p.apply_symm_apply]
        exact hi'
      · intro i _ j _ hEq
        exact p.symm.injective hEq
      · intro i hi
        have hi' := (mem_filter.mp hi).2
        rw [hRows] at hi'
        exact ⟨p i, mem_filter.mpr ⟨mem_univ _, hi'⟩, p.symm_apply_apply i⟩
    exact hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hSorted) (List.sortedLE_ofFn_iff.mpr hMono)
  have hEq : sorted = canonical := by
    funext i
    apply rootMaskCode_injective
    exact congrFun (List.ofFn_inj.mp hList) i
  subst sorted
  let f := rootMaskFinGraphIso q p hRows
  have hf : f 13 = 13 := rootMaskFinGraphIso_root q p hRows
  exact ⟨f.symm, f.symm_apply_eq.mpr hf.symm⟩

def mixedTriple : Finset Outside := {0, 5, 6}

theorem iso_of_mixed_triple_counts {rows canonical : Rows} (q : outside ≃g outside)
    (hMono : Monotone (rootMaskCode ∘ canonical))
    (hQ : mixedTriple.map q.toEquiv.toEmbedding = mixedTriple)
    (hRow : ∀ i, rows i ⊆ mixedTriple) (hWidth : ∀ i, (rows i).card ≤ 1)
    (hCanonical : ∀ i, canonical i ⊆ mixedTriple) (hCanWidth : ∀ i, (canonical i).card ≤ 1)
    (hAtt : ∀ j ∈ mixedTriple, attachments rows univ j = attachments canonical univ (q j)) :
    ∃ f : graph outside canonical ≃g graph outside rows, f 13 = 13 := by
  let moved : Rows := fun i => (rows i).map q.toEquiv.toEmbedding
  have hSub (i : Old) : moved i ⊆ mixedTriple := by
    change (rows i).map q.toEquiv.toEmbedding ⊆ mixedTriple
    rw [← hQ]
    exact map_subset_map.mpr (hRow i)
  have hMWidth (i : Old) : (moved i).card ≤ 1 := by simpa [moved] using hWidth i
  have hMoved (j : Outside) (hj : j ∈ mixedTriple) : attachments moved univ j = attachments canonical univ j := by
    obtain ⟨k, rfl⟩ := q.toEquiv.surjective j
    have hk : k ∈ mixedTriple := by
      rw [← hQ] at hj
      obtain ⟨y, hy, he⟩ := mem_map.mp hj
      exact q.injective he ▸ hy
    have heq : (univ.filter fun i : Old => q k ∈ moved i) = univ.filter (fun i : Old => k ∈ rows i) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        obtain ⟨x, hx, he⟩ := mem_map.mp hi
        exact q.injective he ▸ hx
      · intro hi
        exact mem_map.mpr ⟨k, hi, rfl⟩
    change (univ.filter fun i : Old => q k ∈ moved i).card = attachments canonical univ (q k)
    rw [heq]
    exact hAtt k hk
  have hSingleton (r : Rows) (hR : ∀ i, (r i).card ≤ 1) (j : Outside) :
      (univ.filter fun i : Old => r i = {j}).card = attachments r univ j := by
    unfold attachments
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hEq
      rw [hEq]
      exact mem_singleton_self j
    · intro hj
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa using hR i)).symm
  have hEmpty (r : Rows) (hR : ∀ i, (r i).card ≤ 1) (hSub : ∀ i, r i ⊆ mixedTriple) :
      (univ.filter fun i : Old => r i = ∅).card = 5 - ∑ j ∈ mixedTriple, attachments r univ j := by
    rw [← attachment_cut]
    have hSum : (∑ i : Old, (r i ∩ mixedTriple).card) = (univ.filter (fun i : Old => r i ≠ ∅)).card := by
      simp_rw [show ∀ i, r i ∩ mixedTriple = r i from fun i => inter_eq_left.mpr (hSub i)]
      calc
        _ = ∑ i : Old, (if r i ≠ ∅ then 1 else 0) := by
          apply sum_congr rfl
          intro i _
          split
          · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr ‹r i ≠ ∅›)
            have hw := hR i
            omega
          · simp_all
        _ = _ := by rw [← sum_filter]; simp
    rw [hSum]
    have hCompl : (univ : Finset Old) \ (univ.filter fun i : Old => r i ≠ ∅) = univ.filter (fun i : Old => r i = ∅) := by
      ext i
      simp
    rw [← hCompl, old_part_card]
  have hForm (r : Finset Outside) (hr : r ⊆ mixedTriple) (hw : r.card ≤ 1) :
      r = ∅ ∨ ∃ j ∈ mixedTriple, r = {j} := by
    by_cases hN : r.Nonempty
    · obtain ⟨j, hj⟩ := hN
      exact Or.inr ⟨j, hr hj, (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa using hw)).symm⟩
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hN)
  apply iso_of_row_counts q hMono
  intro c
  change (univ.filter fun i : Old => rootMaskCode (moved i) = c).card =
    (univ.filter fun i : Old => rootMaskCode (canonical i) = c).card
  by_cases hc : c = rootMaskCode (∅ : Finset Outside)
  · subst c
    simp only [rootMaskCode_injective.eq_iff]
    rw [hEmpty moved hMWidth hSub, hEmpty canonical hCanWidth hCanonical, sum_congr rfl hMoved]
  · by_cases hs : ∃ j ∈ mixedTriple, c = rootMaskCode ({j} : Finset Outside)
    · obtain ⟨j, hj, rfl⟩ := hs
      simp only [rootMaskCode_injective.eq_iff]
      rw [hSingleton moved hMWidth, hSingleton canonical hCanWidth, hMoved j hj]
    · have hFalse (r : Rows) (hR : ∀ i, (r i).card ≤ 1) (hSub : ∀ i, r i ⊆ mixedTriple) :
          (univ.filter fun i : Old => rootMaskCode (r i) = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi' := (mem_filter.mp hi).2
        rcases hForm (r i) (hSub i) (hR i) with he | ⟨j, hj, he⟩
        · exact hc (he ▸ hi'.symm)
        · exact hs ⟨j, hj, he ▸ hi'.symm⟩
      rw [hFalse moved hMWidth hSub, hFalse canonical hCanWidth hCanonical]

end Erdos151.Order67.RootCoverageGroup398
