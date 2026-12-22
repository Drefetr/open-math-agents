import Order67TenAnchorElevenResidue

/-! At the baseline of a size-two group, every edge of the tight eleven-vertex residue is nonbare. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem ten_anchor_eleven_baseline_geometry {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hTwo : (privateGroup (G := G) I a).card = 2)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 3) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    let S := R \ T
    T.card = 8 ∧ S.card = 3 ∧ G.IsClique (S : Set (Fin 67)) ∧
      (∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) ∧ ∀ x ∈ R, ∀ y ∈ R, ¬ Bare G x y := by
  classical
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let S := R \ T
  let K := G.induce (T : Set (Fin 67))
  let f : K ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hTsub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hAlpha := ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hTwo
  change ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 2 at hAlpha
  have hSmall := card_le_eight_of_independent_two hG hAlpha
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 11 at hR
  change crossContacts (G := G) I R a = 3 at hCross
  have hEight : T.card = 8 := by omega
  obtain ⟨hS, hCl, hNoCross, hTedges⟩ := ten_anchor_eleven_residue_partition
    hG hNo14 hI hSize hR hEdges hTsub hEight hAlpha
  have hInd (V : Finset T) (hV : K.IsIndepSet V) : V.card ≤ 2 := by
    let W := V.map f.toEmbedding
    have hW : G.IsIndepSet W := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hV hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : W ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact i.property
    simpa [W] using hAlpha W hSub hW
  have hMin (x : Fin 67) (hx : x ∈ T) : 4 ≤ (T.filter (G.Adj x)).card := by
    rw [← induced_degree_eq_card_filter G T ⟨x, hx⟩]
    exact eight_degree_of_independent_two K (by simpa using hEight) (hG.comap f.isContained) hInd ⟨x, hx⟩
  have hDegrees (x : Fin 67) (hx : x ∈ T) : (T.filter (G.Adj x)).card = 4 := by
    have hLedger := residue_internal_degree_sum G T
    have hConst : (∑ _y ∈ T, (4 : Nat)) = 2 * (G.induce (T : Set (Fin 67))).edgeFinset.card := by
      rw [sum_const, smul_eq_mul, hEight, hTedges]
    exact ((sum_eq_sum_iff_of_le hMin).mp (hConst.trans hLedger.symm) x hx).symm
  refine ⟨hEight, hS, hCl, hNoCross, ?_⟩
  intro x hx y hy hb
  by_cases hxT : x ∈ T
  · by_cases hyT : y ∈ T
    · let N := (T.filter (G.Adj x)).erase y
      have hN : N.card = 3 := by
        change ((T.filter (G.Adj x)).erase y).card = 3
        rw [card_erase_of_mem (mem_filter.mpr ⟨hyT, hb.1⟩), hDegrees x hxT]
      have hNmiss (u : Fin 67) (hu : u ∈ N) : ¬ G.Adj y u := fun h =>
        hb.2 ⟨u, (mem_filter.mp (mem_of_mem_erase hu)).2.symm, h.symm⟩
      have hNClique : G.IsClique (N : Set (Fin 67)) := by
        intro u hu v hv hne
        by_contra hMissing
        let W : Finset (Fin 67) := {y, u, v}
        have hWT : W ⊆ T := insert_subset hyT (insert_subset (mem_filter.mp (mem_of_mem_erase hu)).1
          (singleton_subset_iff.mpr (mem_filter.mp (mem_of_mem_erase hv)).1))
        have hWInd : G.IsIndepSet W := by
          intro i hi j hj hne' hij
          simp only [mem_coe, W, mem_insert, mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            first | exact hne' rfl | exact hMissing hij | exact hMissing hij.symm |
              exact hNmiss _ hu hij | exact hNmiss _ hu hij.symm | exact hNmiss _ hv hij | exact hNmiss _ hv hij.symm
        have hCard : W.card = 3 := by simp [W, hne, (mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm]
        have hc := hAlpha W hWT hWInd
        rw [hCard] at hc
        omega
      have hTri : G.IsNClique 3 N := ⟨hNClique, hN⟩
      exact hG _ (hTri.insert (a := x) (fun u hu => (mem_filter.mp (mem_of_mem_erase hu)).2))
    · exact hNoCross y (mem_sdiff.mpr ⟨hy, hyT⟩) x hxT hb.1.symm
  · have hxS : x ∈ S := mem_sdiff.mpr ⟨hx, hxT⟩
    by_cases hyT : y ∈ T
    · exact hNoCross x hxS y hyT hb.1
    · have hyS : y ∈ S := mem_sdiff.mpr ⟨hy, hyT⟩
      have hNot : ¬ S ⊆ ({x, y} : Finset (Fin 67)) := by
        intro h
        have hc := card_le_card h
        rw [hS, show ({x, y} : Finset (Fin 67)).card = 2 by simp [hb.1.ne]] at hc
        omega
      obtain ⟨z, hzS, hz⟩ := not_subset.mp hNot
      have hzx : z ≠ x := fun he => hz (by simp [he])
      have hzy : z ≠ y := fun he => hz (by simp [he])
      exact hb.2 ⟨z, hCl hzS hxS hzx, hCl hzS hyS hzy⟩

end Erdos151.Order67
