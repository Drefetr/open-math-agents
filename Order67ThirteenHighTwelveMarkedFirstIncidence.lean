import Order67ThirteenHighTwelveMarkedCutPrefix

/-! Place every genuine mark before all unmarked selected highs, including unmarked zero rows. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

theorem sorted_marked_incidence_cut {r w : ℕ} {G : SimpleGraph (Fin 67)} {H I M : Finset (Fin 67)}
    (hw : r+w=13) (hW : (I ∩ H).card = w) (hI : G.IsIndepSet I)
    (hSub : M ⊆ I ∩ H) (hIso : ∀ x ∈ M, ∀ y ∈ H, ¬ G.Adj x y)
    {B : SimpleGraph (Fin r)} {o : Fin r ↪ Fin 67} (hO : univ.map o = H \ I)
    (hB : ∀ i j, B.Adj i j ↔ Bare G (o i) (o j)) :
    ∃ (m : Fin w → ℕ) (e : Fin 13 ↪ Fin 67), Monotone m ∧ (∀ j, m j < 2^r) ∧
      univ.map e = H ∧ (∀ i j, (indexedCut hw B m).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i : Fin r, e (cutIndex hw (.inl i)) = o i) ∧
      (∀ j, e (insideLabel hw j) ∈ I ∩ H) ∧
      (∀ x ∈ I ∩ H, ∃ j, e (insideLabel hw j) = x) ∧
      (∀ j, e (insideLabel hw j) ∈ M ↔ j.val < M.card) ∧ (∀ j : Fin w, j.val < M.card → m j = 0) := by
  let T := I ∩ H
  let f : Fin w ≃ T := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hW)).symm
  let raw (j : Fin w) := encodeRow (fun i => decide (Bare G (f j) (o i)))
  let tag (j : Fin w) := if (f j).val ∈ M then 0 else raw j + 1
  let ρ := Tuple.sort tag
  let m := raw ∘ ρ
  let v (j : Fin w) := (f (ρ j)).val
  have hv (j) : v j ∈ T := (f (ρ j)).property
  have ho (i) : o i ∈ H \ I := hO ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hRawZero (j : Fin w) (hz : (f j).val ∈ M) : raw j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < r
    · let i : Fin r := ⟨k,hk⟩
      change (encodeRow (fun i => decide (Bare G (f j) (o i)))).testBit i.val = _
      rw [encodeRow_test,Nat.zero_testBit]
      exact decide_eq_false (fun hBare => hIso _ hz _ (mem_sdiff.mp (ho i)).1 hBare.1)
    · have hp := (encodeRow_lt (fun i : Fin r => decide (Bare G (f j) (o i)))).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ k))
      simp [raw,Nat.testBit_lt_two_pow hp]
  have hPred (j : Fin w) : (tag j)-1 = raw j := by
    by_cases hz : (f j).val ∈ M
    · simp [tag,hz,hRawZero j hz]
    · simp [tag,hz]
  have hOrder : Monotone (tag ∘ ρ) := Tuple.monotone_sort tag
  have hMon : Monotone m := by
    intro i j hij
    change raw (ρ i) ≤ raw (ρ j)
    rw [← hPred,← hPred]
    exact Nat.sub_le_sub_right (hOrder hij) 1
  let g : (Fin r ⊕ Fin w) ↪ Fin 67 := {
    toFun := Sum.elim o v
    inj' := by
      intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (o.injective h)
        | inr j =>
          change o i = v j at h
          exact False.elim ((mem_sdiff.mp (ho i)).2 (h.symm ▸ (mem_inter.mp (hv j)).1))
      | inr i =>
        cases b with
        | inl j =>
          change v i = o j at h
          exact False.elim ((mem_sdiff.mp (ho j)).2 (h ▸ (mem_inter.mp (hv i)).1))
        | inr j => exact congrArg Sum.inr (ρ.injective (f.injective (Subtype.ext h))) }
  let e := (cutIndex hw).symm.toEmbedding.trans g
  have hL (i : Fin r) : e (cutIndex hw (.inl i)) = o i := by simp [e,g]; rfl
  have hR (j : Fin w) : e (insideLabel hw j) = v j := by simp [insideLabel,e,g]; rfl
  have hOnto (x : Fin 67) (hx : x ∈ T) : ∃ j, e (insideLabel hw j) = x := by
    refine ⟨ρ.symm (f.symm ⟨x,hx⟩),?_⟩
    rw [hR]
    simp [v]
  let inc : Fin w ↪ Fin 67 := ⟨v,fun _ _ he => ρ.injective (f.injective (Subtype.ext he))⟩
  let Z := univ.filter (fun j : Fin w => (tag ∘ ρ) j = 0)
  have hz (j : Fin w) : (tag ∘ ρ) j = 0 ↔ v j ∈ M := by simp [tag,v]
  have hZ : Z.map inc = M := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact (hz j).mp (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j,hj⟩ := hOnto x (hSub hx)
      rw [hR] at hj
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hz j).mpr (hj.symm ▸ hx)⟩,hj⟩
  have hCard : Z.card = M.card := by rw [← hZ,card_map]
  have hPre (j : Fin w) : e (insideLabel hw j) ∈ M ↔ j.val < M.card := by
    rw [hR,← hz,← hCard]
    exact sorted_zero_positions hOrder j
  refine ⟨m,e,hMon,fun j => encodeRow_lt _,?_,?_,hL,fun j => (hR j).symm ▸ hv j,hOnto,hPre,?_⟩
  · ext x
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      obtain ⟨a,rfl⟩ := (cutIndex hw).surjective i
      cases a with
      | inl j => exact (hL j).symm ▸ (mem_sdiff.mp (ho j)).1
      | inr j => exact (hR j).symm ▸ (mem_inter.mp (hv j)).2
    · intro hx
      by_cases hi : x ∈ I
      · obtain ⟨j,hj⟩ := hOnto x (mem_inter.mpr ⟨hi,hx⟩)
        exact mem_map.mpr ⟨_,mem_univ _,hj⟩
      · have hxO : x ∈ univ.map o := hO.symm ▸ mem_sdiff.mpr ⟨hx,hi⟩
        obtain ⟨j,_,rfl⟩ := mem_map.mp hxO
        exact mem_map.mpr ⟨_,mem_univ _,hL j⟩
  · have hBit (i : Fin r) (j : Fin w) : (m j).testBit i = true ↔ Bare G (v j) (o i) := by
      change (encodeRow (fun k => decide (Bare G (v j) (o k)))).testBit i = true ↔ _
      rw [encodeRow_test,decide_eq_true_eq]
    intro i j
    obtain ⟨a,rfl⟩ := (cutIndex hw).surjective i
    obtain ⟨b,rfl⟩ := (cutIndex hw).surjective j
    change (cutGraph B m).Adj ((cutIndex hw).symm ((cutIndex hw) a)) ((cutIndex hw).symm ((cutIndex hw) b)) ↔ _
    simp only [Equiv.symm_apply_apply]
    cases a with
    | inl i =>
      cases b with
      | inl j => rw [hL,hL]; exact hB i j
      | inr j =>
        rw [hL,show e (cutIndex hw (.inr j)) = v j from hR j]
        exact ⟨fun h => RankTwelveCrossing.flipBare ((hBit i j).mp h),fun h => (hBit i j).mpr (RankTwelveCrossing.flipBare h)⟩
    | inr i =>
      cases b with
      | inl j => rw [show e (cutIndex hw (.inr i)) = v i from hR i,hL]; exact hBit j i
      | inr j =>
        rw [show e (cutIndex hw (.inr i)) = v i from hR i,show e (cutIndex hw (.inr j)) = v j from hR j]
        exact ⟨False.elim,fun h => hI (mem_inter.mp (hv i)).1 (mem_inter.mp (hv j)).1 h.1.ne h.1⟩
  · intro j hj
    have hM := (hPre j).mpr hj
    rw [hR] at hM
    exact hRawZero (ρ j) hM

#print axioms sorted_marked_incidence_cut
end Erdos151.Order67.RankTwelveSupport
