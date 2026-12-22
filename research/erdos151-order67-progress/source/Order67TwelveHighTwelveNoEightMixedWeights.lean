import Order67ElevenHighTenSevenNeighbor

/-! Private-fiber weights when some high holders have only bare incident edges. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes)

variable {G : SimpleGraph (Fin 67)} {H A P : Finset (Fin 67)}

open Classical in
theorem private_fiber_pure_and_nonpure_bounds {a : Fin 67} (hFourFree : G.CliqueFree 4)
    (hPH : P ⊆ H) (hPure : ∀ x ∈ P, ∀ y, G.Adj x y → Bare G x y)
    (hMixed : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ∉ H → x ≠ y → G.Adj x y)
    (hNoTriple : ∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 →
      (∀ x ∈ T, OrdinaryPrivateAt G A a x) → ¬ G.IsIndepSet T)
    (ha : a ∈ A) :
    let O := univ \ A
    let F := fiber G A O a
    let N := fiber G A (O ∩ (H \ P)) a
    5 * F.card ≤ 10 + 3 * N.card ∧ ((F ∩ P).Nonempty → F.card ≤ 3) := by
  let O := univ \ A
  let F := fiber G A O a
  let N := fiber G A (O ∩ (H \ P)) a
  let L := fiber G A (O \ H) a
  let U := fiber G A (O ∩ H) a
  have hPriv (x : Fin 67) (hx : x ∈ F) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hDis (x y : Fin 67) (hx : x ∈ F) (hy : y ∈ F) (hxP : x ∈ P) : ¬ G.Adj x y := fun hxy =>
    (hPure x hxP a (hPriv x hx).2.1).2 ⟨y, hxy.symm, (hPriv y hy).2.1⟩
  have hL : L = F \ H := by
    ext x
    simp only [L, F, fiber, mem_filter, mem_sdiff]
    tauto
  have hU : U = F ∩ H := by
    ext x
    simp only [U, F, fiber, mem_filter, mem_inter]
    tauto
  have hN : N = U \ P := by
    ext x
    simp only [N, U, fiber, mem_filter, mem_inter, mem_sdiff]
    tauto
  change 5 * F.card ≤ 10 + 3 * N.card ∧ ((F ∩ P).Nonempty → F.card ≤ 3)
  by_cases hNone : F ∩ P = ∅
  · have hEq : U \ P = U := by
      apply Subset.antisymm sdiff_subset
      intro x hx
      have hxFH : x ∈ F ∩ H := hU ▸ hx
      apply mem_sdiff.mpr
      refine ⟨hx, fun hxP => ?_⟩
      have hm : x ∈ F ∩ P := mem_inter.mpr ⟨(mem_inter.mp hxFH).1, hxP⟩
      rw [hNone] at hm
      exact (notMem_empty x) hm
    have hWeight := ElevenHighThirteen.ordinary_private_fiber_weight_bound hFourFree hMixed hNoTriple ha
    change 5 * (L.card + U.card) ≤ 10 + 3 * U.card at hWeight
    have hPart : L.card + U.card = F.card := by rw [hL, hU, card_sdiff_add_card_inter]
    have hNCard : N.card = U.card := by rw [hN, hEq]
    rw [hPart, ← hNCard] at hWeight
    refine ⟨hWeight, ?_⟩
    simp [hNone]
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hNone
    obtain ⟨hxF, hxP⟩ := mem_inter.mp hx
    have hRest (y z : Fin 67) (hy : y ∈ F.erase x) (hz : z ∈ F.erase x) (hyz : y ≠ z) : G.Adj y z := by
      by_contra hMiss
      let T : Finset (Fin 67) := {x, y, z}
      obtain ⟨hyx, hyF⟩ := mem_erase.mp hy
      obtain ⟨hzx, hzF⟩ := mem_erase.mp hz
      have hT3 : T.card = 3 := by
        change ({x, y, z} : Finset (Fin 67)).card = 3
        simp [hyx.symm, hzx.symm, hyz]
      have hTF : T ⊆ F := insert_subset hxF (insert_subset hyF (singleton_subset_iff.mpr hzF))
      have hTI : G.IsIndepSet T := by
        apply indep_insert_of_misses
        · apply indep_insert_of_misses
          · simp
          · intro w hw
            exact (mem_singleton.mp hw).symm ▸ hMiss
        · intro w hw
          exact hDis x w hxF (hTF (mem_insert_of_mem hw)) hxP
      exact hNoTriple a ha T hT3 (fun v hv => hPriv v (hTF hv)) hTI
    have hRestTwo : (F.erase x).card ≤ 2 := by
      have hEq : F.erase x = fiber G A (O.erase x) a := by
        ext v
        simp only [F, fiber, mem_filter, mem_erase]
        tauto
      rw [hEq]
      apply AtMostFiveHigh.fiber_card_le_two hFourFree
      intro y hy z hz hyz
      exact hRest y z (hEq.symm ▸ hy) (hEq.symm ▸ hz) hyz
    have hF3 : F.card ≤ 3 := by rw [card_erase_of_mem hxF] at hRestTwo; omega
    refine ⟨?_, fun _ => hF3⟩
    by_cases hF2 : F.card ≤ 2
    · omega
    · have hAllH : F ⊆ H := by
        intro y hy
        by_contra hyH
        have hyx : y ≠ x := fun h => hyH (h.symm ▸ hPH hxP)
        exact hDis x y hxF hy hxP (hMixed a ha y x (hPriv y hy) (hPriv x hxF) hyH hyx).symm
      have hSecond (y : Fin 67) (hy : y ∈ F.erase x) : y ∉ P := by
        intro hyP
        have hRestCard : (F.erase x).card = 2 := by rw [card_erase_of_mem hxF]; omega
        obtain ⟨z, hz, hzy⟩ : ∃ z ∈ F.erase x, z ≠ y := by
          by_contra! hNo
          have hSub : F.erase x ⊆ {y} := fun z hz => mem_singleton.mpr (hNo z hz)
          have hCap := card_le_card hSub
          simp only [card_singleton] at hCap
          omega
        exact hDis y z (mem_of_mem_erase hy) (mem_of_mem_erase hz) hyP (hRest y z hy hz hzy.symm)
      have hSub : F.erase x ⊆ N := by
        intro y hy
        have hyF := mem_of_mem_erase hy
        rw [hN, hU]
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyF, hAllH hyF⟩, hSecond y hy⟩
      have hCard := card_le_card hSub
      rw [card_erase_of_mem hxF] at hCard
      omega

open Classical in
theorem private_nonpure_weight_total (hFourFree : G.CliqueFree 4) (hPH : P ⊆ H)
    (hPure : ∀ x ∈ P, ∀ y, G.Adj x y → Bare G x y)
    (hMixed : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ∉ H → x ≠ y → G.Adj x y)
    (hNoTriple : ∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 →
      (∀ x ∈ T, OrdinaryPrivateAt G A a x) → ¬ G.IsIndepSet T) :
    5 * (oneContact G A (univ \ A)).card ≤ 10 * A.card +
      3 * (oneContact G A ((univ \ A) ∩ (H \ P))).card := by
  have hEach (a : Fin 67) (ha : a ∈ A) := (private_fiber_pure_and_nonpure_bounds hFourFree hPH hPure hMixed hNoTriple ha).1
  have hSum := sum_le_sum hEach
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_fiber_sizes, sum_fiber_sizes] at hSum
  omega

end Erdos151.Order67.TwelveHighUpper
