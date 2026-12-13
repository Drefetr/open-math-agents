import Order67ThirteenHighTwelveTwoRegularHalf

/-! A nearly full five-by-five cut of maximum bare degree two consists of cycles and at most one path. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem degree_two_cut_leaves {G : SimpleGraph (Fin 67)} {U S : Finset (Fin 67)}
    (hSU : S ⊆ U) (hU : U.card = 10) (hS : S.card = 5) (hi : G.IsIndepSet S)
    (hDeg : ∀ j ∈ U, bareContacts G U j ≤ 2)
    (hMissing : (∑ j ∈ U \ S,(2-bareContacts G S j)) ≤ 1)
    (hIrregular : ∃ z ∈ U, bareContacts G U z ≠ 2) :
    (∀ z ∈ U, 1 ≤ bareContacts G U z) ∧
      (S.filter (fun z => bareContacts G U z = 1)).card = 1 ∧
      ((U \ S).filter (fun z => bareContacts G U z = 1)).card = 1 ∧
      (U.filter (fun z => bareContacts G U z = 1)).card = 2 ∧
      (∑ j ∈ U \ S,(2-bareContacts G S j)) = 1 ∧
      (∀ j ∈ U \ S, bareContacts G S j = bareContacts G U j) := by
  let O := U \ S
  let c := bareContacts G S
  let d := bareContacts G U
  change (∑ j ∈ O,(2-c j)) ≤ 1 at hMissing
  have hOc : O.card = 5 := by change (U \ S).card = 5; rw [card_sdiff_of_subset hSU,hU,hS]
  have hPartition (i : Fin 67) : bareContacts G O i+c i = d i := by
    have h := bareContacts_partition (G := G) (I := U) (H := S) i
    rwa [inter_eq_right.mpr hSU] at h
  have hNo (i : Fin 67) (hiO : i ∈ O) (j : Fin 67) (hjO : j ∈ O) (hb : Bare G i j) : False := by
    have hpI : 0 < bareContacts G O i := card_pos.mpr ⟨j,mem_filter.mpr ⟨hjO,hb⟩⟩
    have hpJ : 0 < bareContacts G O j := card_pos.mpr ⟨i,mem_filter.mpr ⟨hiO,flipBare hb⟩⟩
    have hSet : ({i,j} : Finset (Fin 67)) ⊆ O := insert_subset hiO (singleton_subset_iff.mpr hjO)
    have hP := sum_le_sum_of_subset_of_nonneg (f := fun z => 2-c z) hSet (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hb.1.ne] at hP
    have hiD : d i ≤ 2 := hDeg i (mem_sdiff.mp hiO).1
    have hjD : d j ≤ 2 := hDeg j (mem_sdiff.mp hjO).1
    have hI := hPartition i
    have hJ := hPartition j
    omega
  have hOeq (i : Fin 67) (hiO : i ∈ O) : d i = c i := by
    have hz : bareContacts G O i = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      hNo i hiO j (mem_filter.mp hj).1 (mem_filter.mp hj).2))
    simpa [hz] using (hPartition i).symm
  have hSeq (i : Fin 67) (hiS : i ∈ S) : d i = bareContacts G O i := by
    have hz : c i = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      hi hiS (mem_filter.mp hj).1 (mem_filter.mp hj).2.1.ne (mem_filter.mp hj).2.1))
    simpa [hz] using (hPartition i).symm
  have hCross : (∑ j ∈ S,d j) = ∑ j ∈ O,d j := by
    rw [sum_congr rfl hSeq,sum_congr rfl hOeq]
    exact sum_bareContacts_comm _ _
  have hSize (T : Finset (Fin 67)) (ht : T ⊆ U) (hc : T.card = 5) :
      (∑ j ∈ T,(2-d j))+(∑ j ∈ T,d j) = 10 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ T,(2 : Nat) := sum_congr rfl (fun j hj => Nat.sub_add_cancel (hDeg j (ht hj)))
      _ = _ := by simp [hc]
  have hDifO : (∑ j ∈ O,(2-d j)) ≤ 1 := by
    rw [sum_congr rfl (fun j hj => congrArg (fun n : Nat => 2-n) (hOeq j hj))]
    exact hMissing
  have hs := hSize S hSU hS
  have ho := hSize O sdiff_subset hOc
  have hDifS : (∑ j ∈ S,(2-d j)) ≤ 1 := by omega
  have hOne (j : Fin 67) (hj : j ∈ U) : 1 ≤ d j := by
    by_cases hjS : j ∈ S
    · have ht := single_le_sum (s := S) (f := fun i => 2-d i) (fun _ _ => Nat.zero_le _) hjS
      omega
    · have ht := single_le_sum (s := O) (f := fun i => 2-d i) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hj,hjS⟩)
      omega
  have hPos : 0 < (∑ j ∈ S,(2-d j))+(∑ j ∈ O,(2-d j)) := by
    obtain ⟨j,hj,hNe⟩ := hIrregular
    change d j ≠ 2 at hNe
    have hD : d j ≤ 2 := hDeg j hj
    by_cases hjS : j ∈ S
    · have ht := single_le_sum (s := S) (f := fun i => 2-d i) (fun _ _ => Nat.zero_le _) hjS
      omega
    · have ht := single_le_sum (s := O) (f := fun i => 2-d i) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hj,hjS⟩)
      omega
  have count (T : Finset (Fin 67)) (ht : T ⊆ U) :
      (∑ j ∈ T,(2-d j)) = (T.filter (fun j => d j = 1)).card := by
    calc
      _ = ∑ j ∈ T,if d j=1 then 1 else (0 : Nat) := sum_congr rfl (by
        intro j hj
        have h1 := hOne j (ht hj)
        have h2 : d j ≤ 2 := hDeg j (ht hj)
        split <;> omega)
      _ = _ := by simp
  have hu := sum_sdiff (f := fun j => 2-d j) hSU
  change (∑ j ∈ O,(2-d j))+(∑ j ∈ S,(2-d j)) = ∑ j ∈ U,(2-d j) at hu
  have hDifEq : (∑ j ∈ O,(2-c j)) = ∑ j ∈ O,(2-d j) :=
    sum_congr rfl (fun j hj => congrArg (fun n : Nat => 2-n) (hOeq j hj).symm)
  exact ⟨hOne,(count S hSU).symm.trans (by omega),(count O sdiff_subset).symm.trans (by omega),
    (count U Subset.rfl).symm.trans (by omega),hDifEq.trans (by omega),fun j hj => (hOeq j hj).symm⟩

#print axioms degree_two_cut_leaves
end Erdos151.Order67.AfterIsolation
