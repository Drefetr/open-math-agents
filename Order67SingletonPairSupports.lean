import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! The shared high support of two singleton-leaf rows. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- If every exclusive choice spends all its degree in the opposite support,
each exterior vertex receives its prescribed two contacts in the common part.
A common part of size at most three makes the exterior independent in a
triangle-free graph. -/
theorem shared_support_exterior_degree_eq_two {n : Nat} {G : SimpleGraph (Fin n)}
    (hTriangleFree : G.CliqueFree 3) (W S U : Finset (Fin n))
    (hSW : S ⊆ W) (hUW : U ⊆ W) (hCommon : (S ∩ U).card ≤ 3)
    (hSatS : ∀ x ∈ S \ U,
      (W.filter (G.Adj x)).card ≤ (U.filter (G.Adj x)).card)
    (hSatU : ∀ x ∈ U \ S,
      (W.filter (G.Adj x)).card ≤ (S.filter (G.Adj x)).card)
    (hCross : ∀ v ∈ W \ (S ∪ U), (S.filter (G.Adj v)).card = 2)
    (v : Fin n) (hv : v ∈ W \ (S ∪ U)) :
    (W.filter (G.Adj v)).card = 2 := by
  let C := S ∩ U
  let O := W \ (S ∪ U)
  have hMissS (p : Fin n) (hp : p ∈ O) (x : Fin n) (hx : x ∈ S \ U) :
      ¬ G.Adj p x := by
    intro hpx
    have hEq : U.filter (G.Adj x) = W.filter (G.Adj x) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hUW) (hSatS x hx)
    have hpFilter : p ∈ W.filter (G.Adj x) :=
      mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hpx.symm⟩
    rw [← hEq] at hpFilter
    exact (mem_sdiff.mp hp).2 (mem_union_right _ (mem_filter.mp hpFilter).1)
  have hMissU (p : Fin n) (hp : p ∈ O) (x : Fin n) (hx : x ∈ U \ S) :
      ¬ G.Adj p x := by
    intro hpx
    have hEq : S.filter (G.Adj x) = W.filter (G.Adj x) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hSW) (hSatU x hx)
    have hpFilter : p ∈ W.filter (G.Adj x) :=
      mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hpx.symm⟩
    rw [← hEq] at hpFilter
    exact (mem_sdiff.mp hp).2 (mem_union_left _ (mem_filter.mp hpFilter).1)
  have hCContacts (p : Fin n) (hp : p ∈ O) : (C.filter (G.Adj p)).card = 2 := by
    have hEq : S.filter (G.Adj p) = C.filter (G.Adj p) := by
      ext x
      simp only [C, mem_filter, mem_inter]
      constructor
      · rintro ⟨hxS, hpx⟩
        refine ⟨⟨hxS, ?_⟩, hpx⟩
        by_contra hxU
        exact hMissS p hp x (mem_sdiff.mpr ⟨hxS, hxU⟩) hpx
      · rintro ⟨⟨hxS, _⟩, hpx⟩
        exact ⟨hxS, hpx⟩
    rw [← hEq]
    exact hCross p hp
  have hOIndependent : G.IsIndepSet O := by
    intro p hp q hq hpq hAdj
    let A := C.filter (G.Adj p)
    let B := C.filter (G.Adj q)
    have hA : A.card = 2 := hCContacts p hp
    have hB : B.card = 2 := hCContacts q hq
    have hUnion : (A ∪ B).card ≤ C.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hBound : C.card ≤ 3 := hCommon
    have hCount := card_union_add_card_inter A B
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
    have hzp : G.Adj z p := (mem_filter.mp (mem_inter.mp hz).1).2.symm
    have hzq : G.Adj z q := (mem_filter.mp (mem_inter.mp hz).2).2.symm
    exact (G.isIndepSet_neighborSet_of_triangleFree hTriangleFree z) hzp hzq hpq hAdj
  have hEq : W.filter (G.Adj v) = C.filter (G.Adj v) := by
    ext x
    simp only [C, mem_filter, mem_inter]
    constructor
    · rintro ⟨hxW, hvx⟩
      refine ⟨?_, hvx⟩
      by_cases hxS : x ∈ S
      · refine ⟨hxS, ?_⟩
        by_contra hxU
        exact hMissS v hv x (mem_sdiff.mpr ⟨hxS, hxU⟩) hvx
      · by_cases hxU : x ∈ U
        · exact False.elim (hMissU v hv x (mem_sdiff.mpr ⟨hxU, hxS⟩) hvx)
        · have hxO : x ∈ O := mem_sdiff.mpr ⟨hxW, by simp [hxS, hxU]⟩
          exact False.elim (hOIndependent hv hxO hvx.ne hvx)
    · rintro ⟨⟨hxS, _⟩, hvx⟩
      exact ⟨hSW hxS, hvx⟩
  rw [hEq]
  exact hCContacts v hv

open Classical in
/-- In the two singleton-leaf rows without a (10,7) high, the four
chosen nonmarks are (9,7). Each of their two bare high edges leads to
another nonmark except at the two singleton mates. Those exceptions
have just one nonmark neighbor and require just one opposite-support
crossing. Under these projected conditions no nonmark has more than
two neighbors in the nonmark set. -/
theorem singleton_pair_supports_degree_le_two {n : Nat} {G : SimpleGraph (Fin n)}
    (hTriangleFree : G.CliqueFree 3) (W S U : Finset (Fin n)) (a b : Fin n)
    (hSW : S ⊆ W) (hUW : U ⊆ W) (hFour : S.card = 4)
    (haS : a ∈ S) (haU : a ∉ U) (hbU : b ∈ U) (hbS : b ∉ S)
    (hDegrees : ∀ x ∈ S ∪ U,
      (W.filter (G.Adj x)).card ≤ if x = a ∨ x = b then 1 else 2)
    (hCrossS : ∀ x ∈ W \ S, (S.filter (G.Adj x)).card = if x = b then 1 else 2)
    (hCrossU : ∀ x ∈ W \ U, (U.filter (G.Adj x)).card = if x = a then 1 else 2)
    (v : Fin n) (hvW : v ∈ W) : (W.filter (G.Adj v)).card ≤ 2 := by
  by_cases hv : v ∈ S ∪ U
  · have h := hDegrees v hv
    split at h <;> omega
  · have hCommon : (S ∩ U).card ≤ 3 := by
      have haNot : a ∉ S ∩ U := fun ha => haU (mem_inter.mp ha).2
      have hSub : insert a (S ∩ U) ⊆ S := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact haS
        · exact (mem_inter.mp hx).1
      have hCount := card_le_card hSub
      rw [card_insert_of_notMem haNot, hFour] at hCount
      omega
    have hSatS (x : Fin n) (hx : x ∈ S \ U) :
        (W.filter (G.Adj x)).card ≤ (U.filter (G.Adj x)).card := by
      obtain ⟨hxS, hxU⟩ := mem_sdiff.mp hx
      rw [hCrossU x (mem_sdiff.mpr ⟨hSW hxS, hxU⟩)]
      have hxNe : x ≠ b := by
        rintro rfl
        exact hxU hbU
      simpa [hxNe] using hDegrees x (mem_union_left _ hxS)
    have hSatU (x : Fin n) (hx : x ∈ U \ S) :
        (W.filter (G.Adj x)).card ≤ (S.filter (G.Adj x)).card := by
      obtain ⟨hxU, hxS⟩ := mem_sdiff.mp hx
      rw [hCrossS x (mem_sdiff.mpr ⟨hUW hxU, hxS⟩)]
      have hxNe : x ≠ a := by
        rintro rfl
        exact hxS haS
      simpa [hxNe] using hDegrees x (mem_union_right _ hxU)
    have hOuter (x : Fin n) (hx : x ∈ W \ (S ∪ U)) : (S.filter (G.Adj x)).card = 2 := by
      obtain ⟨hxW, hxO⟩ := mem_sdiff.mp hx
      have hxS : x ∉ S := fun hx => hxO (mem_union_left _ hx)
      have hxNe : x ≠ b := by
        rintro rfl
        exact hxO (mem_union_right _ hbU)
      simpa [hxNe] using hCrossS x (mem_sdiff.mpr ⟨hxW, hxS⟩)
    rw [shared_support_exterior_degree_eq_two hTriangleFree W S U hSW hUW hCommon
      hSatS hSatU hOuter v (mem_sdiff.mpr ⟨hvW, hv⟩)]

end Erdos151.Order67
