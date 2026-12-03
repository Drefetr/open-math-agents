import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! The two-root leftover incidence closure in the mutual-k4 profile. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

private theorem bare_symm_local {n : Nat} {G : SimpleGraph (Fin n)}
    {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨w, hwa, hwb⟩ => h.2 ⟨w, hwb, hwa⟩⟩

/-- If two exact row cuts leave only their respective D among nonleaf
contacts, then each leftover has one common leaf and sees both D vertices.
With the stated high partition and inherited no-T/no-R restrictions, its
bare high degree is exactly three. -/
theorem two_t_leftover_roots_degree_three {n : Nat} {G : SimpleGraph (Fin n)}
    (V W C L : Finset (Fin n)) (x y dx dy rx ry l m : Fin n)
    (hW : W = V ∪ {x, y, dx, dy, rx, ry} ∪ L)
    (hL : L = {l, m}) (hlm : l ≠ m) (hC : C.card = 2)
    (hCV : C ⊆ V) (hVsubW : V ⊆ W)
    (hDxW : dx ∈ W) (hDyW : dy ∈ W)
    (hDxDy : dx ≠ dy) (hDxNotC : dx ∉ C) (hDyNotC : dy ∉ C)
    (hLeafDegree : ∀ c ∈ C, bareContacts G W c = 1)
    (hLeafNeighbors : ∀ q ∈ L, ∀ v ∈ V, Bare G q v → v ∈ C)
    (hNoT : ∀ q ∈ L, ¬ Bare G q x ∧ ¬ Bare G q y)
    (hNoR : ∀ q ∈ L, ¬ Bare G q rx ∧ ¬ Bare G q ry)
    (hRowX : ∀ q ∈ L,
      2 = (C.filter (Bare G q)).card + if Bare G q dx then 1 else 0)
    (hRowY : ∀ q ∈ L,
      2 = (C.filter (Bare G q)).card + if Bare G q dy then 1 else 0) :
    (∀ q ∈ L, ∃! c, c ∈ C ∧ Bare G q c) ∧
    (∀ q ∈ L, Bare G q dx ∧ Bare G q dy) ∧
    (∀ q ∈ L, bareContacts G W q = 3) := by
  have hLsubW : L ⊆ W := by
    intro q hq
    rw [hW]
    exact mem_union_right _ hq
  have hUniqueLeaf (c : Fin n) (hc : c ∈ C) (q q' : Fin n)
      (hq : q ∈ L) (hq' : q' ∈ L) (hqc : Bare G q c) (hq'c : Bare G q' c) : q = q' := by
    by_contra hne
    have hqmem : q ∈ W.filter (Bare G c) :=
      mem_filter.mpr ⟨hLsubW hq, bare_symm_local hqc⟩
    have hq'mem : q' ∈ W.filter (Bare G c) :=
      mem_filter.mpr ⟨hLsubW hq', bare_symm_local hq'c⟩
    have hpairSub : ({q, q'} : Finset (Fin n)) ⊆ W.filter (Bare G c) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hqmem
      · exact hq'mem
    have hCard := card_le_card hpairSub
    have hDegree := hLeafDegree c hc
    have hDegCard : (W.filter (Bare G c)).card = 1 := by
      simpa [bareContacts] using hDegree
    simp [hne] at hCard
    omega
  have hQlower (q : Fin n) (hq : q ∈ L) :
      1 ≤ (C.filter (Bare G q)).card := by
    have hEq := hRowX q hq
    by_contra hn
    have hZero : (C.filter (Bare G q)).card = 0 := by omega
    by_cases hd : Bare G q dx
    · simp [hZero, hd] at hEq
    · simp [hZero, hd] at hEq
  have hQupper (q : Fin n) (hq : q ∈ L) :
      (C.filter (Bare G q)).card ≤ 1 := by
    have hLower := hQlower q hq
    have hFilterSub : C.filter (Bare G q) ⊆ C := filter_subset _ _
    have hFilterLe := card_le_card hFilterSub
    rw [hC] at hFilterLe
    by_contra hn
    have hTwo : (C.filter (Bare G q)).card = 2 := by omega
    have hFilterEq : C.filter (Bare G q) = C :=
      eq_of_subset_of_card_le hFilterSub (by rw [hC, hTwo])
    have hOther : ∃ q' ∈ L, q' ≠ q := by
      rw [hL] at hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with hq | hq
      · subst q
        exact ⟨m, by rw [hL]; simp, hlm.symm⟩
      · subst q
        exact ⟨l, by rw [hL]; simp, hlm⟩
    obtain ⟨q', hq', hneq⟩ := hOther
    have hPos := hQlower q' hq'
    obtain ⟨c, hcMem⟩ := card_pos.mp (show 0 < (C.filter (Bare G q')).card by omega)
    have hcQ' := (mem_filter.mp hcMem).2
    have hcC := (mem_filter.mp hcMem).1
    have hcQ : Bare G q c := by
      have hMem : c ∈ C.filter (Bare G q) := by rw [hFilterEq]; exact hcC
      exact (mem_filter.mp hMem).2
    exact hneq (hUniqueLeaf c hcC q q' hq hq' hcQ hcQ').symm
  have hQone (q : Fin n) (hq : q ∈ L) :
      (C.filter (Bare G q)).card = 1 := by
    have hLower := hQlower q hq
    have hUpper := hQupper q hq
    omega
  have hDedges (q : Fin n) (hq : q ∈ L) : Bare G q dx ∧ Bare G q dy := by
    have hx := hRowX q hq
    have hy := hRowY q hq
    have hq1 := hQone q hq
    constructor
    · by_contra hd
      simp [hd, hq1] at hx
    · by_contra hd
      simp [hd, hq1] at hy
  have hNoLL (q q' : Fin n) (hq : q ∈ L) (hq' : q' ∈ L) :
      ¬ Bare G q q' := by
    intro hqq'
    have hqDx := (hDedges q hq).1
    have hq'Dx := (hDedges q' hq').1
    exact hqq'.2 ⟨dx, hqDx.1.symm, hq'Dx.1.symm⟩
  have hOneLeaf (q : Fin n) (hq : q ∈ L) :
      ∃! c, c ∈ C ∧ Bare G q c := by
    have hCard := hQone q hq
    obtain ⟨c, hcEq⟩ := card_eq_one.mp hCard
    have hcMem : c ∈ C.filter (Bare G q) := by rw [hcEq]; simp
    have hcC := (mem_filter.mp hcMem).1
    have hcBare := (mem_filter.mp hcMem).2
    refine ⟨c, ⟨hcC, hcBare⟩, ?_⟩
    intro c' hc'
    have hc'Mem : c' ∈ C.filter (Bare G q) := mem_filter.mpr hc'
    rw [hcEq] at hc'Mem
    simpa using hc'Mem
  have hDegrees (q : Fin n) (hq : q ∈ L) : bareContacts G W q = 3 := by
    obtain ⟨c, ⟨hcC, hcBare⟩, hcUnique⟩ := hOneLeaf q hq
    have hD := hDedges q hq
    have hVPart : W ⊆ V ∪ ({x, y, dx, dy, rx, ry} ∪ L) := by
      intro z hz
      have hz' := hz
      rw [hW] at hz'
      simpa [union_assoc] using hz'
    have hNeighbors : W.filter (Bare G q) ⊆ {c, dx, dy} := by
      intro z hz
      have hzW := (mem_filter.mp hz).1
      have hzBare := (mem_filter.mp hz).2
      have hzPart := hVPart hzW
      rcases mem_union.mp hzPart with hzV | hzRest
      · have hzC := hLeafNeighbors q hq z hzV hzBare
        have hzEq := hcUnique z ⟨hzC, hzBare⟩
        simp [hzEq]
      · rcases mem_union.mp hzRest with hzNon | hzL
        · simp only [mem_insert, mem_singleton] at hzNon
          rcases hzNon with rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim ((hNoT q hq).1 hzBare)
          · exact False.elim ((hNoT q hq).2 hzBare)
          · simp
          · simp
          · exact False.elim ((hNoR q hq).1 hzBare)
          · exact False.elim ((hNoR q hq).2 hzBare)
        · exact False.elim (hNoLL q z hq hzL hzBare)
    have hReverse : {c, dx, dy} ⊆ W.filter (Bare G q) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hVsubW (hCV hcC), hcBare⟩
      · exact mem_filter.mpr ⟨hDxW, hD.1⟩
      · exact mem_filter.mpr ⟨hDyW, hD.2⟩
    have hFilterEq : W.filter (Bare G q) = {c, dx, dy} := Finset.Subset.antisymm hNeighbors hReverse
    have hcDx : c ≠ dx := by
      intro h
      subst c
      exact hDxNotC hcC
    have hcDy : c ≠ dy := by
      intro h
      subst c
      exact hDyNotC hcC
    have hCard : ({c, dx, dy} : Finset (Fin n)).card = 3 := by simp [hDxDy, hcDx, hcDy]
    change (W.filter (Bare G q)).card = 3
    rw [hFilterEq, hCard]
  exact ⟨hOneLeaf, hDedges, hDegrees⟩

end Erdos151.Order67
