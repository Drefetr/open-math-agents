import Order67GraphTerminalOverlap
import Order67SixLeafAllTIncidence

/-! Raw excess in a cubic six-vertex bare high graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem reverse_bare {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨c, hcb, hca⟩ => h.2 ⟨c, hca, hcb⟩⟩

/-- Five degree-three vertices in a six-vertex bare graph force the last
vertex to have degree three if its degree is at most four. -/
theorem paired_five_cubic_core_degree {C : Finset (Fin n)} {z : Fin n}
    (hC : C.card = 6) (hz : z ∈ C)
    (hOthers : ∀ a ∈ C.erase z, bareContacts G C a = 3)
    (hCap : bareContacts G C z ≤ 4) : ∀ a ∈ C, bareContacts G C a = 3 := by
  classical
  let A := C.erase z
  let F := sixLeafAllTBareGraph G C
  have hA : A.card = 5 := by rw [show A = C.erase z from rfl, card_erase_of_mem hz, hC]
  have hSum := F.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ a : C, F.degree a = bareContacts G C a.val from
    fun a => six_leaf_all_t_graph_degree G C a] at hSum
  rw [← Finset.sum_subtype C (fun _ => Iff.rfl) (bareContacts G C)] at hSum
  have hOtherSum : (∑ a ∈ A, bareContacts G C a) = 15 := by
    calc
      _ = ∑ _a ∈ A, (3 : ℕ) := sum_congr rfl hOthers
      _ = _ := by simp [hA]
  have hAdd := sum_erase_add C (bareContacts G C) hz
  change (∑ a ∈ A, bareContacts G C a) + bareContacts G C z = _ at hAdd
  have hDegreeZ : bareContacts G C z = 3 := by
    by_contra hNotThree
    have hOne : bareContacts G C z = 1 := by omega
    obtain ⟨w, hW⟩ := card_eq_one.mp (show (C.filter (Bare G z)).card = 1 from hOne)
    have hw := mem_filter.mp (show w ∈ C.filter (Bare G z) by simp [hW])
    have hwA : w ∈ A := mem_erase.mpr ⟨hw.2.1.ne.symm, hw.1⟩
    have hPosX : 0 < (A.erase w).card := by rw [card_erase_of_mem hwA, hA]; decide
    obtain ⟨x, hx⟩ := card_pos.mp hPosX
    have hInA {a : Fin n} (ha : a ∈ A.erase w) : bareContacts G A a = 3 := by
      have haC : a ∈ A := mem_of_mem_erase ha
      have hFilter : A.filter (Bare G a) = C.filter (Bare G a) := by
        ext b
        simp only [A, mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨_, hbC⟩, hab⟩
          exact ⟨hbC, hab⟩
        · rintro ⟨hbC, hab⟩
          refine ⟨⟨?_, hbC⟩, hab⟩
          intro hbEq
          subst b
          have haZ : a ∈ C.filter (Bare G z) := mem_filter.mpr
            ⟨mem_of_mem_erase haC, reverse_bare hab⟩
          rw [hW, mem_singleton] at haZ
          exact (mem_erase.mp ha).1 haZ
      unfold bareContacts
      rw [hFilter]
      exact hOthers a haC
    let N := A.filter (Bare G x)
    have hNX : N.card = 3 := hInA hx
    have hPosY : 0 < (N.erase w).card := by
      by_cases hIn : w ∈ N
      · rw [card_erase_of_mem hIn, hNX]
        decide
      · rw [erase_eq_of_notMem hIn, hNX]
        decide
    obtain ⟨y, hy⟩ := card_pos.mp hPosY
    obtain ⟨hyA, hxy⟩ := mem_filter.mp (mem_of_mem_erase hy)
    have hNY : (A.filter (Bare G y)).card = 3 := hInA (mem_erase.mpr ⟨(mem_erase.mp hy).1, hyA⟩)
    have hDis : Disjoint N (A.filter (Bare G y)) := by
      apply Finset.disjoint_left.mpr
      intro v hvX hvY
      exact hxy.2 ⟨v, (mem_filter.mp hvX).2.1.symm, (mem_filter.mp hvY).2.1.symm⟩
    have hUnion := card_le_card (show N ∪ A.filter (Bare G y) ⊆ A from
      union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hDis, hNX, hNY, hA] at hUnion
    omega
  intro a ha
  by_cases hEq : a = z
  · simpa [hEq] using hDegreeZ
  · exact hOthers a (mem_erase.mpr ⟨hEq, ha⟩)

open Classical in
/-- In a cubic six-vertex bare graph the three neighbors of a vertex meet
every vertex outside that neighborhood. -/
theorem paired_cubic_core_crossings {C : Finset (Fin n)} {x : Fin n}
    (hC : C.card = 6) (hDegree : ∀ z ∈ C, bareContacts G C z = 3)
    (hx : x ∈ C) :
    ∀ a ∈ C \ C.filter (Bare G x), ∀ b ∈ C.filter (Bare G x), Bare G a b := by
  let S := C.filter (Bare G x)
  have hS : S.card = 3 := hDegree x hx
  have hOther : (C \ S).card = 3 := by
    have hParts := card_sdiff_add_card_eq_card (show S ⊆ C from filter_subset _ _)
    omega
  intro a ha b hb
  obtain ⟨hbC, hxb⟩ := mem_filter.mp hb
  have hSub : C.filter (Bare G b) ⊆ C \ S := by
    intro c hc
    obtain ⟨hcC, hbc⟩ := mem_filter.mp hc
    refine mem_sdiff.mpr ⟨hcC, ?_⟩
    intro hcS
    exact hbc.2 ⟨x, hxb.1, (mem_filter.mp hcS).2.1⟩
  have hEqual := eq_of_subset_of_card_le hSub (hOther.trans_le (hDegree b hbC).ge)
  exact reverse_bare (mem_filter.mp (hEqual.symm ▸ ha)).2

open Classical in
/-- Choosing the neighbors of a center in a cubic six-vertex bare graph
spends at least two units of off-center raw excess. -/
theorem paired_cubic_core_terminal_contradiction {C H K : Finset (Fin n)} {x : Fin n}
    (hC : C.card = 6) (hDegree : ∀ z ∈ C, bareContacts G C z = 3)
    (hx : x ∈ C) (hCH : C ⊆ H) (hChoice : K ∩ C = C.filter (Bare G x))
    (hInd : G.IsIndepSet K) (hCenter : 8 ≤ bareContacts G K x)
    (hFloor : 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2)
    (hRaw : (∑ z ∈ K, bareDegree G z) ≤ 91) : False := by
  let S := C.filter (Bare G x)
  let O := C \ S
  have hChoice' : K ∩ C = S := hChoice
  have hS : S.card = 3 := hDegree x hx
  have hO : O.card = 3 := by
    have hParts := card_sdiff_add_card_eq_card (show S ⊆ C from filter_subset _ _)
    change O.card + S.card = C.card at hParts
    omega
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hx, fun hxS => G.irrefl (mem_filter.mp hxS).2.1⟩
  have hNoChoice (z : Fin n) (hz : z ∈ O) : z ∉ K := fun hzK =>
    (mem_sdiff.mp hz).2 (hChoice' ▸ mem_inter.mpr ⟨hzK, (mem_sdiff.mp hz).1⟩)
  have hTwo : (O.erase x).card = 2 := by rw [card_erase_of_mem hxO, hO]
  have hCharged : O.erase x ⊆ (H \ K).erase x := by
    intro z hz
    obtain ⟨hne, hzO⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hCH (mem_sdiff.mp hzO).1, hNoChoice z hzO⟩⟩
  have hCross : ∀ z ∈ O, 3 ≤ bareContacts G (K ∩ H) z := by
    intro z hz
    have hSub : S ⊆ (K ∩ H).filter (Bare G z) := by
      intro y hy
      have hyK := (mem_inter.mp (hChoice'.symm ▸ hy)).1
      have hyH := hCH (mem_filter.mp hy).1
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyK, hyH⟩, paired_cubic_core_crossings hC hDegree hx z hz y hy⟩
    change 3 ≤ ((K ∩ H).filter (Bare G z)).card
    simpa only [hS] using card_le_card hSub
  have hExcess : 2 ≤ ∑ z ∈ (H \ K).erase x, (bareContacts G (K ∩ H) z - 2) := by
    calc
      2 = ∑ _z ∈ O.erase x, (1 : ℕ) := by simp [hTwo]
      _ ≤ ∑ z ∈ O.erase x, (bareContacts G (K ∩ H) z - 2) := by
        apply sum_le_sum
        intro z hz
        have := hCross z (mem_of_mem_erase hz)
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hCharged (fun _ _ _ => Nat.zero_le _)
  have hBudget := terminal_floor_add_excess_le_bare_degree_sum hInd (hCH hx) (hNoChoice x hxO) hFloor
  omega

end Erdos151.Order67
