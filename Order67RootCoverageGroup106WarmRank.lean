import Order67RootCoverageGroup106SingletonRank

/-! The exceptional singleton ranks when outside zero has grade at most nine. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected selected_card
  attachments B A regular B_card A_card)

private theorem toNat_if (b : Bool) : b.toNat = (if b = true then 1 else 0) := by cases b <;> rfl

private theorem warm_numeric (m p w o u g E : Nat) (r z : Bool)
    (hm : m ≤ 3) (hp : p ≤ r.toNat + 1) (hw : w ≤ p + 2 * m)
    (hParts : w = r.toNat + o + u) (ho : o ≤ 4) (ho0 : r = true → o = 0) (hu : u ≤ 5)
    (hE : 3 * (u - z.toNat - 2) ≤ E) (hG : g ≤ 10 * w)
    (hzG : z = true → g + 1 ≤ 10 * w)
    (hTens : r = false → g ≤ 9 * w + 3)
    (hFour : r = false → o = 4 → g ≤ 9 * w + 2)
    (hRaw : degreeSixFloor m + (9 - m - 2) + E ≤ 5 * (9 + m - w) + g) :
    (m = 1 ∧ r = true ∧ z = true ∧ p = 2 ∧ w = 4 ∧ u = 3 ∧ g = 39 ∧ E = 0) ∨
      (m = 2 ∧ r = true ∧ z = true ∧ w = 5 ∧ u = 4 ∧ g = 49 ∧ E = 0) ∨
      (m = 3 ∧ r = false ∧ z = true ∧ p = 1 ∧ w = 7 ∧ 3 ≤ u ∧ 63 + E ≤ g) := by
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm' with rfl | rfl | rfl | rfl
  · cases r <;> simp [degreeSixFloor] at * <;> omega
  · simp only [degreeSixFloor] at hRaw
    cases r
    · simp at hp
      omega
    · have h0 := ho0 rfl
      simp at hp hParts
      cases z
      · simp at hE
        omega
      · have hZ := hzG rfl
        exact Or.inl ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [degreeSixFloor] at hRaw
    cases r
    · have hNum := hTens rfl
      simp at hp
      omega
    · have h0 := ho0 rfl
      simp at hp hParts
      cases z
      · simp at hE
        omega
      · have hZ := hzG rfl
        simp at hE
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩)
  · simp only [degreeSixFloor] at hRaw
    cases r
    · have hNum := hTens rfl
      simp at hp hParts
      have hW : w = 7 := by omega
      have hU : 3 ≤ u := by omega
      cases z
      · simp at hE
        by_cases hEq : u = 3
        · have hNum2 := hFour rfl (by omega)
          omega
        · omega
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega, hW, hU, by omega⟩)
    · have h0 := ho0 rfl
      simp at hParts
      cases z <;> simp at hE <;> omega

structure WarmZeroProfile (rows : Rows) (spokes : Vertex → Nat) : Prop where
  zeroGrade : (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ 9
  oldTens : (univ.filter fun i : Old => (degreeSixLabel outside rows spokes).grade (oldVertex i) = 10).card ≤ 1
  rowTens : ∀ S : Finset Vertex, rootVertex ∉ S →
    (∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) →
      (highTens (degreeSixLabel outside rows spokes) S).card ≤ 3

theorem grade_sum_erase_vertex (L : DegreeSixLabel) (S : Finset Vertex) (v : Vertex) (hv : v ∈ S)
    (hB : ∀ i, L.grade i ≤ 10) : (∑ i ∈ S, L.grade i) ≤ 10 * (S.card - 1) + L.grade v := by
  have hSum := sum_erase_add S L.grade hv
  have hLe : (∑ i ∈ S.erase v, L.grade i) ≤ 10 * (S.card - 1) := by
    simpa only [sum_const, smul_eq_mul, Nat.mul_comm, card_erase_of_mem hv] using
      sum_le_sum (s := S.erase v) (fun i _ => hB i)
  omega

theorem zero_excess_old_hits {rows : Rows} {spokes : Vertex → Nat} (x : Old) (S : Finset Vertex)
    (hx1 : (rows x).card = 1) (hRoot : rootVertex ∈ S)
    (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j)
    (hE : (degreeSixLabel outside rows spokes).excess (oldVertex x) S = 0) (i : Old) :
    (rows i ∩ outsideSelected S).card ≤ 1 := by
  by_cases hi : i = x
  · subst i
    exact (card_le_card inter_subset_left).trans hx1.le
  · have hNot : oldVertex i ∉ S := fun hs => hI _ hRoot _ hs (adj_root_old rows i)
    have hNe : oldVertex i ≠ oldVertex x := fun eq => hi (Sum.inl.inj (Option.some.inj
      ((rootMaskLabelEquiv 5 8).symm.injective eq)))
    have hiD : oldVertex i ∈ (univ \ S).erase (oldVertex x) := mem_erase.mpr
      ⟨hNe, mem_sdiff.mpr ⟨mem_univ _, hNot⟩⟩
    let L := degreeSixLabel outside rows spokes
    have hh : L.crossings (oldVertex i) S - 2 ≤ L.excess (oldVertex x) S :=
      single_le_sum (f := fun v => L.crossings v S - 2) (fun _ _ => Nat.zero_le _) hiD
    rw [show L.excess (oldVertex x) S = 0 from hE] at hh
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex i) ∩ S).card - 2 ≤ 0 at hh
    rw [degreeSixLabel_neighbors, inter_comm, cross_old, if_pos hRoot] at hh
    omega

def WarmRank (rows : Rows) (spokes : Vertex → Nat) (x : Old) (S : Finset Vertex) : Prop :=
  let L := degreeSixLabel outside rows spokes
  let g := ∑ v ∈ S, L.grade v
  let E := L.excess (oldVertex x) S
  let U := outsideSelected S
  (0 : Outside) ∈ U ∧
    ((rootVertex ∈ S ∧ S.card = 4 ∧ U.card = 3 ∧ rows x ⊆ U ∧ g = 39 ∧ E = 0) ∨
      (rootVertex ∈ S ∧ S.card = 5 ∧ U.card = 4 ∧ g = 49 ∧ E = 0) ∨
      (rootVertex ∉ S ∧ S.card = 7 ∧ 3 ≤ U.card ∧ rows x ⊆ U ∧ 63 + E ≤ g))

theorem warm_singleton_rank {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {x : Old}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hP : WarmZeroProfile rows spokes) (hx1 : (rows x).card = 1) (hx7 : spokes (oldVertex x) = 7) :
    ∃ S : Finset Vertex, WarmRank rows spokes x S ∧ oldVertex x ∉ S ∧
      ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j := by
  let L := degreeSixLabel outside rows spokes
  have hDeg : (L.neighbors (oldVertex x)).card = 2 := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x)).card = _
    rw [degreeSixLabel_neighbors, degree_old, hx1]
  have hGrade : L.grade (oldVertex x) = 9 := by
    change (L.neighbors (oldVertex x)).card + spokes (oldVertex x) = 9
    rw [hDeg, hx7]
  obtain ⟨I, m, _, _, _, hCand⟩ := degreeSix_exists_terminal h (oldVertex x) hGrade hDeg
    (fun v => (bounds.zeroMark v).trans (by decide))
  let S := highLabels emb I
  let O := oldSelected S
  let U := outsideSelected S
  let r := decide (rootVertex ∈ S)
  let z := decide ((0 : Outside) ∈ U)
  let p := L.crossings (oldVertex x) S
  let g := ∑ v ∈ S, L.grade v
  let E := L.excess (oldVertex x) S
  have hx : oldVertex x ∉ S := hCand.center_omitted
  have hI (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph outside rows).Adj i j :=
    fun ha => hCand.independent i hi j hj (by rw [degreeSixLabel_neighbors]; exact mem_filter.mpr ⟨mem_univ _, ha⟩)
  have hIU (i : Outside) (hi : i ∈ U) (j : Outside) (hj : j ∈ U) : ¬ outside.Adj i j :=
    fun ha => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hSide := outsideSupportKind U hIU
  have hU5 : U.card ≤ 5 := hSide.elim (fun hB => (card_le_card hB).trans B_card.le)
    (fun hA => (card_le_card hA).trans (by decide))
  have hO4 : O.card ≤ 4 := by
    have hSub : O ⊆ univ.erase x := fun i hi => mem_erase.mpr ⟨fun he => hx (he ▸ (mem_filter.mp hi).2), mem_univ _⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hCard
    exact hCard
  have hO0 : r = true → O.card = 0 := by
    intro hr
    have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hI _ (of_decide_eq_true hr) _ (mem_filter.mp hi).2 (adj_root_old rows i)
    simp [hEmpty]
  have hPval : p = r.toNat + (rows x ∩ U).card := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x) ∩ S).card = _
    rw [degreeSixLabel_neighbors, inter_comm, cross_old]
    simp [r, toNat_if, U]
  have hPmax : p ≤ r.toNat + 1 := by
    rw [hPval]
    exact Nat.add_le_add_left ((card_le_card inter_subset_left).trans hx1.le) _
  have hParts : S.card = r.toNat + O.card + U.card := by simpa [r, toNat_if, O, U] using selected_card S
  have he : 3 * (U.card - z.toNat - 2) ≤ E := by
    have hh := outside_high_excess (rows := rows) (spokes := spokes) x S hSide
    have hz : (U.erase 0).card = U.card - z.toNat := by by_cases hz : (0 : Outside) ∈ U <;> simp [z, hz, Bool.toNat]
    change 3 * ((U.erase 0).card - 2) ≤ E at hh
    rw [hz] at hh
    exact hh
  have hg : g ≤ 10 * S.card := by
    have hB (v : Vertex) : L.grade v ≤ 10 := bounds.grade v
    simpa only [g, sum_const, smul_eq_mul, Nat.mul_comm] using sum_le_sum (s := S) (fun v _ => hB v)
  have hBounds (v : Vertex) : L.grade v ≤ 10 := bounds.grade v
  have hgZ (hz : z = true) : g + 1 ≤ 10 * S.card := by
    have h0 : (0 : Outside) ∈ U := of_decide_eq_true hz
    have h0S := (mem_filter.mp h0).2
    have hC := grade_sum_erase_vertex L S (outsideVertex 0) h0S hBounds
    have hZ : L.grade (outsideVertex 0) ≤ 9 := hP.zeroGrade
    have hp := card_pos.mpr ⟨_, h0S⟩
    change g ≤ _ at hC
    omega
  have hTense (hr : r = false) : g ≤ 9 * S.card + 3 :=
    (grade_sum_tens hBounds S).trans (Nat.add_le_add_left (hP.rowTens S (of_decide_eq_false hr) hI) _)
  have hFour (hr : r = false) (ho : O.card = 4) : g ≤ 9 * S.card + 2 :=
    (grade_sum_tens hBounds S).trans (Nat.add_le_add_left
      (singleton_many_old_tens bounds hP.oldTens hx (of_decide_eq_false hr) hx1 ho hI) _)
  have hRetain (hp' : 1 ≤ (rows x ∩ U).card) : rows x ⊆ U := by
    have hAll : rows x ∩ U = rows x := eq_of_subset_of_card_le inter_subset_left (hx1.symm ▸ hp')
    exact hAll ▸ inter_subset_right
  have hNum := warm_numeric m p S.card O.card U.card g E r z hCand.moves hPmax hCand.width
    hParts hO4 hO0 hU5 he hg hgZ hTense hFour hCand.raw
  refine ⟨S, ?_, hx, hI⟩
  rcases hNum with ⟨_, hr, hz, hp2, hw, hu, hg, hE⟩ | ⟨_, hr, hz, hw, hu, hg, hE⟩ |
    ⟨_, hr, hz, hp1, hw, hu, hg⟩
  · have hKeep := hRetain (by rw [hr, hp2] at hPval; simp at hPval; omega)
    exact ⟨of_decide_eq_true hz, Or.inl ⟨of_decide_eq_true hr, hw, hu, hKeep, hg, hE⟩⟩
  · exact ⟨of_decide_eq_true hz, Or.inr (Or.inl ⟨of_decide_eq_true hr, hw, hu, hg, hE⟩)⟩
  · have hKeep := hRetain (by rw [hr, hp1] at hPval; simp at hPval; omega)
    exact ⟨of_decide_eq_true hz, Or.inr (Or.inr ⟨of_decide_eq_false hr, hw, hu, hKeep, hg⟩)⟩

end Erdos151.Order67.RootCoverageGroup106
