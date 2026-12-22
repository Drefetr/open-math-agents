import Order67ThirteenHighTwelveSevenAMixedExteriorCheck

/-! List-based Boolean evaluation of the six-vertex exterior conditions. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

private def vertices := List.finRange 6

private def selected (m : Fin 64) := vertices.filter (fun i => m.val.testBit i.val)

private def omitted (m : Fin 64) := vertices.filter (fun i => !m.val.testBit i.val)

private def listDegree (g : Fin 32768) (s : List (Fin 6)) (v : Fin 6) : ℕ :=
  (s.filter (sevenAMixedEdge g v)).length

private def supportCheck (t : ℕ) (g : Fin 32768) (m : Fin 64) : Bool :=
  let S := selected m
  let O := omitted m
  let deficit := (S.map (sevenAMixedWeight t)).sum
  decide (deficit ≤ 2) &&
    S.all (fun u => S.all (fun v => !sevenAMixedEdge g u v)) &&
    decide (deficit + (O.map (fun v =>
      let c := listDegree g O v
      let w := sevenAMixedWeight t v
      (c - w) + (w - c))).sum ≤ 2)

def sevenAMixedCheck (t : ℕ) (g : Fin 32768) : Bool :=
  let edge := sevenAMixedEdge g
  vertices.all (fun u => vertices.all (fun v => !edge u v ||
    vertices.all (fun w => !edge u w || !edge v w))) &&
  vertices.all (fun v => decide (listDegree g vertices v ≤ 2 + sevenAMixedWeight t v)) &&
  let good := (List.finRange 64).filter (supportCheck t g)
  !good.isEmpty &&
    vertices.all (fun v => decide (2 + sevenAMixedWeight t v ≤ listDegree g vertices v) ||
      good.any (fun m => m.val.testBit v.val))

private theorem vertices_mem (v : Fin 6) : v ∈ vertices := by simp [vertices]

private theorem vertices_finset : vertices.toFinset = univ := by
  ext v
  simp [vertices_mem]

private theorem selected_finset (m : Fin 64) : (selected m).toFinset = sevenAMixedMask m := by
  ext v
  simp [selected, vertices_mem, sevenAMixedMask]

private theorem omitted_finset (m : Fin 64) : (omitted m).toFinset = univ \ sevenAMixedMask m := by
  ext v
  simp [omitted, vertices_mem, sevenAMixedMask]

private theorem listDegree_eq (g : Fin 32768) (S : List (Fin 6)) (v : Fin 6) (hS : S.Nodup) :
    listDegree g S v = sevenAMixedDegree g S.toFinset v := by
  unfold listDegree sevenAMixedDegree
  rw [← List.toFinset_card_of_nodup (hS.filter _)]
  congr 1
  ext i
  simp

private theorem list_sum_eq {α : Type*} [DecidableEq α] (S : List α) (hS : S.Nodup) (f : α → ℕ) :
    (S.map f).sum = ∑ v ∈ S.toFinset, f v := by
  induction S with
  | nil => simp
  | cons x S ih =>
    obtain ⟨hx, hS⟩ := List.nodup_cons.mp hS
    simp [ih hS, sum_insert, hx]

private theorem supportCheck_iff (t : ℕ) (g : Fin 32768) (m : Fin 64) :
    supportCheck t g m = true ↔ sevenAMixedSupport t g (sevenAMixedMask m) := by
  have hN : vertices.Nodup := List.nodup_finRange 6
  have hs : (selected m).Nodup := hN.filter _
  have ho : (omitted m).Nodup := hN.filter _
  have hSum := list_sum_eq (selected m) hs (sevenAMixedWeight t)
  rw [selected_finset] at hSum
  have hDiff (v : Fin 6) : listDegree g (omitted m) v = sevenAMixedDegree g (univ \ sevenAMixedMask m) v := by
    rw [listDegree_eq g _ _ ho, omitted_finset]
  have hMem (v : Fin 6) : v ∈ selected m ↔ v ∈ sevenAMixedMask m := by
    rw [← selected_finset]
    simp
  unfold supportCheck sevenAMixedSupport
  simp only [hSum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    hDiff, hMem, list_sum_eq (omitted m) ho, omitted_finset]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · intro h
    exact ⟨⟨by omega, h.1⟩, h.2⟩

theorem seven_a_mixed_check_iff (t : ℕ) (g : Fin 32768) :
    sevenAMixedCheck t g = true ↔ sevenAMixedCandidate t g := by
  have hDegree (v : Fin 6) : listDegree g vertices v = sevenAMixedDegree g univ v := by
    have hN : vertices.Nodup := List.nodup_finRange 6
    rw [listDegree_eq g _ _ hN, vertices_finset]
  let Good := (List.finRange 64).filter (supportCheck t g)
  have hGood (m : Fin 64) : m ∈ Good ↔ sevenAMixedSupport t g (sevenAMixedMask m) := by
    simp [Good, supportCheck_iff]
  have hSome : (!Good.isEmpty) = true ↔ ∃ m : Fin 64, sevenAMixedSupport t g (sevenAMixedMask m) := by
    constructor
    · intro h
      cases he : Good with
      | nil => simp [he] at h
      | cons x xs => exact ⟨x, (hGood x).mp (he.symm ▸ List.mem_cons_self)⟩
    · rintro ⟨m, hm⟩
      have h := (hGood m).mpr hm
      cases he : Good with
      | nil => simp [he] at h
      | cons => simp [he]
  have hSelected (m : Fin 64) (v : Fin 6) : m.val.testBit v.val = true ↔ v ∈ sevenAMixedMask m := by
    simp [sevenAMixedMask]
  unfold sevenAMixedCheck sevenAMixedCandidate
  change ((_ && _) && (!Good.isEmpty && _)) = true ↔ _
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, vertices_mem, true_implies, hDegree, decide_eq_true_eq, hSelected, hSome]
  constructor
  · rintro ⟨⟨hTri, hCap⟩, hSome, hAny⟩
    refine ⟨fun u v w => ?_, hCap, hSome, ?_⟩
    · rcases hTri u v with h | h
      · exact Or.inl h
      · exact Or.inr (h w)
    · intro v hv
      rcases hAny v with h | ⟨m, hs, hm⟩
      · omega
      · exact ⟨m, hm, (hGood m).mp hs⟩
  · rintro ⟨hTri, hCap, hSome, hAny⟩
    refine ⟨⟨?_, hCap⟩, hSome, ?_⟩
    · intro u v
      by_cases h : sevenAMixedEdge g u v = false
      · exact Or.inl h
      · exact Or.inr fun w => (hTri u v w).resolve_left h
    · intro v
      by_cases h : sevenAMixedDegree g univ v < 2 + sevenAMixedWeight t v
      · obtain ⟨m, hm, hs⟩ := hAny v h
        exact Or.inr ⟨m, (hGood m).mpr hs, hm⟩
      · exact Or.inl (Nat.le_of_not_gt h)

#print axioms seven_a_mixed_check_iff
end Erdos151.Order67.RankTwelveCrossing
