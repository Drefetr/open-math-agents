import Critical

/-! Basic cut identities from the baseline, without the higher-order wrappers. -/
open scoped Classical
namespace Erdos151.GeneralContactEstimates
noncomputable def graphMarkedDegree {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : ℕ :=
  gcount (fun u : Fin N => graphMarkedAdj G v u)

theorem graphBareDegree_le_degree {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    graphBareDegree G v ≤ graphDegree G v := by
  unfold graphBareDegree graphDegree
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.1

theorem graphDegree_split {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    graphMarkedDegree G v + graphBareDegree G v = graphDegree G v := by
  classical
  unfold graphMarkedDegree graphBareDegree graphDegree gcount graphSupport
  let s : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => G.Adj v u)
  let p : Fin N → Prop := fun u => ∃ w : Fin N, G.Adj w v ∧ G.Adj w u
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (p := p)
  have hMset : s.filter p =
      Finset.univ.filter (fun u : Fin N => graphMarkedAdj G v u) := by
    ext u
    constructor
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      have hs1 := Finset.mem_filter.mp hu1.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hs1.2, hu1.2⟩
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨?_, hu1.2.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1.2.1⟩
  have hM : (s.filter p).card =
      (Finset.univ.filter (fun u : Fin N => graphMarkedAdj G v u)).card :=
    congrArg Finset.card hMset
  have hBset : s.filter (fun u => ¬ p u) =
      Finset.univ.filter (fun u : Fin N => graphBare G v u) := by
    ext u
    constructor
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      have hs1 := Finset.mem_filter.mp hu1.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hs1.2, hu1.2⟩
    · intro hu
      have hu1 := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨?_, hu1.2.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1.2.1⟩
  have hB : (s.filter (fun u => ¬ p u)).card =
      (Finset.univ.filter (fun u : Fin N => graphBare G v u)).card :=
    congrArg Finset.card hBset
  rw [hM, hB] at hsplit
  exact hsplit

noncomputable def graphInducedMarkedDegree {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) (v : Fin N) : ℕ :=
  gcount (fun u : Fin N => graphMarkedAdj G v u ∧ active u)

noncomputable def graphInducedExcess {N : ℕ} (G : SimpleGraph (Fin N))
    (active : Fin N → Prop) : ℤ :=
  ∑ v : Fin N,
    if active v then (graphInducedMarkedDegree G active v : ℤ) - 8 else 0


end Erdos151.GeneralContactEstimates
namespace Erdos151.GeneralLower
open Erdos151.General Erdos151.GeneralContactEstimates
theorem witness_sub_J {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) ⦃x y : Fin n⦄ (h : Q.Adj x y) :
    (J G).Adj x y :=
  ⟨w.1 h, ⟨Q, w, y, h⟩, ⟨Q, w, x, Q.adj_symm h⟩⟩

theorem support_J_iff_active {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n) :
    (∃ y : Fin n, (J G).Adj v y) ↔ active G v := by
  constructor
  · rintro ⟨y, _, hx, _⟩
    exact hx
  · rintro ⟨Q, w, y, hy⟩
    exact ⟨y, witness_sub_J w hy⟩

theorem active_degree_J {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) {v : Fin n} (hv : active G v) :
    8 ≤ graphDegree (J G) v := by
  obtain ⟨Q, w, y, hy⟩ := hv
  have hQ : 8 ≤ graphDegree Q v := witnessDegree h4 w hy
  have hmono : graphDegree Q v ≤ graphDegree (J G) v := by
    unfold graphDegree
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact witness_sub_J w hu
  exact Nat.le_trans hQ hmono

private theorem exc_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) :
    exc H = ∑ v : Fin n,
      ((graphDegree H v : ℤ) -
        8 * (if ∃ y : Fin n, H.Adj v y then (1 : ℤ) else 0)) := by
  classical
  have horder : (order H : ℤ) =
      ∑ v : Fin n, if (∃ y : Fin n, H.Adj v y) then (1 : ℤ) else 0 := by
    classical
    unfold order gcount graphSupport
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ∃ y : Fin n, H.Adj x y <;> simp [h]
  unfold exc twice
  rw [horder, Finset.mul_sum, ← Finset.sum_sub_distrib]


theorem graphInducedExcess_active_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphInducedExcess G (active G) = exc (J G) := by
  unfold graphInducedExcess
  rw [exc_eq_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [support_J_iff_active v]
  by_cases h : active G v
  · have deg : graphDegree (J G) v = graphInducedMarkedDegree G (active G) v := by
      unfold graphDegree graphInducedMarkedDegree gcount graphSupport
      apply congrArg Finset.card
      apply Finset.ext
      intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ((markedGraph G).Adj v y ∧ active G v ∧ active G y) ↔
        (markedGraph G).Adj v y ∧ active G y
      simp only [h, true_and]
    simp [h, deg]
  · have zero : graphDegree (J G) v = 0 := by
      unfold graphDegree
      simp [J, h]
    simp [h, zero]


end Erdos151.GeneralLower
