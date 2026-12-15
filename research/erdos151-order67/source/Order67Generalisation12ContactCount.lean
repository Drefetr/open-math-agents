import Order67BarePacking

/-! The global forbidden-contact double count for the G12 `C` term.

For each root `v`, let `X_v` be the outsiders `univ \ insert v (N v)`.  Summing
the forbidden contacts `bareContacts G (N v) x` over all ordered pairs
`(v, x)` with `x ∈ X_v` and counting the same triples `(v, x, y)` from the bare
edge `xy` gives

`∑_v ∑_{x∈X_v} bareContacts G (N v) x = ∑_y (d_y - 1) * bareDegree G y`.

This is the forbidden part of the G12 packing inequality. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The outsiders of a root: non-neighbours other than the root itself. -/
noncomputable def coverOutsiders (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun x => x ∉ insert v (G.neighborFinset v)

/-- `Bare` is symmetric. -/
private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwx, hwy⟩ => h.2 ⟨w, hwy, hwx⟩⟩

open Classical in
theorem sum_bareContacts_neighborFinset_eq :
    (∑ v : Fin n, ∑ x ∈ coverOutsiders G v,
        bareContacts G (G.neighborFinset v) x) =
      ∑ y : Fin n, (G.degree y - 1) * bareDegree G y := by
  classical
  have hN (v : Fin n) :
      G.neighborFinset v = univ.filter (fun y => G.Adj v y) := by
    ext y
    simp [G.mem_neighborFinset]
  have hExp (v x : Fin n) :
      bareContacts G (univ.filter (fun y => G.Adj v y)) x =
        ∑ y ∈ univ.filter (fun y => G.Adj v y), if Bare G x y then (1 : ℕ) else 0 := by
    rw [bareContacts, Finset.card_filter]
  -- Normalise to univ sums and swap the independent root and outsider sums.
  have hL : (∑ v : Fin n, ∑ x ∈ coverOutsiders G v,
        bareContacts G (G.neighborFinset v) x) =
      ∑ v : Fin n, ∑ x : Fin n,
        if x ∈ coverOutsiders G v then
          (∑ y : Fin n, if G.Adj v y then
            (if Bare G x y then (1 : ℕ) else 0) else 0)
        else 0 := by
    simp only [coverOutsiders, hN, hExp, Finset.sum_filter, Finset.mem_filter,
      mem_univ, true_and]
  rw [hL, Finset.sum_comm]
  have hpush (x : Fin n) :
      (∑ v : Fin n, if x ∈ coverOutsiders G v then
          (∑ y : Fin n, if G.Adj v y then
            (if Bare G x y then (1 : ℕ) else 0) else 0)
        else 0) =
      ∑ y : Fin n, ∑ v : Fin n,
        if x ∈ coverOutsiders G v ∧ G.Adj v y ∧ Bare G x y then (1 : ℕ) else 0 := by
    calc
      (∑ v : Fin n, if x ∈ coverOutsiders G v then
          (∑ y : Fin n, if G.Adj v y then
            (if Bare G x y then (1 : ℕ) else 0) else 0)
        else 0)
          = ∑ v : Fin n, ∑ y : Fin n,
              if x ∈ coverOutsiders G v ∧ G.Adj v y ∧ Bare G x y then (1 : ℕ) else 0 := by
            apply sum_congr rfl
            intro v _
            by_cases hx : x ∈ coverOutsiders G v
            · rw [if_pos hx]
              apply sum_congr rfl
              intro y _
              by_cases hy : G.Adj v y <;> by_cases hb : Bare G x y <;>
                simp [hx, hy, hb]
            · rw [if_neg hx]
              rw [sum_eq_zero]
              intro y _
              simp [hx]
      _ = ∑ y : Fin n, ∑ v : Fin n,
            if x ∈ coverOutsiders G v ∧ G.Adj v y ∧ Bare G x y then (1 : ℕ) else 0 :=
            Finset.sum_comm
  simp_rw [hpush]
  rw [Finset.sum_comm]
  -- Evaluate the inner root sum on the bare edge `xy`.
  have hinner (y x : Fin n) :
      (∑ v : Fin n,
        if x ∈ coverOutsiders G v ∧ G.Adj v y ∧ Bare G x y then (1 : ℕ) else 0) =
      if Bare G x y then G.degree y - 1 else 0 := by
    by_cases hb : Bare G x y
    · have hset : (univ.filter fun v =>
          x ∈ coverOutsiders G v ∧ G.Adj v y) = (G.neighborFinset y).erase x := by
        ext v
        simp only [mem_filter, mem_univ, true_and, coverOutsiders, mem_insert,
          mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hnot, hvy⟩
          exact ⟨fun hxv => hnot (Or.inl hxv.symm), hvy.symm⟩
        · rintro ⟨hvx, hvy⟩
          refine ⟨?_, hvy.symm⟩
          rintro (hxv | hvx')
          · exact hvx hxv.symm
          · exact hb.2 ⟨v, hvx', hvy.symm⟩
      have hcond : ∀ v, (x ∈ coverOutsiders G v ∧ G.Adj v y ∧ Bare G x y) ↔
          (x ∈ coverOutsiders G v ∧ G.Adj v y) := by
        intro v
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hb⟩⟩
      rw [if_pos hb]
      simp only [hb, and_true]
      rw [← Finset.card_filter, hset, card_erase_of_mem, G.card_neighborFinset_eq_degree]
      exact (G.mem_neighborFinset y x).mpr hb.1.symm
    · rw [if_neg hb]
      apply sum_eq_zero
      intro v _
      simp [hb]
  simp_rw [hinner]
  -- `∑_x [Bare x y] * (d_y - 1) = bareDegree y * (d_y - 1)`.
  apply sum_congr rfl
  intro y _
  rw [show (∑ x : Fin n, if Bare G x y then G.degree y - 1 else 0)
      = ∑ x ∈ (univ.filter fun x => Bare G x y), (G.degree y - 1) by
        rw [Finset.sum_filter]]
  rw [sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hsym : (univ.filter fun x => Bare G x y) = (univ.filter fun x => Bare G y x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => bare_symm h, fun h => bare_symm h⟩
  rw [hsym]
  rfl

#print axioms sum_bareContacts_neighborFinset_eq
end Erdos151.Order67.G12
