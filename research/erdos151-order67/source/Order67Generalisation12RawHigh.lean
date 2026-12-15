import Order67Generalisation12RawAll

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped BigOperators Classical

private theorem raw_bare_symm {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

noncomputable def rawBareCenters {n : Nat} (G : SimpleGraph (Fin n)) (v x : Fin n) :
    Finset (Fin n) := univ.filter fun y => Bare G v y ∧ Bare G x y

noncomputable def rawMarkedCenters {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v x : Fin n) : Finset (Fin n) :=
  (markedNbrs G v).filter fun y => G.Adj y x

theorem raw_high_pointwise {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v x : Fin n) :
    2 * contactB G v x + contactU G v x ≤
      2 * ((rawBareCenters G v x).card + (rawMarkedCenters G v x).card) := by
  classical
  let B := univ.filter fun y => G.Adj v y ∧ Bare G x y
  let U := contactUTarget G v x
  let Q := rawBareCenters G v x
  let M := rawMarkedCenters G v x
  have hb : B.card = contactB G v x := by
    unfold contactB
    congr 1
    ext y
    simp [B, mem_neighborFinset]
  have hu : U.card = contactU G v x := rfl
  have dis : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro y hyB hyU
    have hbar : Bare G x y := (Finset.mem_filter.mp hyB).2.2
    simp only [U, contactUTarget, Finset.mem_filter] at hyU
    exact contactU_incidence_not_bare G hyU.2 hbar
  have sub : B ∪ U ⊆ Q ∪ M := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · have ⟨hvy, hxy⟩ := (Finset.mem_filter.mp h).2
      by_cases b : Bare G v y
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, b, hxy⟩)
      · apply Finset.mem_union_right
        simp [M, rawMarkedCenters, markedNbrs, hvy, b, hxy.1.symm]
    · simp only [U, contactUTarget, Finset.mem_filter] at h
      obtain ⟨hy, z, hz, hyz⟩ := h
      have hmark := (common_witness_marked hy hz hyz).1
      have hbvy : ¬ Bare G v y := by
        intro hby
        simp only [markedNbrs, Finset.mem_filter, mem_univ, true_and] at hmark
        exact hmark.2 (raw_bare_symm hby)
      simp only [commonNeighbours, Finset.mem_filter, mem_univ, true_and] at hy
      apply Finset.mem_union_right
      simp [M, rawMarkedCenters, markedNbrs, hy.1, hy.2.symm, hbvy]
  have hh := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, hb, hu] at hh
  have cap := Finset.card_union_le Q M
  change 2 * contactB G v x + contactU G v x ≤ 2 * (Q.card + M.card)
  omega

private theorem raw_incidence_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (r : α → β → Prop) [DecidableRel r] :
    (∑ x ∈ S, (T.filter (r x)).card) =
      ∑ y ∈ T, (S.filter fun x => r x y).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

theorem raw_marked_root_le {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (s : Nat) (hd : ∀ y, G.degree y ≤ s) (v : Fin n) :
    (∑ x ∈ outsiderSet G v, (rawMarkedCenters G v x).card) ≤
      (markedNbrs G v).card * (s - 2) := by
  classical
  unfold rawMarkedCenters
  rw [raw_incidence_sum]
  calc
    _ ≤ ∑ y ∈ markedNbrs G v, (s - 2) := by
      apply Finset.sum_le_sum
      intro y hy
      simp only [markedNbrs, Finset.mem_filter, mem_univ, true_and] at hy
      obtain ⟨hvy, hb⟩ := hy
      have hcap := marked_neighbour_outsider_cap G hvy hb
      have he : ((outsiderSet G v).filter (G.Adj y)) =
          ((G.neighborFinset y).filter fun x => x ≠ v ∧ ¬ G.Adj v x) := by
        ext x
        simp only [outsiderSet, Finset.mem_filter, mem_univ, true_and, mem_neighborFinset]
        tauto
      rw [he]
      have := hd y
      omega
    _ = _ := by simp [Finset.sum_const, smul_eq_mul]

theorem raw_bare_exact {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R : Finset (Fin n)) :
    (∑ v ∈ R, ∑ x ∈ outsiderSet G v, (rawBareCenters G v x).card) =
      ∑ y : Fin n, (R.filter (Bare G y)).card * (bareDegree G y - 1) := by
  classical
  have hswap (v : Fin n) :
      (∑ x ∈ outsiderSet G v, (rawBareCenters G v x).card) =
      ∑ y : Fin n, if Bare G y v then bareDegree G y - 1 else 0 := by
    unfold rawBareCenters
    rw [raw_incidence_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hb : Bare G y v
    · have hv := raw_bare_symm hb
      have he : ((outsiderSet G v).filter fun x => Bare G v y ∧ Bare G x y) =
          (univ.filter (Bare G y)).erase v := by
        ext x
        simp only [outsiderSet, Finset.mem_filter, mem_univ, true_and, mem_erase, hv]
        constructor
        · intro h
          exact ⟨h.1.1, raw_bare_symm h.2⟩
        · intro h
          have hxy := raw_bare_symm h.2
          exact ⟨⟨h.1, fun evx => hv.2 ⟨x, evx.symm, hxy.1⟩⟩, hxy⟩
      rw [if_pos hb, he, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨mem_univ _, hb⟩)]
      rfl
    · have hv : ¬ Bare G v y := fun h => hb (raw_bare_symm h)
      simp [hb, hv]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, smul_eq_mul]

theorem raw_high_le {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (s : Nat) (hd : ∀ y, G.degree y ≤ s) :
    (∑ p ∈ clipPairs G (highSet G), (2 * contactB G p.1 p.2 + contactU G p.1 p.2)) ≤
      2 * ((∑ y : Fin n, highBareContacts G y * (bareDegree G y - 1)) +
        (∑ v ∈ highSet G, (markedNbrs G v).card * (s - 2))) := by
  classical
  rw [clip_pairs_sum_eq_nested]
  calc
    _ ≤ ∑ v ∈ highSet G, ∑ x ∈ outsiderSet G v,
        (2 * ((rawBareCenters G v x).card + (rawMarkedCenters G v x).card)) := by
      exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => raw_high_pointwise G v x
    _ = 2 * ((∑ v ∈ highSet G, ∑ x ∈ outsiderSet G v, (rawBareCenters G v x).card) +
        (∑ v ∈ highSet G, ∑ x ∈ outsiderSet G v, (rawMarkedCenters G v x).card)) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, Nat.mul_add]
    _ ≤ _ := by
      rw [raw_bare_exact]
      change 2 * ((∑ y : Fin n, highBareContacts G y * (bareDegree G y - 1)) + _) ≤ _
      have hm := Finset.sum_le_sum (s := highSet G) (fun v _ => raw_marked_root_le G s hd v)
      omega

#print axioms raw_high_pointwise
#print axioms raw_marked_root_le
#print axioms raw_bare_exact
#print axioms raw_high_le
end Erdos151.Order67.G12
