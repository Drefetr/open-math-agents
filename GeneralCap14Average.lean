import GeneralLower

/-!
A fixed-size restriction of any designated set of vertices.
Only the total weighted degree is used. This is deterministic and does
not need any property of critical supports or live deletion choices.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

noncomputable section

variable {n : ℕ} {G Q : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {x : Fin n}

/-- Bare incidences have weight two, marked incidences have weight one. -/
def weighted (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  2 * into (bare G) P x + into (markedGraph G) P x

def loadOn (G : SimpleGraph (Fin n)) (P S : Finset (Fin n)) :=
  ∑ x ∈ S, weighted G P x

def orderedPairs (s : ℕ) : ℤ := (s : ℤ) * (s - 1)

theorem weighted_drop (G : SimpleGraph (Fin n)) (hx : x ∈ P) :
    residual G P = residual G (P.erase x) + 2 * weighted G P x := by
  unfold residual weighted
  rw [mass_erase (bare G) hx,mass_erase (markedGraph G) hx]
  ring

/-- The row of x and its column on the remaining designated vertices
are the two disjoint contributions lost on deletion. -/
theorem load_erase (G : SimpleGraph (Fin n)) (inc : S ⊆ P) (hx : x ∈ S) :
    loadOn G P S = loadOn G (P.erase x) (S.erase x) +
      weighted G P x + weighted G (S.erase x) x := by
  have row (F : SimpleGraph (Fin n)) :
      (∑ y ∈ S.erase x, into F P y) =
        (∑ y ∈ S.erase x, into F (P.erase x) y) + into F (S.erase x) x := by
    unfold into
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have sym : incidence F x y = incidence F y x := by simp [incidence,F.adj_comm (u := x)]
    rw [sym,sum_erase_add _ _ (inc hx)]
  have rb := row (bare G)
  have rm := row (markedGraph G)
  unfold loadOn
  rw [← sum_erase_add S (weighted G P) hx]
  simp only [weighted,sum_add_distrib,← mul_sum]
  omega

theorem load_drop (G : SimpleGraph (Fin n)) (inc : S ⊆ P) (hx : x ∈ S) :
    loadOn G P S - 2 * weighted G P x ≤ loadOn G (P.erase x) (S.erase x) := by
  have le := (erase_subset x S).trans inc
  have tb := into_mono (bare G) le x
  have tm := into_mono (markedGraph G) le x
  rw [load_erase G inc hx]
  unfold weighted
  omega

private theorem step_average {s t : ℕ} {l l' w d : ℤ}
    (lo : 2 ≤ t) (lt : t < s) (cost : l - 2*w ≤ l') (mx : l ≤ s*w)
    (prev : (orderedPairs (s-1) - orderedPairs t) * l' ≤ orderedPairs (s-1) * d) :
    (orderedPairs s - orderedPairs t) * l ≤ orderedPairs s * (d + 2*w) := by
  have a : 0 ≤ orderedPairs t :=
    mul_nonneg (by omega) (by omega)
  have b : 0 ≤ orderedPairs (s-1) - orderedPairs t := sub_nonneg.mpr
    (mul_le_mul (by omega) (by omega) (by omega) (by omega))
  have first := (mul_le_mul_of_nonneg_left cost b).trans prev
  have lhs := mul_le_mul_of_nonneg_left first (show 0 ≤ (s:ℤ) by omega)
  have rhs := mul_le_mul_of_nonneg_left mx a
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℤ)-2 by omega)
  unfold orderedPairs at lhs rhs ⊢
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at lhs
  linarith only [lhs,rhs]

/-- Keep t vertices of S and all of P outside S. The discount is the
probability that at least one endpoint of an internal pair is removed.
A crossing edge loses both orientations when its endpoint in S is removed,
so the same bound works with only the incidence in S charged. -/
theorem restrict_average (G : SimpleGraph (Fin n)) {P S : Finset (Fin n)} (inc : S ⊆ P)
    {t : ℕ} (lo : 2 ≤ t) (room : t ≤ S.card) :
    ∃ R ⊆ P, (R ∩ S).card = t ∧ R.card + S.card = P.card + t ∧
      (orderedPairs S.card - orderedPairs t) * loadOn G P S ≤
      orderedPairs S.card * (residual G P - residual G R) := by
  by_cases eq : S.card = t
  · exact ⟨P,Subset.refl _,by rw [inter_eq_right.mpr inc,eq],by omega,by simp [eq]⟩
  obtain ⟨x,hx,mx⟩ := exists_max_image S (weighted G P) (card_pos.mp (by omega))
  have cmp : loadOn G P S ≤ S.card * weighted G P x := by
    simpa only [sum_const,nsmul_eq_mul,loadOn] using sum_le_sum mx
  have sm := card_erase_of_mem hx
  obtain ⟨R,sub,rs,sz,ineq⟩ :=
    restrict_average G (erase_subset_erase x inc) lo (by omega)
  have inside : R ∩ S = R ∩ S.erase x := by
    ext y
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1,(mem_erase.mp (sub h.1)).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have count := card_erase_add_one (inc hx)
  refine ⟨R,sub.trans (erase_subset ..),by rwa [inside],by omega,?_⟩
  rw [sm] at ineq
  have step := step_average lo (show t < S.card by omega) (load_drop G inc hx) cmp ineq
  rw [weighted_drop G (inc hx)]
  convert step using 2
  ring
termination_by S.card
decreasing_by omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
