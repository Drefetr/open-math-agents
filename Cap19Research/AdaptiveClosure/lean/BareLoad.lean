import CompareInfra

/-! Charge internally bare edges touched by a walk. This file is a standalone
experiment using the existing Lean134 definitions. No endpoint is imported. -/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n j : ℕ} {G : SimpleGraph (Fin n)} {P S : Finset (Fin n)}
  {p a : ℤ} {x : Fin n}

private theorem bare_step (h4 : G.CliqueFree 4) (hx : Live G P x)
    (inc : S ⊆ P) (all : liveSet G P ⊆ S) :
    2 * loadOn G (P.erase x) (S.erase x) + payAt G P x + 2 * creditAt G P x + 16 +
      2 * (mass (bare G) S - mass (bare G) (S.erase x)) ≤ 2 * loadOn G P S := by
  have mem := all (mem_filter.mpr ⟨hx.mem,hx⟩)
  have m := into_mono (markedGraph G) all x
  have erase (F : SimpleGraph (Fin n)) : into F (S.erase x) x = into F S x := by
    simpa [into,incidence] using sum_erase_add S (incidence F x) mem
  have low : 8 ≤ into (markedGraph G) (liveSet G P) x := by
    rw [into_card]
    exact_mod_cast live_degree h4 hx
  rw [load_erase G inc mem]
  unfold payAt weighted creditAt
  rw [erase, erase]
  have mb := mass_erase (bare G) mem
  omega

theorem walk_bare_mass (h4 : G.CliqueFree 4) (w : Walk G j P p a) :
    (P ∩ activeSet G).card + j = supportSize G ∧
    2 * loadOn G P (P ∩ activeSet G) + p + 2*a + 16*j +
      2 * (mass (bare G) (activeSet G) - mass (bare G) (P ∩ activeSet G)) ≤
      2 * loadOn G univ (activeSet G) := by
  induction w with
  | root => rw [univ_inter]; exact ⟨rfl,by omega⟩
  | @step j P p a x prev hx ih =>
    have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
    have step := bare_step h4 hx inter_subset_left live_in_active
    have change := card_erase_add_one (live_in_active live)
    rw [show P.erase x ∩ activeSet G = (P ∩ activeSet G).erase x by
      ext v
      simp]
    exact ⟨by omega,by omega⟩

private theorem mass_tail (F : SimpleGraph (Fin n)) (sub : S ⊆ P) (z : ℤ) :
    ((P \ S).card : ℤ)*z - (∑ v ∈ P, max 0 (z-into F P v)) ≤ mass F P - mass F S := by
  have pay : (∑ v ∈ P \ S, (z - max 0 (z-into F P v))) ≤ ∑ v ∈ P \ S, into F P v :=
    sum_le_sum fun v _ => by omega
  have losses : (∑ v ∈ P \ S, max 0 (z-into F P v)) ≤ ∑ v ∈ P, max 0 (z-into F P v) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun v _ _ => le_max_left ..
  have keep : mass F S ≤ ∑ v ∈ S, into F P v :=
    sum_le_sum fun v _ => into_mono F sub v
  have parts := sum_sdiff (f := into F P) sub
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at pay
  unfold mass at keep ⊢
  omega

/-- For any integer threshold z, pay twice the sum of the j smallest initial
bare degrees into the active set, represented by a clipped row expression. -/
theorem walk_bare_price (h4 : G.CliqueFree 4) (w : Walk G j P p a) (z : ℤ) :
    2 * loadOn G P (P ∩ activeSet G) + p + 2*a + 16*j +
      2 * ((j : ℤ)*z - ∑ v ∈ activeSet G, max 0 (z-into (bare G) (activeSet G) v)) ≤
      2 * loadOn G univ (activeSet G) := by
  obtain ⟨size,base⟩ := walk_bare_mass h4 w
  have sub : P ∩ activeSet G ⊆ activeSet G := inter_subset_right
  have aux := mass_tail (bare G) sub z
  have count : (activeSet G \ (P ∩ activeSet G)).card = j := by
    have := card_sdiff_add_card_eq_card sub
    change (P ∩ activeSet G).card + j = (activeSet G).card at size
    omega
  rw [count] at aux
  omega

#print axioms walk_bare_price

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
