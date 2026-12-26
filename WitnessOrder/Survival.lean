import WitnessOrder.CommonExterior

/-!
# Surviving positions in small witnesses

The exterior has too few edges for even one empty response. Otherwise
the link budget precludes any surviving set, and then *all* responses
must fit in that same exterior.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

theorem Stable.heavy_sub (s : Stable Q H A) : A ⊆ heavy Q H := by
  intro y hy
  have := s.pay y hy
  unfold wt at this
  exact mem_filter.mpr ⟨s.sub hy,by omega⟩

theorem heavy_load (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :
    (heavy Q H).card ≤ load Q H := by
  have t (y) (hy : y ∈ heavy Q H) : 1 ≤ wt Q y := by
    have := (mem_filter.mp hy).2
    unfold wt
    omega
  exact (by simpa only [load,sum_const,smul_eq_mul,mul_one] using sum_le_sum t :
    (heavy Q H).card ≤ load Q (heavy Q H)).trans (load_le Q (filter_subset _ _))

theorem eight_cut (k : Q.CliqueFree 4) (m : Minimal Q) (hx : x ∈ sites Q)
    (dx : Q.degree x = 8) (sub : A ⊆ Q.neighborFinset x)
    (ne : A.Nonempty) (other : (Q.neighborFinset x \ A).Nonempty) :
    2 ≤ cutMass Q A (Q.neighborFinset x \ A) := by
  let H := Q.neighborFinset x
  have hard : Firm Q H := hard_link m hx
  have size : H.card = 8 := (card_neighborFinset_eq_degree _ _).trans dx
  have line : (H \ A).card + A.card = H.card := card_sdiff_add_card_eq_card sub
  have a := card_pos.mpr ne
  have b : 0 < (H \ A).card := card_pos.mpr other
  by_cases few : A.card ≤ 4
  · exact hard.exit_bound k (Subset.refl _) sub few (by omega)
  have e := hard.exit_bound k (Subset.refl _) (show H \ A ⊆ H from sdiff_subset)
    (by omega) (by rw [Finset.sdiff_sdiff_eq_self sub]; omega)
  rw [Finset.sdiff_sdiff_eq_self sub,cross_comm] at e
  exact e

theorem Stable.reserve (s : Stable Q H A) (t : 2 ≤ cutMass Q A (H \ A)) :
    (heavy Q H).card + 2 ≤ load Q H := by
  have hm : heavy Q (H \ A) = heavy Q H \ A := by
    ext i
    simp only [heavy,mem_filter,mem_sdiff]
    tauto
  have h := heavy_load Q (H \ A)
  rw [hm] at h
  have parts : load Q (H \ A) + load Q A = load Q H := sum_sdiff s.sub
  have := card_sdiff_add_card_eq_card s.heavy_sub
  have := s.price
  omega

def Thin (Q : SimpleGraph (Fin n)) : Prop :=
  Q.edgeFinset.card ≤ 117 ∧ 2 * Q.edgeFinset.card ≤ order Q + 207

def Survives (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop :=
  ∀ v ∈ H, ∃ A, Stable Q H A ∧ A.Nonempty ∧ v ∉ A

theorem eight_survives {R : SimpleGraph (Fin 67)} {a : Fin 67}
    (k : R.CliqueFree 4) (m : Minimal R) (thin : Thin R)
    (dx : R.degree a = 8) (ok : Responds R a) : Survives R (R.neighborFinset a) := by
  let H := R.neighborFinset a
  have size : H.card = 8 := (card_neighborFinset_eq_degree _ _).trans dx
  have hx : a ∈ sites R := mem_sites.mpr (R.mem_support.mp
    ((R.degree_pos_iff_mem_support a).mp (by omega)))
  have gone {v} (r : Response R a v) : a ∉ sites r.residual := by
    intro h
    obtain ⟨t⟩ := r.kept h
    have := t.few
    rw [card_neighborFinset_eq_degree] at this
    omega
  intro v hv
  obtain ⟨r⟩ := ok v hv
  refine ⟨_,r.stable (gone r),?_,fun h => r.off (mem_inter.mp h).2⟩
  by_contra empty
  have budget := mass_mono_graph r.sub (far R a)
  rw [mass_of_sites (r.outside (gone r) empty)] at budget
  have := r.sixty
  have bound : mass R H ≤ 16 + 2*((heavy R H).card : ℤ) := (eight_load k m dx).2
  have price := far_mass k m hx
  rw [dx,← show H = R.neighborFinset a by rfl] at price
  have tight : load R H ≤ (heavy R H).card + 1 := by unfold Thin at thin; omega
  have few : mass R (far R a) ≤ 122 := by
    have := heavy_load R H
    unfold Thin at thin
    omega
  have outside (u) (hu : u ∈ H) : ∃ t : Response R a u, sites t.residual ⊆ far R a := by
    obtain ⟨t⟩ := ok u hu
    refine ⟨t,t.outside (gone t) ?_⟩
    intro ne
    have s := t.stable (gone t)
    have cut := eight_cut k m hx dx s.sub ne
      ⟨u,mem_sdiff.mpr ⟨hu,fun h => t.off (mem_inter.mp h).2⟩⟩
    exact (Nat.not_succ_le_self _) (s.reserve cut |>.trans tight)
  have := common_exterior k m hx dx outside few
  have := far_size hx
  have := heavy_load R H
  unfold Thin at thin
  omega

end
end Erdos151.GeneralLower.Order27
