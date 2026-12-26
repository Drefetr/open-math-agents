import Selection
import PriceModel

/-! Count each edge of the initial active set at its first deleted endpoint.
    Only edges to vertices still live can contribute to the marked demand.
    All bare edges to the remaining active set contribute to its crossing count. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)}

private theorem erased_mass (s : Series C q β G T z D P k p) (H : SimpleGraph (Fin n)) :
    (∑ x ∈ P \ T.erase z, 2 * into H (D x ∩ activeSet G) x) =
    mass H (P ∩ activeSet G) - mass H (T.erase z ∩ activeSet G) := by
  have step {R : Finset (Fin n)} {x : Fin n} (hx : Live G R x) :
      mass H (R ∩ activeSet G) =
      mass H (R.erase x ∩ activeSet G) + 2 * into H (R ∩ activeSet G) x := by
    rw [show R.erase x ∩ activeSet G = (R ∩ activeSet G).erase x by ext; simp]
    exact mass_erase H (live_in_active (mem_filter.mpr ⟨hx.mem,hx⟩))
  induction s with
  | stop hz _ _ eq =>
    rw [show T \ T.erase z = {z} by ext x; by_cases h : x = z <;> simp [h,hz.mem],
      sum_singleton,eq,step hz]
    omega
  | @step R l x b hx _ eq next ih =>
    have hx' : x ∈ R \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ hx',show (R \ T.erase z).erase x = R.erase x \ T.erase z by
      ext; simp; tauto,ih,eq,step hx]
    omega

/-- Twice the number of edges available at deletion equals their initial
    incidence sum on the deleted vertices plus the crossing to survivors. -/
theorem Series.activeEdges (s : Series C q β G T z D univ k p) (H : SimpleGraph (Fin n)) :
    (∑ x ∈ univ \ T.erase z, 2 * into H (D x ∩ activeSet G) x) =
    (∑ x ∈ univ \ T.erase z, into H (activeSet G) x) +
      ∑ x ∈ T.erase z ∩ activeSet G, into H (univ \ T.erase z) x := by
  let A := T.erase z ∩ activeSet G
  have sub : A ⊆ activeSet G := inter_subset_right
  have diff : activeSet G \ A = univ \ T.erase z := by
    ext x
    constructor
    · intro h
      exact mem_sdiff.mpr ⟨mem_univ _,fun h' =>
        (mem_sdiff.mp h).2 (mem_inter.mpr ⟨h',(mem_sdiff.mp h).1⟩)⟩
    · intro h
      have hx := (s.chosen h).2
      have on := (mem_inter.mp (live_in_active (mem_filter.mpr ⟨hx.mem,hx⟩))).2
      exact mem_sdiff.mpr ⟨on,fun i => (mem_sdiff.mp h).2 (mem_inter.mp i).1⟩
  have row (x) : into H (activeSet G \ A) x + into H A x = into H (activeSet G) x :=
    sum_sdiff sub
  have a := sum_congr (s₁ := A) rfl fun x _ => row x
  rw [sum_add_distrib,diff] at a
  change _ + _ = A.sum (into H (activeSet G)) at a
  have b := sum_sdiff (f := into H (activeSet G)) sub
  rw [diff] at b
  rw [erased_mass s,univ_inter]
  change mass H (activeSet G) - mass H A = _ + ∑ x ∈ A, into H (univ \ T.erase z) x
  unfold mass
  rw [← b,← a]
  ring

theorem Series.markedEdges (s : Series C q β G T z D univ k p) :
    2 * (∑ x ∈ univ \ T.erase z, (8 + extraAt G (D x) x)) ≤
    (∑ x ∈ univ \ T.erase z, ((cutRow G x).q : ℤ)) +
      ∑ x ∈ T.erase z ∩ activeSet G, into (markedGraph G) (univ \ T.erase z) x := by
  have qrow (x) : ((cutRow G x).q : ℤ) = into (markedGraph G) (activeSet G) x := by
    rw [into_card]; rfl
  simp only [qrow]
  rw [← s.activeEdges,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  have := into_mono (markedGraph G) (live_in_active (G := G) (P := D x)) x
  unfold extraAt
  omega

theorem Series.inactiveRemain (s : Series C q β G T z D univ k p) :
    (activeSet G)ᶜ ⊆ T.erase z := by
  intro x hx
  by_contra miss
  have live := (s.chosen (mem_sdiff.mpr ⟨mem_univ x,miss⟩)).2
  exact mem_compl.mp hx (mem_inter.mp (live_in_active (mem_filter.mpr ⟨live.mem,live⟩))).2

/-- A bare edge between two deleted vertices contributes zero to the
    signed sum, and each bare edge from a deletion to a survivor in the
    original active set contributes one. -/
theorem Series.bareCrossing (s : Series C q β G T z D univ k p) :
    (∑ x ∈ univ \ T.erase z, (2 * into (bare G) (D x) x - (cutRow G x).b - (cutRow G x).h)) =
      ∑ x ∈ T.erase z ∩ activeSet G, into (bare G) (univ \ T.erase z) x := by
  have split (x) {R : Finset (Fin n)} (h : (activeSet G)ᶜ ⊆ R) :
      into (bare G) (R ∩ activeSet G) x + (cutRow G x).h = into (bare G) R x := by
    rw [row_h,show R ∩ activeSet G = R \ (activeSet G)ᶜ by ext; simp]
    have he : ((degTo (bare G) (activeSet G)ᶜ x) : ℤ) = into (bare G) (activeSet G)ᶜ x := by
      rw [into_card]; rfl
    rw [he]
    exact sum_sdiff h
  have v := s.activeEdges (bare G)
  rw [← sub_eq_iff_eq_add'] at v
  rw [← v,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have a := split x ((s.inactiveRemain.trans (erase_subset _ _)).trans (s.chosen hx).1)
  have b := split x (subset_univ _)
  rw [univ_inter] at b
  have he : ((cutRow G x).b : ℤ) = into (bare G) univ x := by rw [into_card]; rfl
  omega

#print axioms Series.activeEdges
#print axioms Series.markedEdges
#print axioms Series.inactiveRemain
#print axioms Series.bareCrossing
end
end Erdos151.Adaptive
