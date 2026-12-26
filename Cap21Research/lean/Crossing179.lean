import Peak179

/-! A bare edge joining two deleted vertices is counted once, by the
    earlier endpoint. The extra price counts edges from a deleted
    vertex to an active survivor. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n k C q : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {D : Fin n → Finset (Fin n)} {z : Fin n}

private theorem deleted_mass (s : Series C q β G T z D P k p) (H : SimpleGraph (Fin n)) :
    (∑ y ∈ P \ T.erase z, 2*into H (D y) y) = mass H P - mass H (T.erase z) := by
  induction s with
  | stop hz lo en eq =>
    rw [show T \ T.erase z = {z} by ext y; by_cases h : y = z <;> simp [h,hz.mem],
      sum_singleton,eq,mass_erase H hz.mem]
    omega
  | @step P l x b hx least eq next ih =>
    have h : x ∈ P \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T.erase z).erase x = P.erase x \ T.erase z by
      ext; simp; tauto, ih,eq,mass_erase H hx.mem]
    omega

private theorem split_mass (H : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
    mass H univ - mass H F =
      (∑ y ∈ univ \ F, into H univ y) + ∑ y ∈ univ \ F, into H F y := by
  have swap : (∑ y ∈ F, into H (univ \ F) y) = ∑ y ∈ univ \ F, into H F y := by
    unfold into
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [incidence, H.adj_comm (u := i) (v := j)]
  have row (y) : into H (univ \ F) y + into H F y = into H univ y :=
    sum_sdiff (subset_univ F)
  have sub := sum_congr (s₁ := F) rfl (fun x _ => row x)
  rw [sum_add_distrib,swap] at sub
  have := sum_sdiff (f := into H univ) (subset_univ F)
  unfold mass
  change _ + _ = F.sum (into H univ) at sub
  rw [← this, ← sub]
  ring

theorem Series.crossing21 (s : Series 21 20 16 G T z D univ k p) :
    0 ≤ ∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y - into (bare G) univ y -
      into (bare G) (univ \ liveSet G univ) y) := by
  rw [sum_sub_distrib,sum_sub_distrib,deleted_mass s,split_mass]
  have h : (∑ y ∈ univ \ T.erase z, into (bare G) (univ \ liveSet G univ) y) ≤
      ∑ y ∈ univ \ T.erase z, into (bare G) (T.erase z) y :=
    sum_le_sum fun y _ => into_mono _ s.outside179 y
  omega

#print axioms Series.crossing21
end
end Erdos151.Adaptive
