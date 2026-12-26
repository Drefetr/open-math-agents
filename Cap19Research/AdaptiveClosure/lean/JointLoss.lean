import Revenue
import CompareInfra

/-! Joint loss counters. Exactly twelve lost vertices have a sharper
Turán bound. Split and whole losses spend the same support slack. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P F : Finset (Fin n)} {x : Fin n}

theorem energy_even (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :
    ∃ z : ℤ, energy G P = 2*z := by
  unfold energy exc
  rw [twice_eq_edges]
  exact ⟨Erdos151.GeneralAllowance.graphEdgeCount (restrict (markedGraph G) (liveSet G P)) - 4 * (order (restrict (markedGraph G) (liveSet G P)) : ℤ), by ring⟩

theorem energy_erase_twelve (h4 : G.CliqueFree 4) (hx : Live G P x)
    (size : (liveSet G P \ liveSet G (P.erase x)).card = 12) :
    energy G (P.erase x) + 2 * extraAt G P x ≤ energy G P := by
  have sub := liveSet_subset (G := G) (erase_subset x P)
  have free : (markedGraph G).CliqueFree 4 := h4.anti (fun _ _ e => e.1)
  have lost : x ∈ liveSet G P \ liveSet G (P.erase x) :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx.mem,hx⟩,
      fun h => notMem_erase x P (mem_filter.mp h).1⟩
  have bound := Erdos151.Cap18.turan_mass free (liveSet G P \ liveSet G (P.erase x))
  have drop := Erdos151.Cap18.energy_drop_identity (markedGraph G) sub
  have keep := single_le_sum (f := fun y => Erdos151.Cap18.into (markedGraph G) (liveSet G P) y - 8)
    (fun y hy => live_weight_nonneg h4 (mem_sdiff.mp hy).1) lost
  rw [size] at bound drop
  norm_num at bound
  rw [energy_sum, energy_sum]
  unfold extraAt
  have same : Erdos151.Cap18.into (markedGraph G) (liveSet G P) x = into (markedGraph G) (liveSet G P) x := rfl
  change (∑ y ∈ liveSet G P, (into (markedGraph G) (liveSet G P) y - 8)) -
    (∑ y ∈ liveSet G (P.erase x), (into (markedGraph G) (liveSet G (P.erase x)) y - 8)) = _ at drop
  omega

/-- If the three loss categories cost u,v,w respectively, this per-row
supplement covers any category. A deleted vertex can be charged only once. -/
def supplement (β e u v w : ℤ) : ℤ :=
  let split := e - e%2
  let whole := 2*e - (β+β%2-8)
  max 0 (max (min 8 split-u) (max (split-v) (whole-w)))

set_option maxHeartbeats 900000 in
theorem joint_step (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) (hx : Live G P x) :
    ∃ a b t : ℕ, a+b+t ≤ 1 ∧
      (liveSet G (P.erase x)).card + 1 + 11*a + 12*b + (q-1)*t ≤ (liveSet G P).card ∧
      ∀ u v w : ℤ, energy G (P.erase x) + 8 + 2*extraAt G P x ≤ energy G P +
        u*a + v*b + w*t + supplement β (extraAt G univ x) u v w := by
  have mem : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
  have nn := live_weight_nonneg h4 mem
  have le : extraAt G P x ≤ extraAt G univ x := by
    unfold extraAt
    have := (into_mono (markedGraph G)
      (liveSet_subset (G := G) (subset_univ P)) x)
    omega
  have sub := liveSet_subset (G := G) (erase_subset x P)
  have size := card_sdiff_add_card_eq_card sub
  have shrink := liveSet_card_step hx
  by_cases small : (liveSet G P \ liveSet G (P.erase x)).card ≤ 11
  · refine ⟨0,0,0,by decide,by simpa,?_⟩
    intro u v w
    simpa only [Nat.cast_zero,mul_zero,add_zero] using
      (energy_erase_small h4 hx small).trans (le_add_of_nonneg_right
        (show 0 ≤ supplement β (extraAt G univ x) u v w from le_max_left ..))
  obtain ⟨i,hi⟩ := energy_even G P
  obtain ⟨j,hj⟩ := energy_even G (P.erase x)
  by_cases split : energy G (P.erase x) + 8 + extraAt G P x ≤ energy G P
  · by_cases twelve : (liveSet G P \ liveSet G (P.erase x)).card = 12
    · have drop := energy_erase_twelve h4 hx twelve
      refine ⟨1,0,0,by decide,by simp; omega,?_⟩
      intro u v w
      simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero]
      unfold supplement
      dsimp only
      omega
    refine ⟨0,1,0,by decide,by simp; omega,?_⟩
    intro u v w
    simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero]
    unfold supplement
    dsimp only
    omega
  obtain ⟨a,b,ha,hb,_,whole,drop⟩ := excess_step h4 sz fl hx (le_refl (extraAt G P x))
  have large : b = 1 ∧ energy G (P.erase x) + β ≤ energy G P := by
    rcases show a = 0 ∨ a = 1 by omega with h | h <;>
      rcases show b = 0 ∨ b = 1 by omega with g | g <;>
      simp only [h,g,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] at drop <;>
      unfold extraAt at * <;> omega
  rw [large.1] at whole
  refine ⟨0,0,1,by decide,by simpa using whole,?_⟩
  intro u v w
  simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero]
  unfold supplement
  dsimp only
  omega

#print axioms energy_erase_twelve
#print axioms joint_step
end
end Erdos151.Adaptive
