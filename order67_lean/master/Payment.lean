import order67_lean.master.LiveGain
import order67_lean.selection32.Outer

/-! Keep the ambient labels during deletion. Record a payment for the
live marks and the remaining bare edges, and a separate credit for marks
outside the live set. The latter can be used for trimming only once. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {j : Nat} {p a : Int}

noncomputable def payAt (G : Host) (P : Set67) (x : V) : Int :=
  4 * (into (Trim.bare G) P x : Int) + 2 * into (marked G) (live G P) x

noncomputable def creditAt (G : Host) (P : Set67) (x : V) : Int :=
  (into (marked G) P x : Int) - into (marked G) (live G P) x

noncomputable def residual (G : Host) (P : Set67) : Int :=
  2 * mass (Trim.bare G) P P + mass (marked G) P P

/-- Every step has a genuine witness supported on the current set. -/
inductive Walk (G : Host) : Nat → Set67 → Int → Int → Prop where
  | root : Walk G 0 (fun _ => True) 0 0
  | step {j P p a x} : Walk G j P p a → live G P x →
      Walk G (j+1) (erase P x) (p + payAt G P x) (a + creditAt G P x)

theorem mass_univ (G : Host) : mass G (fun _ => True) (fun _ => True) = twice G := by
  rw [← sum_degree]
  apply total_congr
  intro x
  simp [keep,into,degree]

theorem pay_step (k : K4Free G) {x : V} (h : live G P x) :
    16 ≤ payAt G P x ∧ 0 ≤ creditAt G P x ∧
    residual G P = residual G (erase P x) + payAt G P x + 2 * creditAt G P x := by
  have lo : 8 ≤ into (marked G) (live G P) x :=
    Nat.le_trans (WitnessCore.live_degree k h)
      (count_mono fun _ e => ⟨e.2.2,e.1⟩)
  have le : into (marked G) (live G P) x ≤ into (marked G) P x :=
    count_mono fun _ e => ⟨WitnessCore.live_subset e.1,e.2⟩
  have del (F : Host) : mass F P P = mass F (erase P x) (erase P x) + 2*(into F P x : Int) :=
    Selection32.Outer.mass_add F (WitnessCore.live_subset h)
  have := del (Trim.bare G)
  have := del (marked G)
  unfold residual payAt creditAt
  omega

theorem accounting (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    (w : Walk G j P p a) :
    count P + j = 67 ∧ energy G P + 8 * (j : Int) ≤ exc (J G) ∧
    16 * (j : Int) ≤ p ∧ 0 ≤ a ∧
    residual G P + p + 2*a = 2 * twice (Trim.bare G) + twice (marked G) := by
  induction w with
  | root =>
    simp [count_all,energy,WitnessCore.live_all,J,residual,mass_univ]
  | step _ h ih =>
    have := size_step (WitnessCore.live_subset h)
    have := energy_erase k cap tests h
    have := pay_step k h
    omega

theorem energy_nonneg (k : K4Free G) (P : Set67) : 0 ≤ energy G P := by
  rw [energy,exc,← sum_weight,← total_zero]
  apply Exterior41.total_le
  intro v
  by_cases h : support (inherited G (live G P)) v
  · have : 8 ≤ degree (inherited G (live G P)) v := WitnessCore.live_degree k (show live G P v by obtain ⟨_,e⟩ := h; exact e.2.1)
    simp [weight,keep,h]
    omega
  simp [weight,keep,h,isolated h]

theorem stop_exists {j : Nat} {P : Set67} {p a : Int} (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    (w : Walk G j P p a) :
    ∃ i S b c, Walk G i S b c ∧ Colourable (inherited G S) := by
  by_cases good : Colourable (inherited G P)
  · exact ⟨_,_,_,_,w,good⟩
  obtain ⟨Q,v,s⟩ := WitnessCore.noncolourable_inherited_iff.mp good
  obtain ⟨x,hx⟩ := WitnessCore.support_nonempty v.2
  exact stop_exists k cap tests (w.step (WitnessCore.supported_live v s x hx))
termination_by (energy G P).toNat
decreasing_by
  have := energy_min k cap tests good
  have := energy_erase k cap tests (WitnessCore.supported_live v s x hx)
  omega

open ComparisonFloors in
theorem payment_floor (nine : Selection32.Nine34) (ten : Ten) (cap : Cap G)
    (size : count P + j = 67) {D : Host} {c : Paint} (trim : Trim.Valid G P D c) :
    4 * (val strong13 (67-j) : Int) ≤ 2 * mass (Trim.bare G) P P + mass D P P := by
  have bound := Selection32.validReduced13 nine ten (67-j)
  have b (t : Bool) := bound _ (Trim.ok trim t).triangleFree P
    (fromComparison cap (Trim.ok trim t)) (by omega)
  have := b true
  have := b false
  have := Trim.side_mass trim
  omega

end Erdos151.Order67.Master
