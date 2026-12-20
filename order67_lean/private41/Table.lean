import order67_lean.private41.Packing
import order67_lean.private41.Joint
import order67_lean.private41.Quad
import order67_lean.private41.TwoQuad
import order67_lean.private41.OneQuad
import order67_lean.private41.Thirteen
import order67_lean.private41.Cost
import order67_lean.private41.Mask17
import order67_lean.private41.Cheap
import order67_lean.private41.SixQuads
import order67_lean.private41.Matching
import order67_lean.private41.Labelled

/-! Local table consumption. Only the exceptional cases at d ≤ 10
use the outstanding search obligations. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {G F : Host} {A W Y : Set67} {D : V → Set67} {j : Nat}

theorem baseLimits (f : Family F A W D) :
    (count A = 8 → count W ≤ 17) ∧ (count A = 9 → count W ≤ 13) ∧
    (count A = 10 → count W ≤ 8) ∧ (count A = 11 → count W ≤ 5) ∧
    (count A = 12 → count W ≤ 2) ∧ (count A = 13 → count W = 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a
    exact w5 f.tf (fun S s b => by have := f.base S s b; omega)
  · intro a
    exact w4 f.tf (fun S s b => by have := f.base S s b; omega)
  · intro a
    exact w3 f.tf (fun S s b => by have := f.base S s b; omega)
  · intro a
    exact w2 f.tf (fun S s b => by have := f.base S s b; omega)
  · intro a
    exact w1 f.tf (fun S s b => by have := f.base S s b; omega)
  · intro a
    exact w0 (F := F) (fun S s b => by have := f.base S s b; omega)

/-- The untruncated bound and its degree-sensitive counterpart use
the same excess sum, even at an empty group. -/
theorem three_budget (A : Set67) (D : V → Set67) :
    budget A D ≤ 3 * (count A : Int) + extra A D 3 := by
  unfold budget extra over
  rw [Int.mul_comm,← total_keep,← total_add]
  apply total_le
  intro x
  by_cases a : A x <;> simp [keep,a]
  omega

theorem Packing.clippedAtThree (p : Packing G F A Y W j) (s : V → Int)
    (slots : ∀ x, A x → min (14 - (count A : Int)) (into G Y x : Int) ≤ s x)
    {k : Int} (refine3 : extra A (bareGroup G A Y) 3 ≤ k) :
    bill G A Y ≤ 3 * (count A : Int) + k ∧
      bill G A Y ≤ over A (fun x => min 3 (s x)) + k := by
  have := three_budget A (bareGroup G A Y)
  have := p.groups
  have := (p.prices s slots).2
  omega

theorem ten8_bound (f : Family F A W D) (a : count A = 10) (z : count W = 8) :
    budget A D ≤ 24 := by
  have totalCost := ten8Cost f a z
  have low : budget A D ≤ total (fun x => keep (A x) 2) + over A (fun x => cost F W (D x)) := by
    unfold budget over
    rw [← total_add]
    apply total_le
    intro x
    by_cases ax : A x
    · have := f.size x ax
      have := cost_nonneg F W (D x)
      simp only [keep,if_pos ax]
      by_cases big : count (D x) = 4
      · have := saturatedCost f ax (by omega)
        omega
      by_cases mid : count (D x) = 3
      · have := tripleCost f a z x ax mid
        omega
      omega
    · simp [keep,ax]
  rw [total_keep,a] at low
  omega

/-- Finite subproblems on the comparison alone. None quantifies over a
witness, a reduced host, contact totals or a row of the target table. -/
structure Checks : Prop where
  dense17 : Seventeen.NoMasks
  three17 : Mask17.Test
  pairs11 : Cheap.PairTest11
  joint7 : OneQuad.Test
  joint6 : FourQuads.RefinedTest
  joint5 : SixQuads.Test

theorem Checks.shapes (c : Checks) : ShapeTests := by
  refine ⟨Cheap.excludes (fun b => b.sharp c.dense17) c.pairs11,excludeTen8,?_,
    FourQuads.refined c.joint6,SixQuads.excludes c.joint5⟩
  intro F A W D f a z b n h
  rcases List.mem_cons.mp h with e|t
  · exact excludeThree7 f a z b n (List.mem_cons.mpr (.inl e))
  rcases List.mem_cons.mp t with e|u
  · exact TwoQuad.excludeTwo7 f a z b n (List.mem_cons.mpr (.inl e))
  · exact OneQuad.excludes c.joint7 f a z b n u

theorem eight17 (c : Checks) (f : Family F A W D) (a : count A = 8)
    (z : count W = 17) : budget A D ≤ 21 := by
  have b : Seventeen.Base F W :=
    ⟨f.tf,fun S s i => by have := f.base S s i; omega,z⟩
  have := b.sharp c.dense17
  have upper := charged_budget f (cost8 (Mask17.noMask17 c.dense17 c.three17) f a z)
  rw [deficit_eq,a,z] at upper
  omega

theorem nine12 (f : Family F A W D) (a : count A = 9)
    (z : count W = 12) : budget A D ≤ 26 := by
  have := deficit12 f a z
  have := charged_budget f (cost9 noMask12 f a z)
  omega

def Exceptional (d z : Nat) : Prop :=
  (d = 8 ∧ z = 17) ∨ (d = 9 ∧ z = 11) ∨ (d = 10 ∧ (z = 7 ∨ z = 6 ∨ z = 5))

theorem Packing.table (p : Packing G F A Y W j) (s : V → Int)
    (slots : ∀ x, A x → min (14 - (count A : Int)) (into G Y x : Int) ≤ s x)
    (checks : Exceptional (count A) (count W) → Checks) :
    Table (count A) (count W) (bill G A Y) (over A (fun x => min 3 (s x))) := by
  have f := p.family
  obtain ⟨e,n,t,l,b,k⟩ := baseLimits f
  have le := p.groups
  refine ⟨?_,?_,?_,?_,b,k⟩
  · intro a
    refine ⟨e a,fun z => Int.le_trans le (eight17 (checks (.inl ⟨a,z⟩)) f a z)⟩
  · intro a
    refine ⟨n a,fun z => Int.le_trans le (thirteen f a z),?_,?_⟩
    · intro z
      exact Int.le_trans le (nine12 f a z)
    · intro z
      have c := checks (.inr (.inl ⟨a,z⟩))
      have h := p.clippedAtThree s slots (nine11 c.shapes f a z)
      rw [a] at h
      exact h
  · intro a
    refine ⟨t a,fun z => Int.le_trans le (ten8_bound f a z),?_,?_,?_⟩
    · intro z
      have c := checks (.inr (.inr ⟨a,.inl z⟩))
      exact Int.le_trans le (ten7 c.shapes f a z)
    · intro z
      have c := checks (.inr (.inr ⟨a,.inr (.inl z)⟩))
      have h := p.clippedAtThree s slots (ten6 c.shapes f a z)
      rw [a] at h
      exact h
    · intro z
      have c := checks (.inr (.inr ⟨a,.inr (.inr z)⟩))
      have h := p.clippedAtThree s slots (ten5 c.shapes f a z)
      rw [a] at h
      exact h
  · intro a
    exact ⟨l a,fun z => Int.le_trans le ((eleven f a).1 z),
      fun z => Int.le_trans le (Labelled.bound26 f a z)⟩

end Erdos151.Order67.Private41
