import order67_lean.integration.Integration06
import order67_lean.private41.Slack
import order67_lean.failure65.Failure65
import order67_lean.r13survival.Certificate
import order67_lean.r13prices.Prices
import order67_lean.floor125.Floor125
import order67_lean.hall27.LocalHall
import order67_lean.histogram27.Histogram
import order67_lean.comparisonfloors.Ranges
import order67_lean.pathrank.Numbering
import order67_lean.lower33.Lower33

/-! A direct small-complement bound on the original active set. -/
namespace Erdos151.Order67.Review
open Reduction Exterior41 Lower33

variable {G Q : Host}

theorem omittedGain (k : K4Free G) (w : Witness G Q)
    (proper : order Q < supportSize G) (few : supportSize G ≤ order Q + 8) :
    exc Q + 8 ≤ exc (J G) := by
  let D : Set67 := fun x => active G x ∧ ¬ support Q x
  have sub : ∀ v, support Q v → active G v := fun _ h => WitnessCore.support_sub_active w h
  have eq : count D + order Q = supportSize G := by
    refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) sub (fun _ h => h.2)) ?_
    apply count_cover_le
    intro x hx
    by_cases h : support Q x
    · exact .inr h
    · exact .inl ⟨hx,h⟩
  have lower : (count D : Int) * (9 - (count D : Int)) ≤ mass (J G) D (support Q) := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro x
    by_cases h : D x
    · have small : into (J G) (complement (support Q)) x < count D := by
        apply count_lt (v := x) (fun y e => ⟨e.2.2.2,e.1⟩) h
        exact fun e => (J G).loopless _ e.2
      have := partition_degree (J G) (support Q) x
      have := minJ k x h.1
      simp only [keep, if_pos h]
      omega
    · simp [keep,h]
  have upper : mass (J G) (support Q) D ≤ exc (J G) - exc Q := by
    unfold exc
    rw [← sum_weight,← sum_weight,← total_sub]
    apply Exterior41.total_le
    intro x
    by_cases h : support Q x
    · have s : support (J G) x := by obtain ⟨y,e⟩ := h; exact ⟨y,inside w e⟩
      have a : degree Q x + into (J G) D x ≤ degree (J G) x :=
        count_disjoint_le (fun _ e => inside w e) (fun _ e => e.2)
          (fun y e f => f.1.2 ⟨x,Q.symm e⟩)
      simp [weight,keep,h,s]
      omega
    · by_cases s : support (J G) x
      · have := minJ k x (by obtain ⟨_,e⟩ := s; exact e.2.1)
        simp [weight,keep,h,s,isolated h]
        omega
      · simp [weight,keep,h,s,isolated h,isolated s]
  rw [mass_symm] at lower
  have b : 8 ≤ (count D : Int) * (9 - (count D : Int)) := by
    have cases : count D = 1 ∨ count D = 2 ∨ count D = 3 ∨ count D = 4 ∨
        count D = 5 ∨ count D = 6 ∨ count D = 7 ∨ count D = 8 := by omega
    rcases cases with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  omega

theorem span32 (k : K4Free G) (floor27 : WitnessCore.OrderFloor G 27)
    (small : supportSize G ≤ 35) (low : ∀ Q, Witness G Q → 14 ≤ exc Q)
    (e : exc (J G) ≤ 20) (w : Witness G Q) : order Q = supportSize G := by
  have lo : 27 ≤ order Q := floor27 Q w
  have hi : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  by_cases h : order Q < supportSize G
  · have := omittedGain k w h (by omega)
    have := low Q w
    omega
  · omega

#print axioms omittedGain
#print axioms span32
end Erdos151.Order67.Review

namespace Erdos151.Order67.Review
open Reduction Exterior41 Lower33
variable {G : Host}

/-- Remaining obligations for the order-27 floor. The price side is concrete. -/
structure Early where
  groups : Private41.Checks
  positions : Failure.PositionCensus
  stars : Failure.StarCoverage
  rows : R13.Certificate R13.filteredRows

theorem data (a : Early) (k : K4Free G) (c : Cap G) :
    Inputs G (R13.book R13.filteredRows R13.rates) :=
  R13.inputs_of_survival (Private41.privateGroups k c a.groups)
    (Failure.failure a.positions a.stars G)
    (R13.survival_of_certificate k a.rows R13.rates_positive)

theorem original27 (a : Early) (k : K4Free G) (c : Cap G)
    (h : 30 ≤ highCount G) : WitnessCore.OrderFloor G 27 :=
  order27_of_30 k c h (data a k c)

/-- Keep the individual prescription input shared between 13 and 16. -/
structure Late (G : Host) : Prop where
  early : Floor125.Enumeration false
  late : Floor125.Enumeration true
  triple : LocalHall.TripleBound
  eight : LocalHall.NoEightMasks
  four : LocalHall.NoFourBases
  regions : Weighted27.RegionCaps G
  geometry : K4Free G → Cap G → (∀ v, degree G v ≤ 13) →
    33 ≤ highCount G → highCount G ≤ 40 →
    (∀ Q, Witness G Q → order Q = 27 → edges Q ≤ 124 → Floor125.Private40 G Q) ∧
    (∀ Q, Witness G Q → order Q = 27 → edges Q = 124 →
      Floor125.AllCaps40 Q → Floor125.RemainderInput Q) ∧
    (∀ Q, Witness G Q → order Q = 27 → edges Q = 124 →
      triangles Q = edges Q → Floor125.AllCaps40 Q → Floor125.Reversals Q)

theorem inputs (a : Early) (b : Late G) (k : K4Free G) (c : Cap G) :
    (∃ book, Inputs G book) ∧ Exterior41.Floor125 G ∧ Hall27 G ∧ Histogram27 G := by
  refine ⟨⟨_,data a k c⟩, Floor125.floor125 ?_ b.early b.late,
    LocalHall.hall27 b.triple b.eight b.four G, Weighted27.histogram27 b.regions⟩
  intro k' c' d h u
  obtain ⟨p,t,r⟩ := b.geometry k' c' d h u
  exact ⟨p,fun Q _ _ _ _ => Failure.generic a.positions a.stars Q,t,r⟩

theorem assemble (a : Early)
    (b : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      NoSigning F → Complete F → 33 ≤ highCount F → Late F)
    (lower : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) → 33 ≤ highCount H)
    (slices : ∀ H F : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      Threshold.Output H F → 33 ≤ highCount F → highCount F ≤ 39 →
      WitnessCore.OrderFloor F 28 → False) : Threshold.NoObstruction :=
  Threshold.combine lower (fun F k c bad n d h => inputs a (b F k c bad n d h) k c) slices

/-- Use the *individual* density assumption. No spanning or critical-cut
premise and no exclusion from the reduced interval is used. -/
theorem small32 (a : Early) (k : K4Free G) (c : Cap G) (h : highCount G = 32)
    (bad : ¬ Colourable (marked G)) (tables : PathRank.LocalTables)
    (density : ComparisonFloors.WitnessDensity G) (e : exc (J G) ≤ 20) :
    18 ≤ exc (J G) ∧ (∀ Q, Witness G Q → order Q = supportSize G) ∧
    (exc (J G) = 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G) := by
  have fl := original27 a k c (by omega)
  have small : supportSize G ≤ 35 := by
    have := WitnessCore.supportSize_add_highCount_of (WitnessCore.lowSupport k c)
    omega
  have span : ∀ Q, Witness G Q → order Q = supportSize G := by
    intro Q w
    refine span32 k fl small ?_ e w
    intro R t
    have lo : 27 ≤ order R := fl R t
    have := density R t
    omega
  obtain ⟨R,w⟩ := noncolourable_iff_witness.mp bad
  have den := density R w
  rw [span R w] at den
  have le := exc_le k w
  have rank := PathRank.rankOfTables k c tables
  exact ⟨atLeast18 k bad fl rank (by omega),span,
    fun eq => skipMiddle k bad rank (by omega) span⟩

#print axioms data
#print axioms original27
#print axioms inputs
#print axioms assemble
#print axioms small32
end Erdos151.Order67.Review
