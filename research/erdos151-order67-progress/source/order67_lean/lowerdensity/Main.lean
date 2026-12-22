import order67_lean.lowerdensity.Density
import order67_lean.lowerdensity.Links

/-! Consumers for the original host. The general strict bound does not
use path rank. For the middle interval even the local prices can be
omitted by first restricting attention to T ≤ 31. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Lower33

variable {G Q : Host}

theorem Tables.localTests (t : Tables) (k : K4Free G) : LocalTests G :=
  fun _ w => t.tests (k.mono (w.1.trans (marked_sub G))) w.2

theorem Tables.density (t : Tables) (k : K4Free G) (cap : Cap G)
    (w : Witness G Q) (small : order Q ≤ 37) :
    760 * (order Q : Int) ≤ 1524 * exc Q ∧ (order Q : Int) < 2 * exc Q :=
  ⟨weakPrice k cap w (t.localTests k Q w), individual k cap w (t.localTests k Q w) small⟩

/-- The same original witnesses work after any deletion. -/
theorem Tables.live (t : Tables) (k : K4Free G) (cap : Cap G)
    (highs : 30 ≤ highCount G) (fl : WitnessCore.OrderFloor G 24)
    (Y : Set67) (bad : ¬ Colourable (inherited G Y)) :
    (count (WitnessCore.live G Y) : Int) < 2 * exc (liveJ G Y) := by
  have inc : count (WitnessCore.live G Y) ≤ supportSize G :=
    count_mono fun _ ⟨_,w,_,hx⟩ => WitnessCore.support_sub_active w hx
  have size := atMost37 k cap highs
  exact liveTransfer k bad fl (by omega) (strict k cap size (t.localTests k))

theorem pathFloor (fl : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (w : Witness G Q) (small : order Q ≤ 31) : 18 ≤ exc Q := by
  have lo : 27 ≤ order Q := fl Q w
  have := even_exc Q
  by_cases h : exc Q ≤ 16
  · have := rank Q w (by omega) small (by omega)
    omega
  omega

/-- Only the order-32-and-up witnesses below the target excess need
a local price proof to obtain the individual floor. -/
def LargeTests (G : Host) : Prop :=
  ∀ Q, Witness G Q → 32 ≤ order Q → exc Q ≤ 16 → PriceTests Q

theorem individual18 (k : K4Free G) (cap : Cap G) (highs : 30 ≤ highCount G)
    (fl : WitnessCore.OrderFloor G 27) (tests : LargeTests G) (rank : RankBound G)
    (w : Witness G Q) : 18 ≤ exc Q := by
  by_cases sm : order Q ≤ 31
  · exact pathFloor fl rank w sm
  have := even_exc Q
  by_cases h : exc Q ≤ 16
  · have size : order Q ≤ 37 := Nat.le_trans (WitnessCore.order_le_supportSize w)
      (atMost37 k cap highs)
    have := individual k cap w (tests Q w (by omega) h) size
    omega
  omega

/-- The extra input moves the first possible nonspanning excess from
22 to 26. At 22 the bare arithmetic with F ≥ 14 alone is inconclusive. -/
theorem span24 (k : K4Free G) (cap : Cap G) (highs : 30 ≤ highCount G)
    (fl : WitnessCore.OrderFloor G 27) (tests : LargeTests G) (rank : RankBound G)
    (e : exc (J G) ≤ 24) (w : Witness G Q) : support Q = active G := by
  funext x
  apply propext
  refine ⟨fun h => WitnessCore.support_sub_active w h,fun h => ?_⟩
  apply Classical.byContradiction
  intro no
  have := omittedGain k fl (atMost37 k cap highs) w ⟨x,h,no⟩
  have := individual18 k cap highs fl tests rank w
  omega

theorem delete24 (k : K4Free G) (cap : Cap G) (highs : 30 ≤ highCount G)
    (fl : WitnessCore.OrderFloor G 27) (tests : LargeTests G) (rank : RankBound G)
    (e : exc (J G) ≤ 24) (x : V) (h : active G x) :
    Colourable (inherited G (fun y => y ≠ x)) := by
  apply (WitnessCore.colourable_compl_iff_hit (D := fun y => y = x)).mpr
  intro Q w
  exact ⟨x,show support Q x by rw [span24 k cap highs fl tests rank e w]; exact h,rfl⟩

theorem skipDirect (k : K4Free G) (bad : ¬ Colourable (marked G))
    (fl : WitnessCore.OrderFloor G 27) (rank : RankBound G) (e : exc (J G) ≤ 18) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G := by
  by_cases small : supportSize G ≤ 31
  · have low : Individual14 G := by
      intro Q w
      have hi : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
      have := pathFloor fl rank w (by omega)
      omega
    exact Lower33.skipMiddle k bad rank e (span k fl (by omega) low (by omega))
  omega

theorem original (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (highs : 30 ≤ highCount G) (fl : WitnessCore.OrderFloor G 27)
    (tables : Tables) (rank : RankBound G) :
    (supportSize G : Int) < 2 * exc (J G) ∧ 18 ≤ exc (J G) ∧
    (exc (J G) ≤ 20 → (∀ Q, Witness G Q → order Q = supportSize G) ∧
      (∀ x, active G x → Colourable (inherited G (fun y => y ≠ x)))) ∧
    (exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G) := by
  have bound := atMost37 k cap highs
  have tests := tables.localTests k
  exact ⟨transfer k bad fl bound (strict k cap bound tests),
    LowerDensity.atLeast18 k cap bad highs fl tests rank,smallExcess k cap highs fl tests,
    LowerDensity.skipMiddle k cap bad highs fl tests rank⟩

end Erdos151.Order67.LowerDensity
