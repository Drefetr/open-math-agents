import order67_lean.master.Spend35
import order67_lean.master.Initial34
import order67_lean.lowerprices.UnitsCover
import order67_lean.lowerprices.LinkCompletion

/-! At a marked donor the completed link degree pays for every
incident triangle. The remaining supply loses one unit per missing
bare edge below five and one per unit of total degree below thirteen. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G : Host}

theorem local_supply_exact35 (f : Facts G) (x : V) :
    (contacts (degree G x) (Reduction.bareDegree G x) : Int) + Pay.incoming G x +
    linkPairs (marked G) x ≤
      17 * (degree (marked G) x : Int) + 8 * ((Reduction.bareDegree G x : Int) - highBare G x)
      + 24 * highBare G x - neighbours (marked G) (fun y => 18 - (degree G y:Int) - Reduction.bareDegree G y) x := by
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have floor := physical_floor f.free f.cap x
  have basic := (Pay.basic_raw L.cover x).1
  apply Int.le_trans (Int.add_le_add_right (Int.le_trans
    (Int.add_le_add_right floor (Pay.incoming G x)) basic) (linkPairs (marked G) x))
  let M := marked G
  let F := cut M (M.adj x)
  change Pay.rawSupply G (fun v => Exterior41.total (L.u v)) x + twice F ≤ _
  rw [← sum_degree,Pay.rawSupply,Pay.rawBare,Int.mul_sub]
  unfold neighbours
  change _ ≤ 17 * (count (M.adj x) : Int) +
    (8 * (count (Reduction.Bare G x) : Int) - 8 * highBare G x) + 24 * highBare G x - _
  unfold highBare
  simp only [← indicator,← total_mul,← total_sub,← total_add]
  apply Exterior41.total_le
  intro y
  have top := degree_le f.free f.cap y
  have split := degree_split G y
  by_cases edge : M.adj x y
  · have paired := M.symm edge
    have no : ¬ Reduction.Bare G x y := fun h => h.2 edge.2
    have lt := L.degree_lt paired
    have le : degree F y ≤ degree (L.F y) x :=
      count_mono fun z h => L.extendsLink y x z paired.1 h.1.1 h.2.2.1
    change (marked G).adj x y at edge
    change (marked G).adj y x at paired
    simp only [M,Links.u,Links.units,if_pos paired,keep,if_pos edge,if_pos edge.1,
      no,false_and,if_false]
    omega
  have off : degree F y = 0 := count_empty fun _ h => edge h.2.1
  have z := L.off edge
  by_cases e : G.adj x y
  · have bare : Reduction.Bare G x y := ⟨e,fun h => edge ⟨e,h⟩⟩
    change ¬ (marked G).adj x y at edge
    by_cases h : 6 ≤ Reduction.bareDegree G y <;>
      simp [M,off,z,keep,e,edge,bare,h] <;> omega
  have bare : ¬ Reduction.Bare G x y := fun h => e h.1
  change ¬ (marked G).adj x y at edge
  simp [M,off,z,keep,e,edge,bare]

theorem local_supply_incoming35 (f : Facts G) (x : V) :
    (contacts (degree G x) (Reduction.bareDegree G x) : Int) + Pay.incoming G x +
    linkPairs (marked G) x ≤
      17 * (degree (marked G) x : Int) + 8 * ((Reduction.bareDegree G x : Int) - highBare G x)
      + 24 * highBare G x - neighbours (marked G) (fun y => 5 - (Reduction.bareDegree G y : Int)) x := by
  have h := local_supply_exact35 f x
  have le : neighbours (marked G) (fun y => 5 - (Reduction.bareDegree G y : Int)) x ≤
      neighbours (marked G) (fun y => 18 - (degree G y:Int) - Reduction.bareDegree G y) x :=
    neighbours_le fun y _ => by have := degree_le f.free f.cap y; omega
  omega

theorem local_supply35 (f : Facts G) (_p : Spend35.Exterior G) (_part : Initial34.Partition G)
    (x : V) (_a : active G x) :
    (contacts (degree G x) (Reduction.bareDegree G x) : Int) + linkPairs (marked G) x ≤
      17 * (degree (marked G) x : Int) + 8 * ((Reduction.bareDegree G x : Int) - highBare G x)
      + 24 * highBare G x - neighbours (marked G) (fun y => 5 - (Reduction.bareDegree G y : Int)) x := by
  have := local_supply_incoming35 f x
  have := (Pay.incoming_bounds f.free f.cap x).1
  omega

theorem local_supply_basic35 (f : Facts G) (p : Spend35.Exterior G)
    (part : Initial34.Partition G) (x : V) (a : active G x) :
    (contacts (degree G x) (Reduction.bareDegree G x) : Int) + linkPairs (marked G) x ≤
      17 * (degree (marked G) x : Int) + 8 * ((Reduction.bareDegree G x : Int) - highBare G x)
      + 24 * highBare G x := by
  have localBound := local_supply35 f p part x a
  have nn : 0 ≤ neighbours (marked G) (fun y => 5 - (Reduction.bareDegree G y : Int)) x := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro y
    by_cases h : (marked G).adj x y
    · have inside : (J G).adj x y := by rw [p.exactMarks]; exact h
      have := WitnessCore.active_low f.free f.cap inside.2.2
      simp only [keep,if_pos h]
      omega
    simp [keep,h]
  omega

#print axioms local_supply35
#print axioms local_supply_basic35
end Erdos151.Order67.Master
