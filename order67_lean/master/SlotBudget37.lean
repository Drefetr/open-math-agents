import order67_lean.master.Saturated37
import order67_lean.master.BusyLinks35
import order67_lean.master.TriangleSupply35

/-! Each marked edge at a user contributes two incidences to the link
or pays the missing incidence through the loss in the user's degree
budget. This works even when that edge lies in no minimal witness. -/
namespace Erdos151.Order67.Master.PureSide
open Reduction Exterior41 LowerPrices Busy35 Lower33
open scoped Classical
variable {G : Host} {a b c i x : V}

noncomputable def loss (G : Host) (v : V) : Int :=
  18 - (degree G v : Int) - Reduction.bareDegree G v

theorem positive (p : Partition G) (e : (marked G).adj a i) : active G i := by
  have t : (J G).adj a i := by rw [p.exactMarks]; exact e
  exact t.2.2

theorem loss_nonneg (f : Facts G) (p : Partition G) (e : (marked G).adj a i) :
    0 ≤ loss G i := by
  have := degree_le f.free f.cap i
  have := WitnessCore.active_low f.free f.cap (positive p e)
  unfold loss
  omega

theorem pair_cost (f : Facts G) (p : Partition G) (e : (marked G).adj a i) :
    2 ≤ (into G (G.adj a) i : Int) + loss G i := by
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp (positive p e)
  by_cases q : Q.adj a i
  · obtain ⟨y,z,ne,ay,iy,az,iz⟩ := w.2.two_triangles q
    have two : count (fun j => j = y) + count (fun j => j = z) ≤ into G (G.adj a) i :=
      count_disjoint_le (fun _ h => h.symm ▸ And.intro (w.1 ay).1 (w.1 iy).1)
        (fun _ h => h.symm ▸ And.intro (w.1 az).1 (w.1 iz).1)
        (fun _ h t => ne (h.symm.trans t))
    rw [count_singleton,count_singleton] at two
    have := loss_nonneg f p e
    omega
  have extra : degree Q i < degree (marked G) i :=
    count_lt (fun _ h => w.1 h) ((marked G).symm e) (fun h => q (Q.symm h))
  obtain ⟨z,za,zi⟩ := e.2
  have := first_hit (S := G.adj a) (G.symm za) (G.symm zi)
  have := WitnessCore.witness_degree f.free w s
  have := degree_split G i
  have := degree_le f.free f.cap i
  unfold loss
  omega

noncomputable def internal (G : Host) (a : V) : Int :=
  (Reduction.bareDegree G a : Int) - highBare G a

end Erdos151.Order67.Master.PureSide


/-! At a degree-thirteen zero, sum the link degrees above two,
charging every missing unit of a neighbour's degree as well. A
third common neighbour of a high outsider costs two further units. -/
namespace Erdos151.Order67.Master.PureSide.Loose
open Reduction Exterior41 LowerPrices Busy35
open scoped Classical
variable {G : Host} {v x i : V}

noncomputable def excess (G : Host) (v i : V) : Int :=
  (into G (G.adj v) i : Int) + loss G i - 2

theorem nonneg (f : Facts G) (p : Partition G) (a : (marked G).adj v i) :
    0 ≤ excess G v i := by
  have := pair_cost f p a
  unfold excess
  omega

theorem fuel_nonnegative (G : Host) (v : V) : 0 ≤ Pay.fuel G v := by
  unfold Pay.fuel
  rw [← Exterior41.total_zero]
  apply Exterior41.total_le
  intro x
  unfold keep
  simp only [Exterior41.total_zero]
  split <;> omega

theorem budget (f : Facts G) (d : degree G v = 13 ∨ degree G v = 12) :
    neighbours (marked G) (excess G v) v + 2 * Pay.fuel G v ≤
      (if degree G v = 13 then (9:Int) else 24) + 9*(highBare G v : Int) - 7*internal G v := by
  obtain ⟨_,L,_,_⟩ := completedLinks f.free
  have floor := physical_floor f.free f.cap v
  have basic := (Pay.basic_raw L.cover v).2
  let M := marked G
  have bound : Pay.rawSupply G (fun i => Exterior41.total (L.u i)) v +
      neighbours M (excess G v) v ≤
      15 * (degree M v : Int) + 8 * ((Reduction.bareDegree G v : Int) - highBare G v)
      + 24 * highBare G v := by
    rw [Pay.rawSupply,Pay.rawBare,Int.mul_sub]
    unfold neighbours
    change _ ≤ 15 * (count (M.adj v) : Int) +
      (8 * (count (Reduction.Bare G v) : Int) - 8 * highBare G v) + 24 * highBare G v
    unfold highBare
    simp only [← indicator,← total_mul,← total_sub,← total_add]
    apply Exterior41.total_le
    intro y
    have top := degree_le f.free f.cap y
    have split := degree_split G y
    by_cases edge : M.adj v y
    · have paired := M.symm edge
      have no : ¬ Reduction.Bare G v y := fun h => h.2 edge.2
      have lt := L.degree_lt paired
      have le : into G (G.adj v) y ≤ degree (L.F y) v :=
        count_mono fun z h => L.extendsLink y v z paired.1 h.2 h.1
      change (marked G).adj v y at edge
      change (marked G).adj y v at paired
      simp only [M,Links.u,Links.units,if_pos paired,keep,if_pos edge,if_pos edge.1,
        no,false_and,if_false,excess,loss]
      omega
    have z := L.off edge
    by_cases e : G.adj v y
    · have bare : Reduction.Bare G v y := ⟨e,fun h => edge ⟨e,h⟩⟩
      change ¬ (marked G).adj v y at edge
      by_cases h : 6 ≤ Reduction.bareDegree G y <;>
        simp [M,z,keep,e,edge,bare,h] <;> omega
    have bare : ¬ Reduction.Bare G v y := fun h => e h.1
    change ¬ (marked G).adj v y at edge
    simp [M,z,keep,e,edge,bare]

  have table : ∀ b : Fin 13, 156 ≤ contacts 12 b := by decide +kernel
  have table' : ∀ b : Fin 14, contacts 13 b = 186 := by decide +kernel
  have split := degree_split G v
  unfold M at bound
  unfold internal
  rcases d with d|d
  · have q : contacts (degree G v) (Reduction.bareDegree G v) = 186 := by
      rw [d]; exact table' ⟨Reduction.bareDegree G v,by omega⟩
    rw [q] at floor
    rw [if_pos d]
    omega
  have q : 156 ≤ contacts (degree G v) (Reduction.bareDegree G v) := by
    rw [d]; exact table ⟨Reduction.bareDegree G v,by omega⟩
  rw [if_neg (show degree G v ≠ 13 by omega)]
  omega

end Erdos151.Order67.Master.PureSide.Loose
