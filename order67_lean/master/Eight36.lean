import order67_lean.master.DoubleCount36
import order67_lean.master.BusyPoint36

/-! Three zero outsiders rule out nine double groups. Eight groups
already require two units of active shortfall. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices
open scoped Classical
open private zero_adj triple from order67_lean.master.PureTwelve
variable {G : Host} {x a b c : V}

private def allowance (d b t : Nat) : Int :=
  17 * ((d:Int)-b) + 11*((b:Int)-t) + 24*t - contacts d b -
    2*(18-(d:Int)-b)

private theorem local_room (f : Facts G) (h : active G a) (d : highBare G a + 12 ≤ degree G a) :
    room G a ≤ 34 + 2*(13-(degree G a : Int)) := by
  have le := degree_le f.free f.cap a
  have b := WitnessCore.active_low f.free f.cap h
  have eq : room G a = allowance (degree G a) (Reduction.bareDegree G a) (highBare G a) := by
    have := degree_split G a
    unfold room allowance internal loss
    omega
  have table : ∀ i : Fin 6, ∀ j : Fin 2, ∀ k : Fin 2,
      k.val ≤ i.val → k.val ≤ j.val →
      allowance (12+j.val) i.val k.val ≤ 34 + 2*(13-((12+j.val:Nat):Int)) := by decide +kernel
  have z := table ⟨_,Nat.lt_succ_of_le b⟩ ⟨degree G a-12,by omega⟩ ⟨highBare G a,by omega⟩
    (highBare_le G a) (by simp; omega)
  simp only [show 12+(degree G a-12) = degree G a by omega] at z
  rw [eq]; exact z

private theorem three (f : Facts G) (tri : Reduction.Tri G x y z)
    (ax : active G x) (ay : active G y) (az : active G z)
    (u : shortfall G (active G) ≤ 1) : 38 ≤ degree G x + degree G y + degree G z := by
  let q := fun i => 13 - (degree G i : Int)
  have le : Exterior41.total (fun i =>
      keep (i=x) (q x) + keep (i=y) (q y) + keep (i=z) (q z)) ≤
      shortfall G (active G) := by
    apply Exterior41.total_le
    intro i
    have xy : x ≠ y := fun e => G.loopless _ (e ▸ tri.1)
    have yz : y ≠ z := fun e => G.loopless _ (e ▸ tri.2.1)
    have xz : x ≠ z := fun e => G.loopless _ (e ▸ tri.2.2)
    by_cases ix : i=x
    · simp [keep,ix,xy,xz,ax,q]
    by_cases iy : i=y
    · simp [keep,iy,Ne.symm xy,yz,ay,q]
    by_cases iz : i=z
    · simp [keep,iz,Ne.symm xz,Ne.symm yz,az,q]
    have := degree_le f.free f.cap i
    simp only [keep,if_neg ix,if_neg iy,if_neg iz]
    split <;> omega
  rw [total_add,total_add,total_keep,total_keep,total_keep,count_singleton,count_singleton,
    count_singleton] at le
  unfold q at le
  omega

private theorem eight_cost (f : Facts G) (done : Complete G) (p : Exterior G)
    (x : V) (hx : Reduction.bareDegree G x = 12) (z : noContact G x = 3)
    (many : 8 ≤ count (double35 G x)) :
    count (double35 G x) ≤ 8 ∧ 2 ≤ shortfall G (active G) := by
  obtain ⟨i,j,k,si,sj,sk,ij,ik,jk⟩ := triple (S := Pure.zeros G x) (Nat.le_of_eq z.symm)
  have tri : Reduction.Tri G i j k :=
    ⟨zero_adj f.cap hx si sj ij,zero_adj f.cap hx sj sk jk,zero_adj f.cap hx sk si ik.symm⟩
  have ai := positive p tri.rotate.rotate.mark
  have aj := positive p tri.mark
  have ak := positive p tri.rotate.mark
  have d (v : V) (s : Pure.zeros G x v) : highBare G v + count (double35 G x) + 4 ≤ degree G v := by
    have t := busy_degree36 f done p hx v s
    rw [z,if_pos rfl] at t
    omega
  have := d i si
  have := d j sj
  have := d k sk
  have := local_room f ai (by omega)
  have := local_room f aj (by omega)
  have := local_room f ak (by omega)
  have := triangle_room f p hx si sj sk tri
  constructor
  · omega
  apply Int.le_of_not_gt
  intro h
  have := three f tri ai aj ak (by omega)
  omega

theorem atMostEight (f : Facts G) (done : Complete G) (p : Exterior G)
    (x : V) (hx : Reduction.bareDegree G x = 12) (z : noContact G x = 3) :
    count (double35 G x) ≤ 8 := by
  by_cases h : 8 ≤ count (double35 G x)
  · exact (eight_cost f done p x hx z h).1
  omega

theorem atMostSeven (f : Facts G) (done : Complete G) (p : Exterior G)
    (u : shortfall G (active G) ≤ 1) (x : V)
    (hx : Reduction.bareDegree G x = 12) (z : noContact G x = 3) :
    count (double35 G x) ≤ 7 := by
  by_cases h : 8 ≤ count (double35 G x)
  · have := (eight_cost f done p x hx z h).2
    omega
  omega

end Erdos151.Order67.Master.Spend36
