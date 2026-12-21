import order67_lean.master.H37Twin
import order67_lean.master.Five35Geometry

namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open Spend36 (internal loss room)
variable {G : Host} {x a b c i : V}
theorem pair_cost (f : Facts G) (act : ∀ v, 8 ≤ degree (marked G) v → active G v) (e : (marked G).adj a i) (low : ¬ high G i) :
    2 ≤ (into G (G.adj a) i : Int) + loss G i := by
  have lo : Reduction.bareDegree G i ≤ 5 := Nat.le_of_not_gt low
  have top := degree_le f.free f.cap i
  have nn : 0 ≤ loss G i := by unfold loss; omega
  by_cases small : degree (marked G) i < 8
  · obtain ⟨z,za,zi⟩ := e.2
    have := first_hit (S := G.adj a) (G.symm za) (G.symm zi)
    have := degree_split G i
    unfold loss
    omega
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp (act i (by omega))
  by_cases q : Q.adj a i
  · obtain ⟨y,z,ne,ay,iy,az,iz⟩ := w.2.two_triangles q
    have two : count (fun j => j = y) + count (fun j => j = z) ≤ into G (G.adj a) i :=
      count_disjoint_le (fun _ h => h.symm ▸ And.intro (w.1 ay).1 (w.1 iy).1)
        (fun _ h => h.symm ▸ And.intro (w.1 az).1 (w.1 iz).1)
        (fun _ h t => ne (h.symm.trans t))
    rw [count_singleton,count_singleton] at two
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

theorem two_users (f : Facts G) (stop : NoSigning G) (act : ∀ v, 8 ≤ degree (marked G) v → active G v) (d : Reduction.bareDegree G x = 12)
    (ha : Pure.zeros G x a) (hb : Pure.zeros G x b) (hc : Pure.zeros G x c)
    (tri : Reduction.Tri G a b c) {S : Set67}
    (bad : ∀ y, (marked G).adj a y → y ≠ b → y ≠ c → high G y → S y) :
    2*(count (double35 G x) : Int) + loss G b + loss G c ≤
      mass G (users G x a) (G.adj a) + 2*internal G a + neighbours (marked G) (loss G) a + 3*(count S:Int) := by
  let U := users G x a
  have h := many_users f.cap d ha
  have l : 2*(count (double35 G x) : Int) ≤ (count U : Int)*2 := by unfold U; omega
  apply Int.le_trans (Int.add_le_add_right (Int.add_le_add_right l _) _)
  have pt (v : V) : Exterior41.total (fun y => keep (y = v) (loss G v)) = loss G v := by
    rw [total_keep,count_singleton]; simp
  rw [← pt b,← pt c,← total_keep,← total_add,← total_add]
  rw [← indicator,← total_mul]
  unfold internal Reduction.bareDegree highBare mass neighbours
  rw [← indicator,← indicator,← total_sub,← total_mul,← total_add,← total_add,← total_add]
  apply Exterior41.total_le
  intro y
  have bc : b ≠ c := fun t => G.loopless _ (t ▸ tri.2.1)
  by_cases yb : y = b
  · subst y
    have off : ¬ U b := fun u => (user_off u).2.2 hb
    have nb : ¬ Reduction.Bare G a b := fun t => t.2 tri.mark.2
    simp [U] at off
    by_cases sb : S b <;> simp [keep,U,off,bc,tri.mark,nb,sb]
  by_cases yc : y = c
  · subst y
    have off : ¬ users G x a c := fun u => (user_off u).2.2 hc
    have edge := (marked G).symm tri.marked_tri.2.2
    have nb : ¬ Reduction.Bare G a c := fun t => t.2 edge.2
    by_cases sc : S c <;> simp [keep,U,off,yb,edge,nb,sc]
  by_cases edge : (marked G).adj a y
  · have nb : ¬ Reduction.Bare G a y := fun t => t.2 edge.2
    by_cases hi : high G y
    · have off : ¬ users G x a y := fun h => (user_off h).1 hi
      have sy := bad y edge yb yc hi
      have := degree_split G y
      have := degree_le f.free f.cap y
      have pos := WitnessCore.support_iff_degree_pos.mp (show support (marked G) y from
        ⟨a,(marked G).symm edge⟩)
      have five : 5 ≤ degree (marked G) y := by
        apply Nat.le_of_not_gt
        intro h
        have := heavy_pure f.free stop (show degree (marked G) y ≤ 4 by omega)
        unfold high at hi
        omega
      simp [keep,U,off,edge,nb,yb,yc,sy,loss]
      omega
    have := pair_cost f act edge hi
    have n : 0 ≤ loss G y := by
      have := degree_le f.free f.cap y
      unfold high at hi
      unfold loss
      omega
    by_cases hit : users G x a y <;> by_cases sy : S y <;>
      simp [U,keep,edge,nb,hit,yb,yc,sy] <;> omega
  by_cases hit : users G x a y
  · have bare : Reduction.Bare G a y := ⟨hit.1.1,fun z => edge ⟨hit.1.1,z⟩⟩
    have low := (user_off hit).1
    change ¬ 6 ≤ Reduction.bareDegree G y at low
    by_cases sy : S y <;> simp [U,keep,hit,edge,bare,low,yb,yc,sy]
    omega
  by_cases bare : Reduction.Bare G a y <;> by_cases sy : S y <;>
    simp [U,keep,hit,edge,bare,yb,yc,sy]
  all_goals split <;> omega

end Erdos151.Order67.Master.H37
