import order67_lean.master.Spend36
import order67_lean.master.BusyLinks35
import order67_lean.master.TriangleSupply35

/-! Each marked edge at a user contributes two incidences to the link
or pays the missing incidence through the loss in the user's degree
budget. This works even when that edge lies in no minimal witness. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices Busy35 Lower33
open scoped Classical
variable {G : Host} {a b c i x : V}

noncomputable def loss (G : Host) (v : V) : Int :=
  18 - (degree G v : Int) - Reduction.bareDegree G v

theorem positive (p : Exterior G) (e : (marked G).adj a i) : active G i := by
  have t : (J G).adj a i := by rw [p.exactMarks]; exact e
  exact t.2.2

theorem loss_nonneg (f : Facts G) (p : Exterior G) (e : (marked G).adj a i) :
    0 ≤ loss G i := by
  have := degree_le f.free f.cap i
  have := WitnessCore.active_low f.free f.cap (positive p e)
  unfold loss
  omega

theorem pair_cost (f : Facts G) (p : Exterior G) (e : (marked G).adj a i) :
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

theorem two_users (f : Facts G) (p : Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : Pure.zeros G x a) (hb : Pure.zeros G x b) (hc : Pure.zeros G x c)
    (tri : Reduction.Tri G a b c) :
    2*(count (double35 G x) : Int) + loss G b + loss G c ≤
      mass G (users G x a) (G.adj a) + 2*internal G a + neighbours (marked G) (loss G) a := by
  let U := users G x a
  have h := many_users f.cap d ha
  have l : 2*(count (double35 G x) : Int) ≤ (count U : Int)*2 := by unfold U; omega
  apply Int.le_trans (Int.add_le_add_right (Int.add_le_add_right l _) _)
  have pt (v : V) : Exterior41.total (fun y => keep (y = v) (loss G v)) = loss G v := by
    rw [total_keep,count_singleton]; simp
  rw [← pt b,← pt c,← total_keep,← total_add,← total_add]
  unfold internal Reduction.bareDegree highBare mass neighbours
  rw [← indicator,← indicator,← total_sub,← total_mul,← total_add,← total_add]
  apply Exterior41.total_le
  intro y
  have bc : b ≠ c := fun t => G.loopless _ (t ▸ tri.2.1)
  by_cases yb : y = b
  · subst y
    have off : ¬ U b := fun u => (user_off u).2.2 hb
    have nb : ¬ Reduction.Bare G a b := fun t => t.2 tri.mark.2
    simp [U] at off
    simp [keep,U,off,bc,tri.mark,nb]
  by_cases yc : y = c
  · subst y
    have off : ¬ users G x a c := fun u => (user_off u).2.2 hc
    have edge := (marked G).symm tri.marked_tri.2.2
    have nb : ¬ Reduction.Bare G a c := fun t => t.2 edge.2
    simp [keep,U,off,yb,edge,nb]
  by_cases edge : (marked G).adj a y
  · have nb : ¬ Reduction.Bare G a y := fun t => t.2 edge.2
    have := loss_nonneg f p edge
    have := pair_cost f p edge
    by_cases hit : users G x a y <;> simp [U,keep,edge,nb,hit,yb,yc] <;> omega
  by_cases hit : users G x a y
  · have bare : Reduction.Bare G a y := ⟨hit.1.1,fun z => edge ⟨hit.1.1,z⟩⟩
    have low := (user_off hit).1
    change ¬ 6 ≤ Reduction.bareDegree G y at low
    simp [U,keep,hit,edge,bare,low,yb,yc]
  by_cases bare : Reduction.Bare G a y <;>
    simp [U,keep,hit,edge,bare,yb,yc]
  split <;> omega

end Erdos151.Order67.Master.Spend36
