import order67_lean.master.H37Double

/-! If the one inactive low has at least eight marked contacts, an incident
marked edge need not occur in a minimal witness. It costs at most one
additional incidence, which the twin count absorbs. -/
namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open Spend36 (internal loss room)
open private Spend36.charged_link from order67_lean.master.DoubleCount36
open private zero_adj triple from order67_lean.master.PureTwelve
variable {G : Host} {x a b c i : V}

private theorem low_pair (f : Facts G) (e : (marked G).adj a i) (act : active G i) :
    2 ≤ (into G (G.adj a) i : Int) + loss G i := by
  have lo := WitnessCore.active_low f.free f.cap act
  have top := degree_le f.free f.cap i
  have nn : 0 ≤ loss G i := by unfold loss; omega
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp act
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

private theorem users_low (f : Facts G)
    (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (d : Reduction.bareDegree G x = 12)
    (ha : Pure.zeros G x a) (hb : Pure.zeros G x b) (hc : Pure.zeros G x c)
    (tri : Reduction.Tri G a b c) :
    2*(count (double35 G x) : Int) + loss G b + loss G c ≤
      mass G (users G x a) (G.adj a) + 2*internal G a + neighbours (marked G) (loss G) a + (count (Selection.inactive G):Int) := by
  let S := Selection.inactive G
  change _ ≤ _ + (count S:Int)
  let U := users G x a
  have h := many_users f.cap d ha
  have l : 2*(count (double35 G x) : Int) ≤ (count U : Int)*2 := by unfold U; omega
  apply Int.le_trans (Int.add_le_add_right (Int.add_le_add_right l _) _)
  have pt (v : V) : Exterior41.total (fun y => keep (y = v) (loss G v)) = loss G v := by
    rw [total_keep,count_singleton]; simp
  rw [← pt b,← pt c,← total_keep,← total_add,← total_add]
  rw [← indicator]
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
    have low : ¬ high G y := by
      intro hi
      have := degree_split G y
      have := pure y hi
      have := WitnessCore.support_iff_degree_pos.mp (show support (marked G) y from ⟨a,(marked G).symm edge⟩)
      omega
    have n : 0 ≤ loss G y := by
      have := degree_le f.free f.cap y
      unfold high at low
      unfold loss
      omega
    by_cases yi : active G y
    · have := low_pair f edge yi
      have sy : ¬ S y := fun t => t.1 yi
      by_cases hit : users G x a y <;> simp [U,keep,edge,nb,hit,yb,yc,sy] <;> omega
    have sy : S y := ⟨yi,low⟩
    obtain ⟨z,za,zi⟩ := edge.2
    have := first_hit (S := G.adj a) (G.symm za) (G.symm zi)
    by_cases hit : users G x a y <;> simp [U,keep,edge,nb,hit,yb,yc,sy] <;> omega
  by_cases hit : users G x a y
  · have bare : Reduction.Bare G a y := ⟨hit.1.1,fun z => edge ⟨hit.1.1,z⟩⟩
    have low := (user_off hit).1
    change ¬ 6 ≤ Reduction.bareDegree G y at low
    by_cases sy : S y <;> simp [U,keep,hit,edge,bare,low,yb,yc,sy]
    omega
  by_cases bare : Reduction.Bare G a y <;> by_cases sy : S y <;>
    simp [U,keep,hit,edge,bare,yb,yc,sy]
  all_goals split <;> omega

private def low_allowance (d b t : Nat) : Int :=
  17 * ((d:Int)-b) + 11*((b:Int)-t) + 24*t - LowerPrices.contacts d b -
    2*(18-(d:Int)-b)

private theorem low_room (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (s : zeros G x a) (u : zeros G x b) (v : zeros G x c) (tri : Reduction.Tri G a b c)
    (d : Reduction.bareDegree G x = 12) (many : 8 ≤ count (double35 G x)) :
    room G a ≤ 36 ∧ (degree (marked G) a < 11 → room G a ≤ 31) ∧
      (highBare G a + 12 < degree G a → room G a ≤ 25) := by
  have lim := degree_le f.free f.cap a
  have bot := degree_lb f d s u v tri
  have pos := WitnessCore.support_iff_degree_pos.mp (show support (marked G) a from ⟨b,tri.mark⟩)
  have five : 5 ≤ degree (marked G) a := by
    have := degree_split G a
    by_cases hi : high G a
    · have := pure a hi
      omega
    unfold high at hi
    omega
  have sp := degree_split G a
  have eq : room G a = low_allowance (degree G a) (Reduction.bareDegree G a) (highBare G a) := by
    unfold room low_allowance internal loss
    omega
  have table : ∀ i : Fin 9, ∀ j : Fin 2, ∀ k : Fin 2,
      k.val ≤ i.val → k.val ≤ j.val →
      low_allowance (12+j.val) i.val k.val ≤ 36 ∧
      (12+j.val < i.val+11 → low_allowance (12+j.val) i.val k.val ≤ 31) ∧
      (k.val < j.val → low_allowance (12+j.val) i.val k.val ≤ 25) := by decide +kernel
  have z := table ⟨Reduction.bareDegree G a,by omega⟩ ⟨degree G a-12,by omega⟩ ⟨highBare G a,by omega⟩
    (highBare_le G a) (by simp; omega)
  simp only [show 12+(degree G a-12) = degree G a by omega] at z
  rw [eq]
  omega

private theorem low_row (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (act : ∀ v, 11 ≤ degree (marked G) v → active G v)
    (few : count (Selection.inactive G) ≤ 1)
    (d : Reduction.bareDegree G x = 12) (many : 8 ≤ count (double35 G x))
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    6 + 3*(count (double35 G x) : Int) + mass G (users G x a) (others b c) +
      loss G b + loss G c ≤ 35 + 2 * loss G a := by
  have bound := low_room f pure ha hb hc tri d many
  have := Spend36.charged_link f.cap d ha hb hc tri
  have top := triangle_supply_total35 f a
  have charge := users_low f pure d ha hb hc tri
  by_cases sat : 11 ≤ degree (marked G) a ∧ degree G a ≤ highBare G a + count (double35 G x) + 4
  · obtain ⟨l,q,r,h⟩ := frame_of f d many ha hb hc tri (act a sat.1) sat.2
    have hit := h.pay
    unfold room internal loss at *
    omega
  have hit := anchor_pay f.cap d ha
  have bot := degree_lb f d ha hb hc tri
  have := degree_le f.free f.cap a
  have pay : room G a + (count (Selection.inactive G) : Int) ≤ 35 := by omega
  unfold room internal loss at *
  omega

private theorem low_impossible (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (act : ∀ v, 11 ≤ degree (marked G) v → active G v)
    (few : count (Selection.inactive G) ≤ 1)
    (d : Reduction.bareDegree G x = 12) (z : noContact G x = 3)
    (many : 8 ≤ count (double35 G x)) : False := by
  obtain ⟨i,j,k,si,sj,sk,ij,ik,jk⟩ := triple (S := Pure.zeros G x) (Nat.le_of_eq z.symm)
  have tri : Reduction.Tri G i j k :=
    ⟨zero_adj f.cap d si sj ij,zero_adj f.cap d sj sk jk,zero_adj f.cap d sk si ik.symm⟩
  have := low_row f pure act few d many si sj sk tri
  have := low_row f pure act few d many sj sk si tri.rotate
  have := low_row f pure act few d many sk si sj tri.rotate.rotate
  have := shared_pay f.cap d si sj sk
  omega

theorem capSevenLow (f : Facts G) (act : ∀ v, 11 ≤ degree (marked G) v → active G v)
    (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (few : count (Selection.inactive G) ≤ 1)
    (x : V) (hx : Reduction.bareDegree G x = 12) (hz : noContact G x = 3) :
    count (double35 G x) ≤ 7 := by
  exact Nat.le_of_not_gt fun h => low_impossible f pure act few hx hz h

end Erdos151.Order67.Master.H37
