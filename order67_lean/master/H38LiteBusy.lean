import order67_lean.master.H38LowBusy

/-! When there is a single inactive low, it is either an anchor itself
or an extra user, never both. This also works for a large cut. -/
namespace Erdos151.Order67.Master.H38Lite
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open Spend36 (internal loss room)
open Spend36.Sloped.Busy (supply)
open H37
open private Spend36.charged_link from order67_lean.master.DoubleCount36
open private zero_adj triple from order67_lean.master.PureTwelve
open private H37.low_room H37.low_pair from order67_lean.master.H37DoubleLow
variable {G : Host} {x a b c : V}

private def other (G : Host) (a b c : V) : Set67 :=
  fun y => Selection.inactive G y ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c

private theorem users_low (f : Facts G)
    (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (d : Reduction.bareDegree G x = 12)
    (ha : Pure.zeros G x a) (hb : Pure.zeros G x b) (hc : Pure.zeros G x c)
    (tri : Reduction.Tri G a b c) :
    2*(count (double35 G x) : Int) + loss G b + loss G c ≤
      mass G (users G x a) (G.adj a) + 2*internal G a + neighbours (marked G) (loss G) a + (count (other G a b c):Int) := by
  let S := other G a b c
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
    · have := H37.low_pair f edge yi
      have sy : ¬ S y := fun t => t.1.1 yi
      by_cases hit : users G x a y <;> simp [U,keep,edge,nb,hit,yb,yc,sy] <;> omega
    have sy : S y := ⟨⟨yi,low⟩,fun h => (marked G).loopless _ (h ▸ edge),yb,yc⟩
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

private theorem low_row (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (d : Reduction.bareDegree G x = 12) (many : 8 ≤ count (double35 G x))
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    6 + 3*(count (double35 G x) : Int) + mass G (users G x a) (others b c) +
      loss G b + loss G c ≤ 34 + 2 * loss G a +
      (count (other G a b c) : Int) + (if active G a then 0 else 2) := by
  have bound := H37.low_room f pure ha hb hc tri d many
  have := Spend36.charged_link f.cap d ha hb hc tri
  have top := triangle_supply_total35 f a
  have charge := users_low f pure d ha hb hc tri
  by_cases sat : active G a ∧ 11 ≤ degree (marked G) a ∧ degree G a ≤ highBare G a + count (double35 G x) + 4
  · obtain ⟨l,q,r,h⟩ := frame_of f d many ha hb hc tri sat.1 sat.2.2
    have hit := h.pay
    unfold room internal loss at *
    omega
  have hit := anchor_pay f.cap d ha
  have bot := degree_lb f d ha hb hc tri
  have := degree_le f.free f.cap a
  have pay : room G a ≤ 34 + (if active G a then 0 else 2) := by
    by_cases ai : active G a
    · simp only [ai,true_and,if_true] at sat ⊢
      omega
    rw [if_neg ai]
    omega
  unfold room internal loss at *
  omega

private theorem low_impossible (f : Facts G) (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (few : count (Selection.inactive G) ≤ 1)
    (d : Reduction.bareDegree G x = 12) (z : noContact G x = 3)
    (many : 8 ≤ count (double35 G x)) : False := by
  obtain ⟨i,j,k,si,sj,sk,ij,ik,jk⟩ := triple (S := Pure.zeros G x) (Nat.le_of_eq z.symm)
  have tri : Reduction.Tri G i j k :=
    ⟨zero_adj f.cap d si sj ij,zero_adj f.cap d sj sk jk,zero_adj f.cap d sk si ik.symm⟩
  have bound (i j k : V) (e : Reduction.Tri G i j k) :
      (count (other G i j k):Int) + (if active G i then (0:Int) else 2) ≤
        if active G i ∧ active G j ∧ active G k then 1 else if active G i then 0 else 2 := by
    have small : count (other G i j k) ≤ 1 :=
      Nat.le_trans (count_mono fun _ h => h.1) few
    have missed (u : V) (s : support (marked G) u) (no : ¬ active G u)
        (inside : u=i ∨ u=j ∨ u=k) : count (other G i j k) = 0 := by
      have low : ¬ high G u := by
        intro high
        have := pure u high
        have := degree_split G u
        have := WitnessCore.support_iff_degree_pos.mp s
        omega
      have lt : count (other G i j k) < count (Selection.inactive G) := by
        refine count_lt (fun _ h => h.1) (v := u) ⟨no,low⟩ ?_
        intro h
        exact inside.elim h.2.1 (fun q => q.elim h.2.2.1 h.2.2.2)
      omega
    by_cases ai : active G i
    · by_cases aj : active G j
      · by_cases ak : active G k
        · simp only [ai,aj,ak,and_self,if_true];omega
        have := missed k ⟨i,e.rotate.rotate.mark⟩ ak (.inr (.inr rfl))
        simp [ai,aj,ak,this]
      have := missed j ⟨k,e.rotate.mark⟩ aj (.inr (.inl rfl))
      simp [ai,aj,this]
    have := missed i ⟨j,e.mark⟩ ai (.inl rfl)
    simp [ai,this]
  have pair {i j k : V} (e : Reduction.Tri G i j k) : active G i ∨ active G j := by
    by_cases hi : active G i
    · exact .inl hi
    by_cases hj : active G j
    · exact .inr hj
    have low (u) (s : support (marked G) u) : ¬ high G u := by
      intro high
      have := pure u high
      have := degree_split G u
      have := WitnessCore.support_iff_degree_pos.mp s
      omega
    have si : Selection.inactive G i := ⟨hi,low i ⟨j,e.mark⟩⟩
    have sj : Selection.inactive G j := ⟨hj,low j ⟨k,e.rotate.mark⟩⟩
    have le : count (fun a => a = i) + count (fun a => a = j) ≤ count (Selection.inactive G) :=
      count_disjoint_le (fun _ h => h.symm ▸ si) (fun _ h => h.symm ▸ sj)
        (fun _ u v => G.loopless _ ((u.symm.trans v) ▸ e.1))
    rw [count_singleton,count_singleton] at le
    omega
  have := low_row f pure d many si sj sk tri
  have := low_row f pure d many sj sk si tri.rotate
  have := low_row f pure d many sk si sj tri.rotate.rotate
  have := shared_pay f.cap d si sj sk
  have := bound _ _ _ tri
  have := bound _ _ _ tri.rotate
  have := bound _ _ _ tri.rotate.rotate
  have := pair tri
  have := pair tri.rotate
  have := pair tri.rotate.rotate
  by_cases ai : active G i <;> by_cases aj : active G j <;> by_cases ak : active G k <;>
    simp only [ai,aj,ak,if_true,if_false,and_true,and_false,false_or,or_false] at * <;> omega

theorem capSeven (f : Facts G)
    (pure : ∀ v, high G v → degree G v = Reduction.bareDegree G v)
    (few : count (Selection.inactive G) ≤ 1)
    (x : V) (hx : Reduction.bareDegree G x = 12) (hz : noContact G x = 3) :
    count (double35 G x) ≤ 7 := by
  exact Nat.le_of_not_gt fun h => low_impossible f pure few hx hz h

theorem estimate (f : Facts G) (pure : Small35.Pure G)
    (few : count (Selection.inactive G) ≤ 1) (h : Reduction.highCount G = 38) (hx : Reduction.bareDegree G x = 12) :
    H38.debit (highBare G x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (H38.credit (Reduction.bareDegree G y) (highBare G y))) := by
  have pay := H38.low_bill f (pure x (by unfold high;omega)) h hx
  have bound := capSeven f pure few x hx
  have hz : noContact G x ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : count (double35 G x) ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  change _ ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y))
  unfold H38.debit
  omega

end Erdos151.Order67.Master.H38Lite
