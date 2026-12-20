import order67_lean.master.BusyTriangle35

/-! With three zeros and seven occupied high double groups, a zero
with two bare high neighbours has no room for another group. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.bare_rev Pure.indep_bare Pure.join Pure.anchor Pure.single_bound
  from order67_lean.lowerprices.Pure
open private zero_adj from order67_lean.master.PureTwelve
open private Busy35.reached Busy35.groups Busy35.marks from order67_lean.master.BusyPoint35

namespace Busy35
variable {G : Host} {x v y : V}

private theorem extra_hit (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (hv : zeros G x v) (dy : Reduction.Bare G x y)
    (ct : 2 ≤ count (Pure.single G x y)) :
    ∃ u, Pure.single G x y u ∧ G.adj v u := by
  apply Classical.byContradiction
  intro no
  let A := fun i => Reduction.Bare G x i ∧ i ≠ y
  let S := fun j => Pure.single G x y j ∨ j = v
  have size : Reduction.bareDegree G x ≤ count A + count (fun t => t = y) := by
    apply count_cover_le
    intro i h
    by_cases eq : i = y
    · exact .inr eq
    exact .inl ⟨h,eq⟩
  rw [count_singleton] at size
  have sv : count (Pure.single G x y) < count S :=
    count_lt (fun _ h => .inl h) (.inr rfl : S v) (fun h =>
      hv.2.2 ⟨y,dy,Pure.bare_rev h.2.2.2⟩)
  have a : Independent G A := fun _ _ s t => Pure.indep_bare G x _ _ s.1 t.1
  have s : Independent G S := by
    rintro i j (si|rfl) (sj|rfl) ij
    · exact Pure.indep_bare G y i j (Pure.bare_rev si.2.2.2) (Pure.bare_rev sj.2.2.2) ij
    · exact no ⟨_,si,G.symm ij⟩
    · exact no ⟨_,sj,ij⟩
    exact G.loopless _ ij
  have dis : ∀ i, A i → ¬ S i := by
    rintro i ai (si|rfl)
    · exact si.1.1.2 ai.1.1
    exact hv.2.1 ai.1.1
  have h := Pure.join cap a s dis (by
    rintro i u ai (su|rfl) b
    · have lt : count (fun w => w = y) < Pay.B G x u := by
        refine count_lt (fun w h => ?_) (v := i) ⟨ai.1.1,Pure.bare_rev b⟩ ai.2
        subst w
        exact ⟨dy.1,su.2.2.2⟩
      rw [count_singleton,su.2.1] at lt
      omega
    exact hv.2.2 ⟨i,ai.1,b⟩)
  omega

end Busy35

open Busy35
theorem no_more_double35 {G : Host} (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    (h7 : count (double35 G x) = 7) (v : V) (hv : zeros G x v) (vt : highBare G v = 2)
    (y : V) (hy : Reduction.Bare G x y) (lo : ¬ high G y) : count (Pure.single G x y) ≤ 1 := by
  by_contra many
  obtain ⟨u,su,vu⟩ := extra_hit f.cap hx hv hy (by omega)
  have pure (y) (hy : high G y) := p.pure y
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hy)
  have xp := pure x (by unfold high; omega)
  have low (u : V) (z : zeros G x u) : ¬ high G u := by
    intro hu
    obtain ⟨y,a,b⟩ := done x u z.1.symm z.2.1
    exact z.2.2 ⟨y,Pure.anchor xp (G.symm a),Pure.bare_rev (Pure.anchor (pure u hu) (G.symm b))⟩
  let A := fun y => Reduction.Bare G v y ∧ high G y
  let R := Busy35.reached G x v
  let Z := fun y => zeros G x y ∧ y ≠ v
  let T := fun y => Reduction.Bare G x y ∧ G.adj v y
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ : count (double35 G x) ≤ count R := Busy35.groups f.cap hx hv
  have back : 1 + (if noContact G x = 3 then 1 else 0) ≤ count T := Busy35.marks f done xp hx hv
  have ar : highBare G v + count R ≤ count (fun y => A y ∨ R y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) (by
      rintro y h ⟨_,_,_,s⟩
      exact s.1.2 h.2)
  have zt : count Z + count T ≤ count (fun y => Z y ∨ T y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => h.1.2.1 t.1.1)
  let seen := fun z => (A z ∨ R z) ∨ Z z ∨ T z
  have spare : ¬ seen u := by
    rintro ((a|⟨_,j,hj,s⟩)|q|t)
    · exact su.1.2 a.2
    · have ne : j ≠ y := fun h => lo (h ▸ hj.2.1)
      have lt : count (fun w => w = y) < Pay.B G x u := by
        refine count_lt (fun w h => ?_) (v := j) s.2.2 ne
        subst w
        exact su.2.2
      rw [count_singleton,su.2.1] at lt
      omega
    · exact q.1.2.2 ⟨y,hy,Pure.bare_rev su.2.2.2⟩
    exact su.1.1.2 t.1.1
  have room : count seen < degree G v := by
    refine count_lt ?_ vu spare
    rintro z ((a|r)|q|t)
    · exact a.1.1
    · exact r.1
    · exact zero_adj f.cap hx hv q.1 q.2.symm
    exact t.2
  have lim : count (fun y => A y ∨ R y) + count (fun y => Z y ∨ T y) ≤ count seen := by
    refine count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) ?_
    rintro y (a|⟨_,j,hj,s⟩) (q|t)
    · exact low y q.1 a.2
    · exact hv.2.2 ⟨y,t.1,Pure.bare_rev a.1⟩
    · exact q.1.2.2 ⟨j,hj.1,Pure.bare_rev s.2.2.2⟩
    exact s.1.1.2 t.1.1
  have top := degree_le f.free f.cap v
  rw [if_pos h3] at back
  omega

#print axioms no_more_double35

theorem all_users35 {G : Host} (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    (h7 : count (double35 G x) = 7) (sparse : count (sparse35 G 1) ≤ 1)
    (empty : 3 ≤ count (fun y => Reduction.Bare G x y ∧ count (Pure.single G x y) = 0)) :
    Exterior41.total (fun y => (count (Pure.single G x y) : Int)) ≤ 16 := by
  have hi : high G x := by unfold high; omega
  have xp := p.pure x (fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hi)
  have someZero : ∃ v, zeros G x v ∧ highBare G v = 2 := by
    by_contra no
    have le : noContact G x ≤ count (sparse35 G 1) := by
      apply count_mono
      intro v hv
      have bill := busy_point35 f done p hx v hv
      rw [h3,if_pos rfl] at bill
      have ne : highBare G v ≠ 2 := fun e => no ⟨v,hv,e⟩
      refine ⟨?_,by omega⟩
      by_contra off
      obtain ⟨y,xy,vy⟩ := done x v hv.1.symm hv.2.1
      exact hv.2.2 ⟨y,Pure.anchor xp (G.symm xy),
        Pure.bare_rev (Pure.anchor (p.pure v off) (G.symm vy))⟩
    omega
  obtain ⟨v,hv,vt⟩ := someZero
  let E := fun y => Reduction.Bare G x y ∧ count (Pure.single G x y) = 0
  have bill : Exterior41.total (fun y => (count (Pure.single G x y) : Int)) + (count E : Int) ≤
      (count (Reduction.Bare G x) : Int) + count (double35 G x) := by
    rw [← indicator,← indicator,← indicator,← total_add,← total_add]
    apply Exterior41.total_le
    intro y
    by_cases hy : Reduction.Bare G x y
    · have a := (Pure.single_bound f.cap hy).1
      by_cases h : high G y
      · simp only [keep,E,double35,hy,h,true_and,if_true]
        split <;> split <;> omega
      have := no_more_double35 f done p hx h3 h7 v hv vt y hy h
      simp only [keep,E,double35,hy,h,true_and,false_and,if_true,if_false]
      split <;> omega
    have zero : count (Pure.single G x y) = 0 := count_empty fun _ h => hy (Pure.anchor xp h.2.2.1)
    simp [keep,E,hy,zero,double35]
  change count (Reduction.Bare G x) = 12 at hx
  change 3 ≤ count E at empty
  omega

#print axioms all_users35
end Erdos151.Order67.Master
