import order67_lean.master.BusyPoint35
import order67_lean.master.Spend36
import order67_lean.master.PureTwelve

/-! Occupancy at a zero outsider of a pure twelve. A double group
must spend one separate low neighbour of the outsider. The other
occupied positions include the other zeros and the contacts back
into the twelve-set. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.bare_rev Pure.indep_bare Pure.join Pure.anchor
  from order67_lean.lowerprices.Pure
open private zero_adj zero_pair from order67_lean.master.PureTwelve

open private Busy35.reached Busy35.groups Busy35.marks from order67_lean.master.BusyPoint35

theorem busy_degree36 {G : Host} (f : Facts G) (done : Complete G) (p : Spend36.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (v : V) (hv : zeros G x v) :
    highBare G v + count (double35 G x) + noContact G x +
      (if noContact G x = 3 then 1 else 0) ≤ degree G v := by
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
  have lim : count (fun y => A y ∨ R y) + count (fun y => Z y ∨ T y) ≤ degree G v := by
    refine count_disjoint_le (fun _ h => h.elim (fun a => a.1.1) (fun r => r.1))
      (fun _ h => h.elim (fun y => zero_adj f.cap hx hv y.1 y.2.symm) (fun t => t.2)) ?_
    rintro y (a|⟨_,j,hj,s⟩) (q|t)
    · exact low y q.1 a.2
    · exact hv.2.2 ⟨y,t.1,Pure.bare_rev a.1⟩
    · exact q.1.2.2 ⟨j,hj.1,Pure.bare_rev s.2.2.2⟩
    exact s.1.1.2 t.1.1
  omega

theorem busy_point36 {G : Host} (f : Facts G) (done : Complete G) (p : Spend36.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (v : V) (hv : zeros G x v) :
    highBare G v + count (double35 G x) + noContact G x +
      (if noContact G x = 3 then 1 else 0) ≤ 13 :=
  Nat.le_trans (busy_degree36 f done p hx v hv) (degree_le f.free f.cap v)

end Erdos151.Order67.Master
