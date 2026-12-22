import order67_lean.master.BusyPoint36
import order67_lean.master.BusyConflict35
import order67_lean.master.Signing

/-! Equality at a single anchor would force a star in the marked link.
The centre is adjacent to every other marked neighbour, so the spokes
have a signing. This saves one place even for one or two zeros. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
open private zero_adj zero_pair from order67_lean.master.PureTwelve
variable {G : Host} {x v : V}

theorem busy_point_signed36 (f : Facts G) (done : Complete G) (stop : NoSigning G)
    (p : Spend36.Exterior G) (hx : Reduction.bareDegree G x = 12) (hv : zeros G x v) :
    highBare G v + count (double35 G x) + noContact G x ≤ 12 := by
  have pure (y) (hy : high G y) := p.pure y
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hy)
  have xp := pure x (by unfold high; omega)
  have low (u : V) (z : zeros G x u) : ¬ high G u := by
    intro hu
    obtain ⟨y,a,b⟩ := done x u z.1.symm z.2.1
    exact z.2.2 ⟨y,Pure.anchor xp (G.symm a),Pure.bare_rev (Pure.anchor (pure u hu) (G.symm b))⟩
  let A := fun y => Reduction.Bare G v y ∧ high G y
  let U := users G x v
  let Z := fun y => zeros G x y ∧ y ≠ v
  let T := anchors G x v
  let S := fun y => (A y ∨ U y) ∨ (Z y ∨ T y)
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ : count (double35 G x) ≤ count U := many_users f.cap hx hv
  have au : highBare G v + count U ≤ count (fun y => A y ∨ U y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => (user_off t).1 h.2)
  have zt : count Z + count T ≤ count (fun y => Z y ∨ T y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => h.1.2.1 t.1.1)
  have all : count (fun y => A y ∨ U y) + count (fun y => Z y ∨ T y) ≤ count S := by
    refine count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) ?_
    rintro y (a|u) (q|t)
    · exact low y q.1 a.2
    · exact hv.2.2 ⟨y,t.1,Pure.bare_rev a.1⟩
    · exact (user_off u).2.2 q.1
    exact (user_off u).2.1 t.1.1
  have inc (i : V) (h : S i) : G.adj v i :=
    h.elim (fun q => q.elim (fun a => a.1.1) (fun u => u.1.1))
      (fun q => q.elim (fun y => zero_adj f.cap hx hv y.1 y.2.symm) (fun t => t.2))
  have le : count S ≤ degree G v := count_mono inc
  have top := degree_le f.free f.cap v
  obtain ⟨w,xw,vw⟩ := done x v hv.1.symm hv.2.1
  have tw : T w := ⟨Pure.anchor xp (G.symm xw),G.symm vw⟩
  have one : count (fun y => y = w) ≤ count T := count_mono fun _ h => h.symm ▸ tw
  rw [count_singleton] at one
  by_contra bad
  have unique (i : V) (ti : T i) : i = w := Exterior41.one (by omega : count T ≤ 1) ti tw
  have mw : (marked G).adj v w := ⟨tw.2,by
    by_contra miss
    exact hv.2.2 ⟨w,tw.1,Pure.bare_rev ⟨tw.2,miss⟩⟩⟩
  have star (i : V) (mi : (marked G).adj v i) (ne : i ≠ w) : G.adj i w := by
    have cover : S i := by
      by_contra outside
      have lt : count S < degree G v := count_lt inc mi.1 outside
      omega
    rcases cover with (a|u)|(q|t)
    · exact (a.1.2 mi.2).elim
    · rcases u.1.2 with b|⟨j,tj,e⟩
      · exact (b.2 mi.2).elim
      exact unique _ tj ▸ e
    · obtain ⟨_,j,xj,jv,ji⟩ := zero_pair f.cap hx hv q.1 q.2.symm (fun b => b.2 mi.2)
      exact unique _ ⟨xj,G.symm jv⟩ ▸ G.symm ji
    exact (ne (unique i t)).elim
  apply sign_link stop ⟨w,mw⟩ (fun i => decide (i = w))
  intro i j hi hj ij
  by_cases a : i = w <;> by_cases b : j = w <;> simp [a,b]
  · subst i; subst j; exact G.loopless _ ij
  exact f.free v i j w hi.1 hj.1 tw.2 ⟨ij,star _ hj b,G.symm (star _ hi a)⟩

end Erdos151.Order67.Master
