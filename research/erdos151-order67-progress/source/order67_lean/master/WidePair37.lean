import order67_lean.master.Saturated37
import order67_lean.master.LinkPair37
import order67_lean.master.WideUsers37
import order67_lean.master.PureTwelve

/-! Saturating the signed occupancy bound forces exactly two anchors
and makes them a dominating pair in the marked link. -/
namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
open private zero_adj zero_pair from order67_lean.master.PureTwelve
variable {G : Host} {x v : V}

theorem occupied_pair (f : Facts G) (done : Complete G)
    (p : PureSide.Partition G) (hx : Reduction.bareDegree G x = 12) (hv : zeros G x v)
    (sat : highBare G v + count (Conflict37.doubles G x) + noContact G x + 1 ≥ degree G v) :
    highBare G v + count (Conflict37.doubles G x) + noContact G x + 1 = degree G v ∧ ∃ a b, LinkCover G v a b ∧ G.adj x a ∧ G.adj x b ∧
      ∀ i, G.adj v i → G.adj x i → i = a ∨ i = b := by
  have pure (y) (hy : high G y) := p.pure y
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hy)
  have xp := pure x (by unfold high; omega)
  have low (u : V) (z : zeros G x u) : ¬ high G u := by
    intro hu
    obtain ⟨y,a,b⟩ := done x u z.1.symm z.2.1
    exact z.2.2 ⟨y,Pure.anchor xp (G.symm a),Pure.bare_rev (Pure.anchor (pure u hu) (G.symm b))⟩
  let A := fun y => Reduction.Bare G v y ∧ high G y
  let U := wideUsers G x v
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
  have occ : count (Conflict37.doubles G x) ≤ count U := many_wide f.cap hx hv
  have au : highBare G v + count U ≤ count (fun y => A y ∨ U y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => (wide_off t).1 h.2)
  have zt : count Z + count T ≤ count (fun y => Z y ∨ T y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => h.1.2.1 t.1.1)
  have all : count (fun y => A y ∨ U y) + count (fun y => Z y ∨ T y) ≤ count S := by
    refine count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) ?_
    rintro y (a|u) (q|t)
    · exact low y q.1 a.2
    · exact hv.2.2 ⟨y,t.1,Pure.bare_rev a.1⟩
    · exact (wide_off u).2.2 q.1
    exact (wide_off u).2.1 t.1.1
  have inc (i : V) (h : S i) : G.adj v i :=
    h.elim (fun q => q.elim (fun a => a.1.1) (fun u => u.1.1))
      (fun q => q.elim (fun y => zero_adj f.cap hx hv y.1 y.2.symm) (fun t => t.2))
  have le : count S ≤ degree G v := count_mono inc
  have top := degree_le f.free f.cap v
  obtain ⟨w,xw,vw⟩ := done x v hv.1.symm hv.2.1
  have tw : T w := ⟨Pure.anchor xp (G.symm xw),G.symm vw⟩
  have one : count (fun y => y = w) ≤ count T := count_mono fun _ h => h.symm ▸ tw
  rw [count_singleton] at one
  have mark {i : V} (ti : T i) : (marked G).adj v i := by
    refine ⟨ti.2,?_⟩
    apply Classical.byContradiction
    intro miss
    exact hv.2.2 ⟨i,ti.1,Pure.bare_rev ⟨ti.2,miss⟩⟩
  have contact {i : V} (m : (marked G).adj v i) (si : S i) :
      T i ∨ ∃ j, T j ∧ G.adj i j := by
    rcases si with (a|u)|(q|t)
    · exact False.elim (a.1.2 m.2)
    · rcases u.1.2 with b|⟨j,tj,e⟩
      · exact False.elim (b.2 m.2)
      exact .inr ⟨j,tj,e⟩
    · obtain ⟨_,j,xj,jv,ji⟩ := zero_pair f.cap hx hv q.1 q.2.symm (fun b => b.2 m.2)
      exact .inr ⟨j,⟨xj,G.symm jv⟩,G.symm ji⟩
    exact .inl t
  have other : ∃ a, T a ∧ a ≠ w := by
    apply Classical.byContradiction
    intro no
    have un {i : V} (t : T i) : i = w := Classical.byContradiction fun n => no ⟨i,t,n⟩
    have away {i : V} (m : (marked G).adj v i) (n : i ≠ w) (e : ¬ G.adj i w) : ¬ S i := by
      intro si
      rcases contact m si with t|⟨j,t,b⟩
      · exact n (un t)
      exact e (un t ▸ b)
    apply LinkCover.noOneEdge (q := w) (r := w) f p (mark tw)
    intro i j mi mj ij iw jw
    have ni := away mi (fun e => jw (e ▸ G.symm ij)) iw
    have nj := away mj (fun e => iw (e ▸ ij)) jw
    let L := fun k => S k ∨ k = i
    have s : count S < count L := count_lt (fun _ e => .inl e) (.inr rfl : L i) ni
    have lt : count L < degree G v := by
      apply count_lt (fun _ u => u.elim (inc _) (fun e => e.symm ▸ mi.1)) mj.1
      exact fun u => u.elim nj (fun e => G.loopless i (e ▸ ij))
    omega
  obtain ⟨a,ta,ne⟩ := other
  let B := fun i => i = a ∨ i = w
  have both : ∀ i, B i → T i := fun _ h => h.elim (fun e => e.symm ▸ ta) (fun e => e.symm ▸ tw)
  have two : 2 ≤ count B := by
    have u : count (fun i => i = a) + count (fun i => i = w) ≤ count B :=
      count_disjoint_le (fun _ e => .inl e) (fun _ e => .inr e) (fun _ e t => ne (e.symm.trans t))
    rwa [count_singleton,count_singleton] at u
  have := count_mono both
  have pair {i : V} (h : T i) : i = a ∨ i = w := by
    apply Classical.byContradiction
    intro no
    have := count_lt both h no
    omega
  refine ⟨by omega,a,w,?_,ta.1.1,tw.1.1,fun _ vi xi => pair ⟨Pure.anchor xp xi,vi⟩⟩
  refine ⟨mark ta,mark tw,ne,fun e => ta.1.2 ⟨w,G.symm tw.1.1,G.symm e⟩,?_⟩
  intro i mi ia iw
  have si : S i := by
    apply Classical.byContradiction
    intro no
    have lt : count S < degree G v := count_lt inc mi.1 no
    omega
  rcases contact mi si with t|⟨j,t,e⟩
  · exact False.elim ((pair t).elim ia iw)
  rcases pair t with rfl|rfl
  · exact .inl e
  exact .inr e

end Erdos151.Order67.Master.PureSide.Wide

namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices

theorem signed {G : Host} {x v : V} (f : Facts G) (done : Complete G)
    (p : Partition G) (hx : Reduction.bareDegree G x = 12) (hv : Pure.zeros G x v) :
    highBare G v + count (Conflict37.doubles G x) + noContact G x + 1 ≤ degree G v := by
  by_contra bad
  exact bad (Nat.le_of_eq (occupied_pair f done p hx hv (by omega)).1)

end Erdos151.Order67.Master.PureSide.Wide

namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

theorem sat (f : Facts G) (done : Complete G) (stop : NoSigning G)
    (part : Partition G) (v : V) :
    count (fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
      highBare G v + count (Conflict37.doubles G x) + noContact G x + 1 = degree G v) + degree G v ≤ 15 := by
  let S := fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
    highBare G v + count (Conflict37.doubles G x) + noContact G x + 1 = degree G v
  change count S + degree G v ≤ 15
  by_cases nonempty : ∃ x, S x
  · obtain ⟨x,hx,hv,sat⟩ := nonempty
    obtain ⟨d,a,b,u,_⟩ := occupied_pair f done part hx hv (Nat.le_of_eq sat.symm)
    apply Nat.le_trans _ (HighContacts.capPairs (v := v) f part u.diff)
    apply Nat.add_le_add_right
    apply count_mono
    rintro y ⟨hy,vy,ey⟩
    obtain ⟨_,c,e,w,yc,ye,cap⟩ := occupied_pair f done part hy vy (Nat.le_of_eq ey.symm)
    have hp : HighContacts.pair G v y c e :=
      ⟨by unfold high; omega,fun t => vy.2.1 (G.symm t),w.left.1,w.right.1,yc,ye,cap⟩
    rcases u.unique w f stop part with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp
    exact HighContacts.swap hp
  rw [count_empty (fun i hi => nonempty ⟨i,hi⟩)]
  have := degree_le f.free f.cap v
  omega

end Erdos151.Order67.Master.PureSide.Wide
