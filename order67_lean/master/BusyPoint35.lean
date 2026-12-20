import order67_lean.master.Spend35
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

noncomputable def double35 (G : Host) (x : V) : Set67 :=
  fun y => Reduction.Bare G x y ∧ high G y ∧ count (Pure.single G x y) = 2

namespace Busy35
variable {G : Host} {x v y : V}

private theorem hit (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (hv : zeros G x v) (dy : double35 G x y) :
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
      hv.2.2 ⟨y,dy.1,Pure.bare_rev h.2.2.2⟩)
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
        exact ⟨dy.1.1,su.2.2.2⟩
      rw [count_singleton,su.2.1] at lt
      omega
    exact hv.2.2 ⟨i,ai.1,b⟩)
  have := dy.2.2
  omega

private def reached (G : Host) (x v : V) : Set67 :=
  fun z => G.adj v z ∧ ∃ y, double35 G x y ∧ Pure.single G x y z

private theorem groups (cap : Cap G) (d : Reduction.bareDegree G x = 12) (hv : zeros G x v) :
    count (double35 G x) ≤ count (reached G x v) := by
  let C := fun y z => double35 G x y ∧ Pure.single G x y z ∧ G.adj v z
  have left (y : V) : keep (double35 G x y) 1 ≤
      Exterior41.total (fun z => keep (C y z) 1) := by
    rw [indicator]
    by_cases h : double35 G x y
    · obtain ⟨u,s,e⟩ := hit cap d hv h
      have le : count (fun z => z = u) ≤ count (C y) := count_mono fun _ r =>
        r.symm ▸ ⟨h,s,e⟩
      rw [count_singleton] at le
      rw [keep,if_pos h]
      omega
    simp [keep,h]
  have right (z : V) : Exterior41.total (fun y => keep (C y z) 1) ≤ keep (reached G x v z) 1 := by
    rw [indicator]
    by_cases h : reached G x v z
    · obtain ⟨e,y,dy,s⟩ := h
      have hz : reached G x v z := by
        exact ⟨e,y,dy,s⟩
      have le : count (fun y => C y z) ≤ Pay.B G x z :=
        count_mono fun _ t => t.2.1.2.2
      rw [s.2.1] at le
      rw [keep,if_pos hz]
      exact Int.ofNat_le.mpr le
    have nil : count (fun y => C y z) = 0 :=
      count_empty fun y t => h ⟨t.2.2,y,t.1,t.2.1⟩
    rw [nil,keep,if_neg h]
    omega
  have lo := total_le left
  have hi := total_le right
  rw [indicator,transpose] at lo
  rw [indicator] at hi
  exact Int.ofNat_le.mp (Int.le_trans lo hi)

private theorem marks (f : Facts G) (done : Complete G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 12) (hv : zeros G x v) :
    1 + (if noContact G x = 3 then 1 else 0) ≤
      count (fun y => Reduction.Bare G x y ∧ G.adj v y) := by
  let Z := zeros G x
  let S := fun y => Reduction.Bare G x y ∧ G.adj v y
  split
  · next many =>
    have sz : count Z = 3 := many
    have ex : ∃ w, Z w ∧ v ≠ w := by
      by_contra no
      have le : count Z ≤ count (fun y => y = v) := count_mono fun _ h =>
        Eq.symm (Classical.byContradiction fun n => no ⟨_,h,n⟩)
      rw [count_singleton] at le
      omega
    obtain ⟨w,hw,vw⟩ := ex
    have ext : ∃ u, Z u ∧ v ≠ u ∧ w ≠ u := by
      by_contra no
      have le : count Z ≤ count (fun y => y = v) + count (fun y => y = w) := by
        apply count_cover_le
        intro y h
        by_cases e : v = y
        · exact .inl e.symm
        exact .inr (Eq.symm (Classical.byContradiction fun n => no ⟨y,h,e,n⟩))
      rw [count_singleton,count_singleton] at le
      omega
    obtain ⟨u,hu,vu,wu⟩ := ext
    have a := zero_adj f.cap d hv hw vw
    have b := zero_adj f.cap d hv hu vu
    have c := zero_adj f.cap d hw hu wu
    obtain ⟨_,i,ix,iv,iw⟩ := zero_pair f.cap d hv hw vw
      (fun h => h.2 ⟨u,G.symm b,G.symm c⟩)
    obtain ⟨_,j,jx,jv,ju⟩ := zero_pair f.cap d hv hu vu
      (fun h => h.2 ⟨w,G.symm a,c⟩)
    have ne : i ≠ j := fun e => f.free i v w u iv iw (e.symm ▸ ju) ⟨a,c,G.symm b⟩
    have two : count (fun t => t = i) + count (fun t => t = j) ≤ count S :=
      count_disjoint_le (fun _ e => e.symm ▸ ⟨ix,G.symm iv⟩)
        (fun _ e => e.symm ▸ ⟨jx,G.symm jv⟩) (fun _ e h => ne (e.symm.trans h))
    rwa [count_singleton,count_singleton] at two
  obtain ⟨y,a,b⟩ := done x v hv.1.symm hv.2.1
  have le : count (fun z => z = y) ≤ count S := count_mono fun _ e =>
    e.symm ▸ ⟨Pure.anchor pure (G.symm a),G.symm b⟩
  rwa [count_singleton] at le

end Busy35

open Busy35
theorem busy_point35 {G : Host} (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (v : V) (hv : zeros G x v) :
    highBare G v + count (double35 G x) + noContact G x +
      (if noContact G x = 3 then 1 else 0) ≤ 13 := by
  have pure (y) (hy : high G y) := p.pure y
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hy)
  have xp := pure x (by unfold high; omega)
  have low (u : V) (z : zeros G x u) : ¬ high G u := by
    intro hu
    obtain ⟨y,a,b⟩ := done x u z.1.symm z.2.1
    exact z.2.2 ⟨y,Pure.anchor xp (G.symm a),Pure.bare_rev (Pure.anchor (pure u hu) (G.symm b))⟩
  let A := fun y => Reduction.Bare G v y ∧ high G y
  let R := reached G x v
  let Z := fun y => zeros G x y ∧ y ≠ v
  let T := fun y => Reduction.Bare G x y ∧ G.adj v y
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ : count (double35 G x) ≤ count R := groups f.cap hx hv
  have back : 1 + (if noContact G x = 3 then 1 else 0) ≤ count T := marks f done xp hx hv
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
  have top := degree_le f.free f.cap v
  omega

end Erdos151.Order67.Master
