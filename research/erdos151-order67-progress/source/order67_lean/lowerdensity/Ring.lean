import order67_lean.lowerdensity.Arrows

/-! Each nonempty star has a minimal closed set of positions. The
successor covers this set, and five consecutive positions are distinct. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41
open scoped Classical

variable {Q : Host}

theorem Arrows.turn (a : Arrows Q) {x y : V} (e : Q.adj x y) : Q.adj y (a.f x y) := by
  rw [a.symm x y]
  exact a.step y x (Q.symm e)

private theorem ne_adj {x y : V} (e : Q.adj x y) : x ≠ y :=
  fun h => Q.loopless y (h ▸ e)

/-- A return in four steps would allow alternating signs on the spokes.
Only positions of opposite parities need be distinct here. -/
theorem Arrows.four_ne (a : Arrows Q) {x y : V} (e : Q.adj x y) :
    a.f x (a.f x (a.f x (a.f x y))) ≠ y := by
  let v := a.f x y
  let w := a.f x v
  let z := a.f x w
  intro cycle
  change a.f x z = y at cycle
  have ev : Q.adj x v := a.step x y e
  have ew : Q.adj x w := a.step x v ev
  have ez : Q.adj x z := a.step x w ew
  have vy : v ≠ y := Ne.symm (ne_adj (a.turn e))
  have vw : v ≠ w := ne_adj (a.turn ev)
  have zy : z ≠ y := cycle ▸ ne_adj (a.turn ez)
  have zw : z ≠ w := Ne.symm (ne_adj (a.turn ew))
  let c (u : V) : Option Bool := if u = y ∨ u = w then some true else
    if u = v ∨ u = z then some false else none
  have cy : c y = some true := by simp [c]
  have cw : c w = some true := by simp [c]
  have cv : c v = some false := by simp [c,vy,vw]
  have cz : c z = some false := by simp [c,zy,zw]
  have cases' (u b) (h : c u = some b) : u = y ∨ u = v ∨ u = w ∨ u = z := by
    unfold c at h
    split at h
    · rename_i t
      exact t.elim .inl (fun s => .inr (.inr (.inl s)))
    · split at h
      · rename_i t
        exact t.elim (fun s => .inr (.inl s)) (fun s => .inr (.inr (.inr s)))
      · contradiction
  apply a.banStar x c _ ⟨y,true,cy⟩
  · intro u b h
    rcases cases' u b h with rfl|rfl|rfl|rfl
    · rw [cy] at h
      cases h
      exact cv
    · rw [cv] at h
      cases h
      exact cw
    · rw [cw] at h
      cases h
      exact cz
    · rw [cz] at h
      cases h
      exact cycle.symm ▸ cy
  · intro u b h
    rcases cases' u b h with rfl|rfl|rfl|rfl <;> assumption

theorem Arrows.next_ne (a : Arrows Q) {x y : V} (e : Q.adj x y) :
    a.f x (a.f x y) ≠ y := by
  intro eq
  exact a.four_ne e ((congrArg (fun u => a.f x (a.f x u)) eq).trans eq)

theorem Arrows.three_ne (a : Arrows Q) (k : K4Free Q) {x y : V} (e : Q.adj x y) :
    a.f x (a.f x (a.f x y)) ≠ y := by
  intro eq
  have p := a.step x y e
  have q := a.step _ _ p
  exact k _ _ _ _ e p q ⟨a.turn e,a.turn p,by have h := a.turn q; rw [eq] at h; exact h⟩

structure Ring (a : Arrows Q) (x : V) (S : Set67) : Prop where
  sub : ∀ u, S u → Q.adj x u
  step : ∀ u, S u → S (a.f x u)
  prev : ∀ u, S u → ∃ v, S v ∧ a.f x v = u
  minimal : ∀ T : Set67, (∀ v, T v → S v) → (∃ v, T v) →
    (∀ v, T v → T (a.f x v)) → ∀ v, S v → T v
  size : 5 ≤ count S

theorem Arrows.closed_size (a : Arrows Q) (k : K4Free Q) {x : V} {S : Set67}
    (sub : ∀ u, S u → Q.adj x u) (inh : ∃ v, S v)
    (step : ∀ u, S u → S (a.f x u)) : 5 ≤ count S := by
  obtain ⟨u,hu⟩ := inh
  let v := a.f x u
  let w := a.f x v
  let y := a.f x w
  let z := a.f x y
  have hv : S v := step _ hu
  have hw : S w := step _ hv
  have hy : S y := step _ hw
  have hz : S z := step _ hy
  have uv : u ≠ v := ne_adj (a.turn (sub _ hu))
  have vw : v ≠ w := ne_adj (a.turn (sub _ hv))
  have wy : w ≠ y := ne_adj (a.turn (sub _ hw))
  have yz : y ≠ z := ne_adj (a.turn (sub _ hy))
  have uw : u ≠ w := Ne.symm (a.next_ne (sub _ hu))
  have vy : v ≠ y := Ne.symm (a.next_ne (sub _ hv))
  have wz : w ≠ z := Ne.symm (a.next_ne (sub _ hw))
  have uy : u ≠ y := Ne.symm (a.three_ne k (sub _ hu))
  have vz : v ≠ z := Ne.symm (a.three_ne k (sub _ hv))
  have uz : u ≠ z := Ne.symm (a.four_ne (sub _ hu))
  have nd : [u,v,w,y,z].Nodup := by simp [uv,vw,wy,yz,uw,vy,wz,uy,vz,uz]
  have inside : [u,v,w,y,z] ⊆ (List.finRange 67).filter (fun t => decide (S t)) := by
    intro t h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [hu,hv,hw,hy,hz]
  exact nd.length_le_of_subset inside

theorem ring (a : Arrows Q) (k : K4Free Q) (x : V) (hx : support Q x) : ∃ S, Ring a x S := by
  let P (T : Set67) := (∀ u, T u → Q.adj x u) ∧ (∃ u, T u) ∧ (∀ u, T u → T (a.f x u))
  obtain ⟨S,⟨sub,⟨u,hu⟩,step⟩,least⟩ := minimise count P (Q.adj x)
    ⟨fun _ h => h,hx,a.step x⟩
  have minimal (T : Set67) (inc : ∀ v, T v → S v) (ex : ∃ v, T v)
      (cl : ∀ v, T v → T (a.f x v)) (v) (h : S v) : T v :=
    Classical.byContradiction fun no => least T ⟨fun i hi => sub i (inc i hi),ex,cl⟩
      (count_lt inc h no)
  refine ⟨S,sub,step,?_,minimal,a.closed_size k sub ⟨u,hu⟩ step⟩
  apply minimal (fun t => ∃ v, S v ∧ a.f x v = t)
  · rintro _ ⟨v,hv,rfl⟩
    exact step _ hv
  · exact ⟨_,u,hu,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,step _ hv,rfl⟩

end Erdos151.Order67.LowerDensity
