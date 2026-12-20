import order67_lean.lowerdensity.Feed
import order67_lean.lowerdensity.TwoStars

/-! Cut the cycle at y. Sign spokes backwards, either from just the
cycle predecessor j or from all predecessors of y. Stopping before y
lets the two ends of a double choose signs independently. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41
open scoped Classical
variable {Q : Host} {a : Arrows Q} {x y j z : V} {S B : Set67} {b : Bool}

inductive Shade (a : Arrows Q) (x y : V) (B : Set67) : V → Bool → Prop
  | last {z : V} : Q.adj x z → z ≠ y → a.f x z = y → B z → Shade a x y B z true
  | prev {z : V} {b : Bool} : Q.adj x z → z ≠ y → Shade a x y B (a.f x z) b → Shade a x y B z (!b)

theorem Shade.pos (h : Shade a x y B z b) : Q.adj x z ∧ z ≠ y := by
  cases h <;> constructor <;> assumption

theorem Shade.unique {c : Bool} (h : Shade a x y B z b) (g : Shade a x y B z c) :
    b = c := by
  induction h generalizing c with
  | last _ _ eq _ =>
    cases g with
    | last => rfl
    | prev _ _ u => exact (u.pos.2 eq).elim
  | prev _ _ u ih =>
    cases g with
    | last _ _ eq _ => exact (u.pos.2 eq).elim
    | prev _ _ v => exact congrArg Bool.not (ih v)

theorem Shade.rule (h : Shade a x y B z b) :
    Shade a x y B (a.f x z) (!b) ∨ (a.f x z = y ∧ B z ∧ b = true) := by
  cases h with
  | last _ _ e p => exact .inr ⟨e,p,rfl⟩
  | prev _ _ h => exact .inl (by simpa using h)

theorem Shade.mono {C : Set67} (h : Shade a x y B z b) (sub : ∀ u, B u → C u) :
    Shade a x y C z b := by
  induction h with
  | last e n f m => exact .last e n f (sub _ m)
  | prev e n _ ih => exact .prev e n ih

noncomputable def paint (a : Arrows Q) (x y : V) (B : Set67)
    (root : Option Bool) (flip : Bool) (u : V) : Option Bool :=
  if u = y then root else
    if h : ∃ c, Shade a x y B u c then some (h.choose ^^ flip) else none

@[simp] theorem paint_root (a : Arrows Q) (x y : V) (B : Set67) (r : Option Bool) (t : Bool) :
    paint a x y B r t y = r := by simp [paint]

theorem Shade.paints (h : Shade a x y B z b) (r : Option Bool) (t : Bool) :
    paint a x y B r t z = some (b ^^ t) := by
  have ex : ∃ c, Shade a x y B z c := ⟨_,h⟩
  rw [paint,if_neg h.pos.2,dif_pos ex,ex.choose_spec.unique h]

theorem paint_inv {r : Option Bool} {t : Bool} (n : z ≠ y)
    (h : paint a x y B r t z = some b) : ∃ c, Shade a x y B z c ∧ (c ^^ t) = b := by
  rw [paint,if_neg n] at h
  split at h
  · rename_i ex
    exact ⟨_,ex.choose_spec,Option.some.inj h⟩
  contradiction

theorem paint_adj {r : Option Bool} {t : Bool} (e : Q.adj x y)
    (u : V) (c : Bool) (h : paint a x y B r t u = some c) : Q.adj x u := by
  by_cases n : u = y
  · exact n.symm ▸ e
  obtain ⟨_,p,_⟩ := paint_inv n h
  exact p.pos.1

theorem paint_rule {r : Option Bool} {t : Bool} (n : z ≠ y)
    (h : paint a x y B r t z = some b) :
    paint a x y B r t (a.f x z) = some (!b) ∨ (a.f x z = y ∧ B z ∧ b = !t) := by
  obtain ⟨c,p,rfl⟩ := paint_inv n h
  rcases p.rule with q | ⟨eq,mem,rfl⟩
  · left
    rw [q.paints]
    cases c <;> cases t <;> rfl
  · exact .inr ⟨eq,mem,by cases t <;> rfl⟩

theorem Ring.unique (r : Ring a x S) (hz : S z) (hj : S j)
    (eq : a.f x z = a.f x j) : z = j := by
  apply Classical.byContradiction
  intro ne
  let W := fun i => S i ∧ i ≠ j
  have m := count_lt (S := W) (T := S) (fun _ h => h.1) hj (fun h => h.2 rfl)
  let vs := (List.finRange 67).filter fun i => decide (S i)
  let verts (P : Set67) := (List.finRange 67).filter fun i => decide (P i)
  let ws := verts W
  have sub : vs ⊆ ws.map (a.f x) := by
    intro i hi
    have si : S i := by simpa [vs] using hi
    obtain ⟨v,hv,t⟩ := r.prev i si
    by_cases h : v = j
    · subst v
      exact List.mem_map.mpr ⟨z,by simp [ws,verts,W,hz,ne],eq.trans t⟩
    exact List.mem_map.mpr ⟨v,by simp [ws,verts,W,hv,h],t⟩
  have nd : vs.Nodup := (List.nodup_finRange 67).sublist List.filter_sublist
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  exact Nat.not_le_of_lt m le

/-- Every cycle position except y reaches its predecessor j before returning to y. -/
theorem on_ring (r : Ring a x S) (hy : S y) (hj : S j) (fj : a.f x j = y)
    (bj : B j) (hz : S z) (n : z ≠ y) : ∃ b, Shade a x y B z b := by
  apply Classical.byContradiction
  intro no
  let U : Set67 := fun u => S u ∧ u ≠ y ∧ ¬ ∃ b, Shade a x y B u b
  have next (u) (h : U u) : U (a.f x u) := by
    have neq : a.f x u ≠ y := by
      intro eq
      have uj := r.unique h.1 hj (eq.trans fj.symm)
      exact h.2.2 ⟨true,.last (r.sub _ h.1) h.2.1 eq (uj.symm ▸ bj)⟩
    exact ⟨r.step u h.1,neq,fun ⟨_,p⟩ => h.2.2 ⟨_,.prev (r.sub _ h.1) h.2.1 p⟩⟩
  exact (r.minimal U (fun _ h => h.1) ⟨z,hz,n,no⟩ next y hy).2.1 rfl

theorem shade_next (r : Ring a x S) (hy : S y) (hj : S j) (fj : a.f x j = y) (bj : B j) :
    Shade a x y B (a.f x y) false := by
  have e := r.sub _ hy
  have n : a.f x y ≠ y := fun t => Q.loopless y (by have h := a.turn e; rw [t] at h; exact h)
  obtain ⟨b,h⟩ := on_ring r hy hj fj bj (r.step _ hy) n
  cases b
  · exact h
  exfalso
  let c := paint a x y B (some false) false
  apply a.banStar x c (paint_adj e) ⟨y,false,paint_root ..⟩
  intro u b g
  by_cases s : u = y
  · subst u
    change paint _ _ _ _ _ _ _ = _ at g
    rw [paint_root] at g
    cases g
    exact h.paints _ _
  rcases paint_rule s g with t|⟨t,_,rfl⟩
  · exact t
  rw [t]
  exact paint_root ..

/-- An unsigned spoke off the cut either first meets the cycle at y
or belongs to a closed region disjoint from the cycle. The latter
would require at least ten neighbours. -/
theorem unshaded (r : Ring a x S) (four : K4Free Q) (d : degree Q x ≤ 9)
    (hy : S y) (hj : S j) (fj : a.f x j = y) (bj : B j)
    (e : Q.adj x z) (n : z ≠ y) (no : ¬ ∃ b, Shade a x y B z b) : Feeds a x S y z := by
  apply Classical.byContradiction
  intro miss
  let U : Set67 := fun u => Q.adj x u ∧ u ≠ y ∧ (¬ ∃ b, Shade a x y B u b) ∧ ¬ Feeds a x S y u
  have off (u) (h : U u) (hu : S u) := h.2.2.1 (on_ring r hy hj fj bj hu h.2.1)
  have next (u) (h : U u) : U (a.f x u) :=
    ⟨a.step _ _ h.1,fun eq => h.2.2.2 (.last h.1 (off _ h) eq),
      fun ⟨_,p⟩ => h.2.2.1 ⟨_,.prev h.1 h.2.1 p⟩,
      fun f => h.2.2.2 (.more h.1 (off _ h) f)⟩
  have bound : count U + count S ≤ degree Q x :=
    count_disjoint_le (fun _ h => h.1) r.sub off
  have := a.closed_size four (S := U) (fun _ h => h.1) ⟨z,e,n,no,miss⟩ next
  have := r.size
  omega

end Erdos151.Order67.LowerDensity
