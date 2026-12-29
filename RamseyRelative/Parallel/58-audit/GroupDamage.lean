import GroupBase

/-!
Tag a class point by its class, and a private point by the *home*
of its layer.  Only 2h tags can be contaminated by h edits.
-/

namespace Price58.Graph

variable {U V : Type} [DecidableEq V]
variable {H K : Graph U} {E : Finset (U × U)} {h : ℕ}

/-- The tags at both endpoints of every listed pair. -/
def damage (tag : U → V) (E : Finset (U × U)) : Finset V :=
  E.image (fun e => tag e.1) ∪ E.image (fun e => tag e.2)

theorem damage_card {tag : U → V} (bound : E.card ≤ h) :
    (damage tag E).card ≤ 2*h := by
  rw [Nat.two_mul]
  exact (Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_image_le.trans bound) (Finset.card_image_le.trans bound))

theorem Covers.clean (changes : H.Covers K E) {tag : U → V} {x : U}
    (fresh : tag x ∉ damage tag E) (y : U) : H.adj x y ↔ K.adj x y := by
  apply changes
  · intro e
    exact fresh (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),e,rfl⟩))
  · intro e
    exact fresh (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y,x),e,rfl⟩))

theorem Covers.cleanFree (changes : H.Covers K E) {tag : U → V} {s : Finset U}
    (a : H.Free s) (fresh : ∀ x ∈ s, tag x ∉ damage tag E) : K.Free s := by
  intro x hx y hy e
  exact a x hx y hy ((changes.clean (fresh x hx) y).mpr e)

variable [DecidableEq U]

/-- Once xy changes, at least one of h centres keeps both legs.
This argument applies to insertions and erasures, at the final graph. -/
theorem Covers.legs (changes : H.Covers K E) (bound : E.card ≤ h)
    {x y : U} (change : ¬ (H.adj x y ↔ K.adj x y)) {centres : Finset U}
    (large : h ≤ centres.card) (away : ∀ z ∈ centres, z ≠ x ∧ z ≠ y) :
    ∃ z ∈ centres, (H.adj x z ↔ K.adj x z) ∧ (H.adj y z ↔ K.adj y z) := by
  have listed : (x,y) ∈ E ∨ (y,x) ∈ E := by
    by_contra n
    exact change (changes x y (fun t => n (.inl t)) (fun t => n (.inr t)))
  let f : U × U → U := fun e => if e.1 = x ∨ e.1 = y then e.2 else e.1
  have missing : ∃ z ∈ centres, z ∉ E.image f := by
    by_contra miss
    have sub : centres ⊆ E.image f := by
      intro z hz
      by_contra bad
      exact miss ⟨z,hz,bad⟩
    have strict : centres ⊂ E.image f := by
      refine ⟨sub, ?_⟩
      intro rev
      rcases listed with e|e
      · exact (away y (rev (Finset.mem_image.mpr ⟨(x,y), e, by simp [f]⟩))).2 rfl
      · exact (away x (rev (Finset.mem_image.mpr ⟨(y,x), e, by simp [f]⟩))).1 rfl
    exact Nat.not_le_of_lt (Finset.card_lt_card strict)
      (Finset.card_image_le.trans (bound.trans large))
  obtain ⟨z,hz,out⟩ := missing
  obtain ⟨a,b⟩ := away z hz
  refine ⟨z,hz,changes x z ?_ ?_,changes y z ?_ ?_⟩
  all_goals
    intro e
    exact out (Finset.mem_image.mpr ⟨_,e,by simp [f,a,b]⟩)

def Protected (H : Graph U) (h : ℕ) (x y : U) : Prop :=
  ¬ H.adj x y ∧ ∃ centres : Finset U, h ≤ centres.card ∧
    ∀ z ∈ centres, H.adj x z ∧ H.adj y z

theorem Covers.block (changes : H.Covers K E) (bound : E.card ≤ h)
    (tri : K.TriangleFree) {x y : U} (guard : H.Protected h x y) : ¬ K.adj x y := by
  obtain ⟨absent,T,large,legs⟩ := guard
  intro e
  have change : ¬ (H.adj x y ↔ K.adj x y) := fun a => absent (a.mpr e)
  have away (z : U) (hz : z ∈ T) : z ≠ x ∧ z ≠ y := by
    obtain ⟨a,b⟩ := legs z hz
    exact ⟨fun zx => H.loop x (zx ▸ a),fun zy => H.loop y (zy ▸ b)⟩
  obtain ⟨z,hz,a,b⟩ := changes.legs bound change large away
  exact tri e (a.mp (legs z hz).1) (b.mp (legs z hz).2)

end Price58.Graph
