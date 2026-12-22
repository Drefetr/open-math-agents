import order67_lean.exterior41.Exterior41

/-! Sharp order bounds for triangle-free bases through independence four.
All degree tests are internal to the selected base. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

def remote (F : Host) (W : Set67) (x : V) : Set67 :=
  fun y => W y ∧ y ≠ x ∧ ¬ F.adj x y

theorem remote_count (F : Host) {W : Set67} {x : V} (hx : W x) :
    count (remote F W x) + into F W x + 1 = count W := by
  let D := fun y => W y ∧ y ≠ x
  let N := fun y => W y ∧ F.adj x y
  have l := count_disjoint_le (U := D) (S := remote F W x) (T := N)
    (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => ⟨h.1,fun e => F.loopless x (e ▸ h.2)⟩)
    (fun _ a b => a.2.2 b.2)
  have u := count_cover_le (U := D) (S := remote F W x) (T := N)
    (fun y h => (Classical.em (F.adj x y)).symm.imp
      (fun a => ⟨h.1,h.2,a⟩) (fun a => ⟨h.1,a⟩))
  have a := count_disjoint_le (U := W) (S := D) (T := fun y => y = x)
    (fun _ h => h.1) (fun _ e => e.symm ▸ hx) (fun _ h => h.2)
  have b := count_cover_le (U := W) (S := D) (T := fun y => y = x)
    (fun y h => (Classical.em (y = x)).symm.imp_left (fun e => ⟨h,e⟩))
  rw [count_singleton] at a b
  change count (remote F W x) + count N + 1 = count W
  omega

variable {F : Host} {W : Set67} {h : Nat}

theorem remote_bound
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ h+1)
    {x : V} (hx : W x) :
    ∀ S : Set67, (∀ y, S y → remote F W x y) → Independent F S → count S ≤ h := by
  intro S sub ind
  let T := fun y => S y ∨ y = x
  have it : Independent F T := by
    rintro y z (a|rfl) (b|rfl)
    · exact ind y z a b
    · exact fun e => (sub y a).2.2 (F.symm e)
    · exact (sub z b).2.2
    · exact F.loopless _
  have l := count_disjoint_le (U := T) (S := S) (T := fun y => y = x)
    (fun _ a => .inl a) (fun _ b => .inr b) (fun y a => (sub y a).2.1)
  rw [count_singleton] at l
  have u := bound T (fun y a => a.elim (fun b => (sub y b).1) (fun e => e.symm ▸ hx)) it
  omega

theorem degree_top (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ h)
    (x : V) : into F W x ≤ h :=
  bound (fun y => W y ∧ F.adj x y) (fun _ a => a.1)
    (fun y z a b e => tf x y z ⟨a.2,e,F.symm b.2⟩)

private theorem nonempty_base (pos : 0 < count W) : ∃ x, W x := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := W) (fun x h => no ⟨x,h⟩)
  omega

theorem w0 (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 0) :
    count W = 0 := by
  apply count_empty
  intro x hx
  have := bound (fun y => y = x) (fun _ e => e.symm ▸ hx) (by
    rintro _ _ rfl rfl
    exact F.loopless _)
  rw [count_singleton] at this
  omega

theorem w1 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 1) :
    count W ≤ 2 := by
  by_cases pos : 0 < count W
  · obtain ⟨x,hx⟩ := nonempty_base pos
    have := w0 (remote_bound bound hx)
    have := degree_top tf bound x
    have := remote_count F hx
    omega
  · omega

theorem degree2 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 2)
    {x : V} (hx : W x) : count W ≤ into F W x + 3 ∧ into F W x ≤ 2 := by
  refine ⟨?_,degree_top tf bound x⟩
  have := w1 tf (remote_bound bound hx)
  have := remote_count F hx
  omega

theorem w2 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 2) :
    count W ≤ 5 := by
  by_cases pos : 0 < count W
  · obtain ⟨x,hx⟩ := nonempty_base pos
    have := degree2 tf bound hx
    omega
  · omega

theorem degree3 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 3)
    {x : V} (hx : W x) : count W ≤ into F W x + 6 ∧ into F W x ≤ 3 := by
  refine ⟨?_,degree_top tf bound x⟩
  have := w2 tf (remote_bound bound hx)
  have := remote_count F hx
  omega

theorem restricted_sum (F : Host) (W : Set67) :
    total (fun x => keep (W x) (into F W x : Int)) = 2 * edges (cut F W) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro x
  by_cases hx : W x
  · have e : (cut F W).adj x = (fun y => W y ∧ F.adj x y) := by
      funext y
      exact propext ⟨fun a => ⟨a.2.2,a.1⟩,fun a => ⟨a.2,hx,a.1⟩⟩
    simp [degree,keep,hx,e,into]
  · have e : degree (cut F W) x = 0 := count_empty (fun _ a => hx a.2.1)
    simp [keep,hx,e]

theorem w3 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 3) :
    count W ≤ 8 := by
  apply Classical.byContradiction
  intro many
  have reg (x) (hx : W x) : into F W x = 3 ∧ count W = 9 := by
    have := degree3 tf bound hx
    omega
  obtain ⟨x,hx⟩ := nonempty_base (W := W) (by omega)
  have s := total_congr (f := fun y => keep (W y) (into F W y : Int))
    (g := fun y => keep (W y) 3) (fun y => by
      by_cases hy : W y
      · rw [(reg y hy).1]
        rfl
      · simp [keep,hy])
  rw [restricted_sum,total_keep,(reg x hx).2] at s
  omega

theorem degree4 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 4)
    {x : V} (hx : W x) : count W ≤ into F W x + 9 ∧ into F W x ≤ 4 := by
  refine ⟨?_,degree_top tf bound x⟩
  have := w3 tf (remote_bound bound hx)
  have := remote_count F hx
  omega

theorem w4 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 4) :
    count W ≤ 13 := by
  by_cases pos : 0 < count W
  · obtain ⟨x,hx⟩ := nonempty_base pos
    have := degree4 tf bound hx
    omega
  · omega

theorem degree5 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 5)
    {x : V} (hx : W x) : count W ≤ into F W x + 14 ∧ into F W x ≤ 5 := by
  refine ⟨?_,degree_top tf bound x⟩
  have := w4 tf (remote_bound bound hx)
  have := remote_count F hx
  omega

end Erdos151.Order67.Private41
