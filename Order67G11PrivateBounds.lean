import Order67G11PrivateMantel
import Order67G11PrivateRows

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v
namespace Assignment
variable (h : Assignment G v p X ends)
include h

private theorem disjoint_supports (_hi : i ∈ S) (hx : x ∈ mates X ends i)
    (hy : y ∈ mates X ends i) (e : G.Adj (p (opp ends i x)) (p (opp ends i y))) :
    let F := fun z => shared G v p i (opp ends i z)
    1 ≤ (F x).card ∧ 1 ≤ (F y).card ∧ (F x).card+(F y).card ≤ (hid G v p i).card := by
  intro F
  have first (u w) (hu : u ∈ mates X ends i) (hw : w ∈ mates X ends i)
      (a : G.Adj (p (opp ends i u)) (p (opp ends i w))) : 1 ≤ (F u).card := by
    have bad : ¬ Bare G (p i) (p (opp ends i u)) := fun b =>
      b.2 ⟨_,(h.forced_adj hw).symm,a.symm⟩
    exact card_pos.mpr ((h.forced (mem_filter.mp hu).1 (mem_filter.mp hu).2
      (h.both hu) (h.pair hu).2.1).resolve_left bad).2
  refine ⟨first x y hx hy e,first y x hy hx e.symm,?_⟩
  have dis : Disjoint (F x) (F y) := by
    apply Finset.disjoint_left.mpr
    intro a ax ay
    have tri := G.is3Clique_triple_iff.mpr ⟨h.forced_adj hx,h.forced_adj hy,e⟩
    apply h.h4 _ (tri.insert (a := a) ?_)
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact (mem_filter.mp (mem_inter.mp ax).1).2.2.1
    · exact (mem_filter.mp (mem_inter.mp ax).2).2.2.1
    · exact (mem_filter.mp (mem_inter.mp ay).2).2.2.1
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

theorem private_bound (hi : i ∈ S) :
    chords G (fun x => p (opp ends i x)) (mates X ends i) ≤ 2*(row G v p X ends i).C := by
  let T := mates X ends i
  let J := single G v p X ends i
  let f (x) := p (opp ends i x)
  have sub : J ⊆ T := filter_subset _ _
  have m : chords G f T ≤ 2*(T.card*T.card/4) :=
    chords_mantel h.h4 f (p i) T fun _ hx => h.forced_adj hx
  change chords G f T ≤ 2*(row G v p X ends i).C
  unfold Row.C row
  dsimp only
  by_cases r1 : (hid G v p i).card < 2
  · rw [if_pos r1]
    rw [chords_empty (G := G) (p := f) (L := T) ?_]
    intro x hx y hy e
    obtain ⟨z1,z2,z3⟩ := h.disjoint_supports hi hx hy e
    dsimp only at z1 z2 z3
    omega
  rw [if_neg r1]
  by_cases r2 : (hid G v p i).card = 2
  · rw [if_pos r2]
    have l : ∀ x ∈ T, ∀ y ∈ T, G.Adj (f x) (f y) → x ∈ J := by
      intro x hx y hy e
      obtain ⟨z1,z2,z3⟩ := h.disjoint_supports hi hx hy e
      dsimp only at z1 z2 z3
      exact mem_filter.mpr ⟨hx,by omega⟩
    rw [chords_in sub l]
    exact chords_mantel h.h4 f (p i) J fun _ hx => h.forced_adj (sub hx)
  rw [if_neg r2]
  by_cases r3 : (hid G v p i).card = 3
  · rw [if_pos r3]
    rw [mul_min_of_nonneg _ _ (by decide : (0:Nat) ≤ 2)]
    apply le_min m
    apply chords_touch sub
    intro x hx y hy e
    obtain ⟨z1,z2,z3⟩ := h.disjoint_supports hi hx hy e
    dsimp only at z1 z2 z3
    by_cases q : (shared G v p i (opp ends i x)).card = 1
    · exact Or.inl (mem_filter.mpr ⟨hx,q⟩)
    · exact Or.inr (mem_filter.mpr ⟨hy,by omega⟩)
  rw [if_neg r3]
  exact m

theorem double_bound (hi : i ∈ S) :
    chords G id (mates X ends i) ≤ 2*(row G v p X ends i).X := by
  let T := mates X ends i
  let J := T \ T.filter (Bare G i)
  have sub : J ⊆ T := sdiff_subset
  have l : ∀ x ∈ T, ∀ y ∈ T, G.Adj (id x) (id y) → x ∈ J := by
    intro x hx y hy e
    exact mem_sdiff.mpr ⟨hx,fun u => (mem_filter.mp u).2.2
      ⟨y,h.touch_adj (mem_filter.mp hy).1 (mem_filter.mp hy).2,e.symm⟩⟩
  rw [chords_in sub l]
  by_cases bare : Bare G v i
  · have empty : J=∅ := by
      unfold J
      rw [filter_true_of_mem (fun _ hx => h.bare_mates bare hx),sdiff_self]
      rfl
    simp [empty,chords]
  have m : i ∈ markedNbrs G v := mem_filter.mpr
    ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hi,bare⟩
  by_cases small : bareDegree G i - loss G v p X i + slots G v i ≤ 10
  · have c : J.card = T.card + 1 - (bareDegree G i - loss G v p X i) := by
      have b := h.bare_sum hi
      rw [if_neg bare] at b
      unfold J T
      rw [card_sdiff_of_subset (filter_subset _ _)]
      omega
    have z := chords_mantel h.h4 id i J (fun x hx =>
      (h.touch_adj (mem_filter.mp (sub hx)).1 (mem_filter.mp (sub hx)).2).symm)
    rw [c] at z
    simpa only [Row.X,row,bare,not_false_eq_true,decide_true,true_and,small,if_true] using z
  have w (x) (hx : x ∈ J) : i ∈ contactUTarget G v x :=
    (h.touch x (mem_filter.mp (sub hx)).1 i (mem_filter.mp (sub hx)).2).resolve_left
      (fun b => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,rev b⟩))
  obtain ⟨upper,off⟩ := h.bound i m
  have none : ∀ x ∈ J, ∀ y ∈ J, ¬G.Adj (id x) (id y) := fun x hx y hy =>
    off (by omega) x (h.rest_out (mem_filter.mp (sub hx)).1)
      y (h.rest_out (mem_filter.mp (sub hy)).1) (w _ hx) (w _ hy)
  rw [chords_empty none]
  omega

end Assignment
end Erdos151.Order67.G11.PrivatePath
