import Order67G11LeafData
import Order67G11StarWidth

/-! A marked degree-two vertex belongs to one triangle. Its contribution
is charged only while both other vertices remain. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {x y z : Fin n} {R : Finset (Fin n)}

noncomputable def leaves (G : SimpleGraph (Fin n)) :=
  univ.filter fun y => G.degree y - bareDegree G y = 2

noncomputable def quiet (G : SimpleGraph (Fin n)) := stars G ∪ leaves G

noncomputable def keptLeaves (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  (leaves G).filter fun y => 2 ≤ insideMarked G R y

noncomputable def leafWidth (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  3*starWidth G R + 2*(keptLeaves G R).card

theorem mem_leaves : x ∈ leaves G ↔ G.degree x - bareDegree G x = 2 := by simp [leaves]

theorem leaves_not_stars (hx : x ∈ leaves G) : x ∉ stars G := by
  intro star
  have := (mem_stars.mp star).1
  have := mem_leaves.mp hx
  omega

theorem quiet_live_disjoint (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    Disjoint (quiet G) (live G R) := by
  apply Finset.disjoint_left.mpr
  intro y hy hl
  rcases mem_union.mp hy with hs|ht
  · exact Finset.disjoint_left.mp (stars_live_disjoint G R) hs hl
  have hn := (live_degree hl).trans (insideMarked_mono G (subset_univ _) y)
  rw [insideMarked_univ,mem_leaves.mp ht] at hn
  omega

theorem leafWidth_erase_live (hx : x ∈ live G R) (sub : quiet G ⊆ R) :
    leafWidth G R + 3*insideMarked G (live G R) x ≤ leafWidth G (R.erase x) + 3*insideMarked G R x := by
  let M := markedGraph (labelOriginal G)
  have h (y) : insideMarked G R y =
      insideMarked G (R.erase x) y + if M.Adj x y then 1 else 0 := by
    unfold insideMarked
    rw [card_filter,card_filter,← add_sum_erase _ _ (live_subset G R hx)]
    by_cases a : M.Adj x y
    · rw [if_pos a,if_pos a.symm,add_comm]
    · rw [if_neg a,if_neg (fun e => a e.symm),add_comm]
  have eq := sum_congr (rfl : stars G = stars G) (fun y _ => h y)
  rw [sum_add_distrib,← card_filter] at eq
  change starWidth G R = starWidth G (R.erase x) + insideMarked G (stars G) x at eq
  have lc : (keptLeaves G R).card ≤ (keptLeaves G (R.erase x)).card +
      insideMarked G (leaves G) x := by
    refine (card_le_card ?_).trans (card_union_le (keptLeaves G (R.erase x)) ((leaves G).filter (M.Adj x)))
    intro y hy
    obtain ⟨hm,hi⟩ := mem_filter.mp hy
    by_cases hv : M.Adj x y
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hv⟩)
    have := h y
    rw [if_neg hv] at this
    exact mem_union_left _ (mem_filter.mpr ⟨hm,by omega⟩)
  have sep := quiet_live_disjoint G R
  have sep' : Disjoint (stars G) (leaves G) :=
    Finset.disjoint_left.mpr fun _ hv hw => leaves_not_stars hw hv
  have count := insideMarked_mono G (union_subset sub (live_subset G R)) x
  unfold insideMarked at count
  rw [filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))] at count
  unfold quiet at count
  rw [filter_union,card_union_of_disjoint (sep'.mono (filter_subset _ _) (filter_subset _ _))] at count
  change insideMarked G (stars G) x + insideMarked G (leaves G) x + insideMarked G (live G R) x ≤
    insideMarked G R x at count
  unfold leafWidth
  omega

theorem leafWidth_erase (hx : x ∈ live G R) (sub : quiet G ⊆ R) :
    leafWidth G R + 3*8 ≤ leafWidth G (R.erase x) + 3*insideMarked G R x := by
  have := leafWidth_erase_live hx sub
  have := live_degree hx
  omega

theorem leafWidth_univ (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s) :
    (∑ v, leafBonus (G.degree v) (bareDegree G v) (X v).I.card) + 9*(stars G).card ≤
      leafWidth G univ := by
  have same : keptLeaves G univ = leaves G := by
    apply filter_eq_self.mpr
    intro y hy
    rw [insideMarked_univ,mem_leaves.mp hy]
  have starsum := starWidth_univ G X
  unfold leafBonus leafWidth
  rw [sum_add_distrib,← mul_sum,same]
  have le : (∑ v, if G.degree v - bareDegree G v = 2 then 2 else 0) = 2*(leaves G).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  rw [le]
  omega

#print axioms leafWidth_univ
#print axioms leafWidth_erase
end Erdos151.Order67.G11Core
