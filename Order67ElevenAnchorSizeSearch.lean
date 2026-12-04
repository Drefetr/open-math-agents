import Order67ElevenAnchorAnchorSortedTuples

/-! Complete finite enumeration of the sorted private-group size sequences. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenSortedSizeLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, lo => ((List.range 4).filter fun p => decide (lo ≤ p)).flatMap fun p =>
      (elevenSortedSizeLists n p).map (p :: ·)

theorem eleven_sorted_sizes_complete (xs : List Nat) (lo : Nat)
    (hBound : ∀ p ∈ xs, p ≤ 3)
    (hSorted : xs.Pairwise (· ≤ ·)) (hLo : ∀ p ∈ xs, lo ≤ p) :
    xs ∈ elevenSortedSizeLists xs.length lo := by
  induction xs generalizing lo with
  | nil => simp [elevenSortedSizeLists]
  | cons p ps ih =>
    have hp : p ≤ 3 := hBound p (by simp)
    have hpl : lo ≤ p := hLo p (by simp)
    have hpair := List.pairwise_cons.mp hSorted
    have htail : ∀ q ∈ ps, q ≤ 3 := by
      intro q hq
      exact hBound q (by simp [hq])
    have hrec := ih p htail hpair.2 hpair.1
    simp only [List.length_cons, elevenSortedSizeLists, List.mem_flatMap]
    refine ⟨p, ?_, List.mem_map.mpr ⟨ps, hrec, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hpl⟩

open Classical in
theorem eleven_anchor_exists_sorted_sizes
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) :
    ∃ g' : Fin 11 ≃ (I : Set (Fin 67)),
      let sizes := List.ofFn fun k : Fin 11 => (privateGroup (G := G) I (g' k).1).card
      sizes ∈ elevenSortedSizeLists 11 0 ∧
      Monotone (fun k => (privateGroup (G := G) I (g' k).1).card * 2 ^ z +
        elevenAnchorLinkMask f (g' k).1) := by
  obtain ⟨g', hs⟩ := eleven_anchor_exists_sorted_labels f g
  refine ⟨g', ?_, hs⟩
  let sizes := List.ofFn fun k : Fin 11 => (privateGroup (G := G) I (g' k).1).card
  have hcomponents := eleven_anchor_sorted_label_components f g' hs
  have hbound : ∀ p ∈ sizes, p ≤ 3 := by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact eleven_anchor_private_size_le_three hNo14 hI hSize (g' k).property
  have hsorted : sizes.Pairwise (· ≤ ·) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact (hcomponents i j (le_of_lt hij)).1
  have h := eleven_sorted_sizes_complete sizes 0 hbound hsorted (by simp)
  simpa [sizes] using h

end Erdos151.Order67
