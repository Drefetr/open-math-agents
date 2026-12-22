import Order67ElevenAnchorAnchorChoices
import Order67ElevenAnchorSortedLabels

/-! Sorted finite anchor records with a coverage proof. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenAnchorRecordKey (z : Nat) (r : Nat × Nat) : Nat := r.1 * 2 ^ z + r.2

/-- Enumerate anchor records in nondecreasing composite-key order. -/
def elevenSortedAnchorRecords {z : Nat} (rows : Fin z → Nat) (prev : Nat) :
    List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | p :: ps =>
    ((elevenAnchorChoices rows p).filter fun m =>
      decide (prev ≤ elevenAnchorRecordKey z (p,m))).flatMap fun m =>
        (elevenSortedAnchorRecords rows (elevenAnchorRecordKey z (p,m)) ps).map ((p,m) :: ·)

theorem eleven_sorted_anchor_records_complete {z : Nat} (rows : Fin z → Nat)
    (records : List (Nat × Nat)) (prev : Nat)
    (hAllowed : ∀ r ∈ records, r.2 ∈ elevenAnchorChoices rows r.1)
    (hSorted : records.Pairwise (fun x y => elevenAnchorRecordKey z x ≤ elevenAnchorRecordKey z y))
    (hPrev : ∀ r ∈ records, prev ≤ elevenAnchorRecordKey z r) :
    records ∈ elevenSortedAnchorRecords rows prev (records.map Prod.fst) := by
  induction records generalizing prev with
  | nil => simp [elevenSortedAnchorRecords]
  | cons r rs ih =>
    rcases r with ⟨p,m⟩
    have hm : m ∈ elevenAnchorChoices rows p := hAllowed (p,m) (by simp)
    have hhead : prev ≤ elevenAnchorRecordKey z (p,m) := hPrev (p,m) (by simp)
    have hpair := List.pairwise_cons.mp hSorted
    have hTail : ∀ r ∈ rs, r.2 ∈ elevenAnchorChoices rows r.1 := by
      intro r hr
      exact hAllowed r (by simp [hr])
    have hTailPrev : ∀ r ∈ rs, elevenAnchorRecordKey z (p,m) ≤ elevenAnchorRecordKey z r :=
      hpair.1
    have hRec := ih (elevenAnchorRecordKey z (p,m)) hTail hpair.2 hTailPrev
    simp only [List.map_cons, elevenSortedAnchorRecords, List.mem_flatMap]
    refine ⟨m, ?_, List.mem_map.mpr ⟨rs, hRec, rfl⟩⟩
    exact List.mem_filter.mpr ⟨hm, decide_eq_true hhead⟩

open Classical in
/-- Some labeling of the physical anchors occurs in the sorted finite record
search, with its actual private-size sequence. -/
theorem eleven_anchor_actual_sorted_records_mem
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (rows : Fin z → Nat)
    (hRows : ∀ i j, (rows i).testBit j.val = true ↔ G.Adj (f i).1 (f j).1) :
    ∃ g' : Fin 11 ≃ (I : Set (Fin 67)),
      let records := List.ofFn fun k : Fin 11 =>
        ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
      records ∈ elevenSortedAnchorRecords rows 0 (records.map Prod.fst) := by
  obtain ⟨g', hs⟩ := eleven_anchor_exists_sorted_labels f g
  refine ⟨g', ?_⟩
  let records := List.ofFn fun k : Fin 11 =>
    ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
  apply eleven_sorted_anchor_records_complete
  · intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact eleven_anchor_actual_mask_mem_choices hG hNo14 hI hSize (g' k).property f rows hRows
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hs (le_of_lt hij)
  · intro r hr
    exact Nat.zero_le _

end Erdos151.Order67
