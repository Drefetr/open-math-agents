import Order67ElevenAnchorAnchorSortedTuples

/-! Enumerate sorted anchor records within an ordinary-contact budget. -/
namespace Erdos151.Order67

open Finset

def elevenAnchorRecordCost (z : Nat) (r : Nat × Nat) : Nat :=
  (maskFinset (n := z) r.2).card

private def elevenCappedAnchorChoices {z : Nat} (rows : Fin z → Nat) (p : Nat) : List Nat :=
  if p = 3 then [0] else elevenAnchorChoices rows p

private theorem eleven_anchor_choice_mem_capped {z : Nat} (rows : Fin z → Nat)
    {p m : Nat} (h : m ∈ elevenAnchorChoices rows p) :
    m ∈ elevenCappedAnchorChoices rows p := by
  by_cases hp : p = 3
  · subst p
    obtain ⟨hBound, hCheck⟩ := List.mem_filter.mp h
    simp only [elevenAnchorChoiceCheck, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    have hCard : (maskFinset (n := z) m).card ≤ 0 := hCheck.1.1
    have hEmpty := card_eq_zero.mp (Nat.le_zero.mp hCard)
    have hZero : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < z
      · have hNot : (⟨i, hi⟩ : Fin z) ∉ maskFinset m := by simp [hEmpty]
        simpa using hNot
      · have hzle : z ≤ i := by omega
        have hm : m < 2 ^ i := (List.mem_range.mp hBound).trans_le
          (Nat.pow_le_pow_right (by decide) hzle)
        simpa using Nat.testBit_eq_false_of_lt hm
    simp [elevenCappedAnchorChoices, hZero]
  · simpa [elevenCappedAnchorChoices, hp] using h

def elevenCappedAnchorRecords {z : Nat} (rows : Fin z → Nat) (prev cap : Nat) :
    List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | p :: ps =>
    ((elevenCappedAnchorChoices rows p).filter fun m =>
      decide (prev ≤ elevenAnchorRecordKey z (p, m) ∧ elevenAnchorRecordCost z (p, m) ≤ cap)).flatMap fun m =>
        (elevenCappedAnchorRecords rows (elevenAnchorRecordKey z (p, m))
          (cap - elevenAnchorRecordCost z (p, m)) ps).map ((p, m) :: ·)

theorem eleven_capped_anchor_records_complete {z : Nat} (rows : Fin z → Nat)
    {prev cap : Nat} {sizes : List Nat} {records : List (Nat × Nat)}
    (h : records ∈ elevenSortedAnchorRecords rows prev sizes)
    (hCap : (records.map (elevenAnchorRecordCost z)).sum ≤ cap) :
    records ∈ elevenCappedAnchorRecords rows prev cap sizes := by
  induction sizes generalizing prev cap records with
  | nil => simpa [elevenSortedAnchorRecords, elevenCappedAnchorRecords] using h
  | cons p ps ih =>
    simp only [elevenSortedAnchorRecords, List.mem_flatMap] at h
    obtain ⟨m, hm, hTail⟩ := h
    obtain ⟨hm, hPrev⟩ := List.mem_filter.mp hm
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hTail
    simp only [List.map_cons, List.sum_cons] at hCap
    simp only [elevenCappedAnchorRecords, List.mem_flatMap]
    refine ⟨m, List.mem_filter.mpr ⟨eleven_anchor_choice_mem_capped rows hm, ?_⟩,
      List.mem_map.mpr ⟨tail, ih ht (by omega), rfl⟩⟩
    exact decide_eq_true ⟨of_decide_eq_true hPrev, by omega⟩

/-- Search one branch at a time so a refutation need not construct the whole record list. -/
def elevenCappedAnchorSearch {z : Nat} (rows : Fin z → Nat)
    (accept : List (Nat × Nat) → Bool) (reversed : List (Nat × Nat)) (prev cap : Nat) :
    List Nat → Bool
  | [] => accept reversed.reverse
  | p :: ps =>
    (elevenCappedAnchorChoices rows p).any fun m =>
      let r := (p, m)
      decide (prev ≤ elevenAnchorRecordKey z r ∧ elevenAnchorRecordCost z r ≤ cap) &&
        elevenCappedAnchorSearch rows accept (r :: reversed) (elevenAnchorRecordKey z r)
          (cap - elevenAnchorRecordCost z r) ps

theorem eleven_capped_anchor_search_complete {z : Nat} (rows : Fin z → Nat)
    (accept : List (Nat × Nat) → Bool) (reversed : List (Nat × Nat))
    {prev cap : Nat} {sizes : List Nat} {records : List (Nat × Nat)}
    (hRecords : records ∈ elevenCappedAnchorRecords rows prev cap sizes)
    (hAccept : accept (reversed.reverse ++ records) = true) :
    elevenCappedAnchorSearch rows accept reversed prev cap sizes = true := by
  induction sizes generalizing reversed prev cap records with
  | nil =>
    have hNil : records = [] := List.mem_singleton.mp hRecords
    simpa [elevenCappedAnchorSearch, hNil] using hAccept
  | cons p ps ih =>
    simp only [elevenCappedAnchorRecords, List.mem_flatMap] at hRecords
    obtain ⟨m, hChoice, hMapped⟩ := hRecords
    obtain ⟨hChoice, hFits⟩ := List.mem_filter.mp hChoice
    obtain ⟨rest, hTail, rfl⟩ := List.mem_map.mp hMapped
    have hNext : accept (((p, m) :: reversed).reverse ++ rest) = true := by
      simpa [List.reverse_cons, List.append_assoc] using hAccept
    simp only [elevenCappedAnchorSearch, List.any_eq_true, Bool.and_eq_true]
    exact ⟨m, hChoice, hFits, ih ((p, m) :: reversed) hTail hNext⟩

def elevenCappedAnchorHeadSearch {z : Nat} (rows : Fin z → Nat)
    (accept : List (Nat × Nat) → Bool) (p m cap : Nat) (tail : List Nat) : Bool :=
  decide (m ∈ elevenCappedAnchorChoices rows p ∧ elevenAnchorRecordCost z (p, m) ≤ cap) &&
    elevenCappedAnchorSearch rows accept [(p, m)] (elevenAnchorRecordKey z (p, m))
      (cap - elevenAnchorRecordCost z (p, m)) tail

theorem eleven_capped_anchor_search_false_of_heads {z : Nat} (rows : Fin z → Nat)
    (accept : List (Nat × Nat) → Bool) (p cap : Nat) (tail : List Nat)
    (h : ∀ m : Fin (2 ^ z), elevenCappedAnchorHeadSearch rows accept p m.val cap tail = false) :
    elevenCappedAnchorSearch rows accept [] 0 cap (p :: tail) = false := by
  apply Bool.eq_false_iff.mpr
  intro hSearch
  simp only [elevenCappedAnchorSearch, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hSearch
  obtain ⟨m, hm, ⟨_, hCost⟩, hmSearch⟩ := hSearch
  have hBound : m < 2 ^ z := by
    by_cases hp : p = 3
    · have hm0 : m = 0 := by simpa [elevenCappedAnchorChoices, hp] using hm
      rw [hm0]
      exact pow_pos (by decide : 0 < (2 : Nat)) _
    · have hmChoice : m ∈ elevenAnchorChoices rows p := by
        simpa [elevenCappedAnchorChoices, hp] using hm
      exact List.mem_range.mp (List.mem_filter.mp hmChoice).1
  have hNo := h ⟨m, hBound⟩
  have hYes : elevenCappedAnchorHeadSearch rows accept p m cap tail = true := by
    simp only [elevenCappedAnchorHeadSearch, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hm, hCost⟩, hmSearch⟩
  have hAbsurd : false = true := hNo.symm.trans hYes
  cases hAbsurd

end Erdos151.Order67
