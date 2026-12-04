import Order67ZeroMarkDegreeFiveLabel
import Order67DiscardedLowPairs
import Order67SoleIsolateDomination

/-! A zero-excess receiver makes compulsory shared lows distinct. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem compulsory_budget_bare_reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, h1, h2⟩ => h.2 ⟨z, h2, h1⟩⟩

/-- Each compulsory partner consumes either one discarded old low or
one retained contact to an omitted saturated high. A second terminal
containing the center and the partners prevents reusing a witness. -/
theorem compulsory_partners_le_discard_and_retained_budgets
    {H R K A U : Finset (Fin n)} {x : Fin n} {d b : Nat}
    (hIndR : G.IsIndepSet R)
    (hZeroR : (∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2)) = 0)
    (hx : x ∈ R ∩ H) (hxA : x ∉ A) (hPartners : A ⊆ R ∩ H) (hSat : A ⊆ U)
    (hCover : ∀ a ∈ A, ∃ l ∉ H, Bare G x l ∧ Bare G a l)
    (hDiscard : ((bareNeighborhood G x) \ K).card ≤ d)
    (hRetained : (∑ l ∈ K \ H, bareContacts G U l) ≤ b) : A.card ≤ d + b := by
  classical
  have hExists (a : A) := hCover a a.property
  choose low hLow hCenter hPartner using hExists
  have hInj : Function.Injective low := by
    intro a a' hEq
    apply Subtype.ext
    by_contra hNe
    let X : Finset (Fin n) := {x, a.val, a'.val}
    have ha : x ≠ a.val := fun he => hxA (he ▸ a.property)
    have ha' : x ≠ a'.val := fun he => hxA (he ▸ a'.property)
    refine zero_omitted_low_excess_excludes_three_mask_contacts (T := X)
      hIndR hZeroR (hLow a) ?_ ?_ ?_
    · intro v hv
      simp only [X, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hx
      · exact hPartners a.property
      · exact hPartners a'.property
    · intro v hv
      simp only [X, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact mem_bareHighMask.mpr ⟨(mem_inter.mp hx).2, compulsory_budget_bare_reverse (hCenter a)⟩
      · exact mem_bareHighMask.mpr ⟨(mem_inter.mp (hPartners a.property)).2,
          compulsory_budget_bare_reverse (hPartner a)⟩
      · exact mem_bareHighMask.mpr ⟨(mem_inter.mp (hPartners a'.property)).2,
          compulsory_budget_bare_reverse (hEq.symm ▸ hPartner a')⟩
    · simp [X, ha, ha', hNe]
  let W := A.attach.image low
  have hCard : W.card = A.card := by simp [W, card_image_of_injective _ hInj]
  have hLost : (W \ K).card ≤ d := by
    apply (card_le_card (t := bareNeighborhood G x \ K) ?_).trans hDiscard
    intro l hl
    obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hl).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hCenter a⟩, (mem_sdiff.mp hl).2⟩
  have hKeptSub : W ∩ K ⊆ K \ H := by
    intro l hl
    obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_inter.mp hl).1
    exact mem_sdiff.mpr ⟨(mem_inter.mp hl).2, hLow a⟩
  have hKept : (W ∩ K).card ≤ b := by
    calc
      (W ∩ K).card = ∑ _ ∈ W ∩ K, (1 : Nat) := by simp
      _ ≤ ∑ l ∈ W ∩ K, bareContacts G U l := by
        apply sum_le_sum
        intro l hl
        obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_inter.mp hl).1
        exact card_pos.mpr ⟨a, mem_filter.mpr
          ⟨hSat a.property, compulsory_budget_bare_reverse (hPartner a)⟩⟩
      _ ≤ ∑ l ∈ K \ H, bareContacts G U l :=
        sum_le_sum_of_subset_of_nonneg hKeptSub (fun _ _ _ => Nat.zero_le _)
      _ ≤ b := hRetained
  have hSplit := card_sdiff_add_card_inter W K
  omega

/-- Every pair of a saturated terminal must have an entrant outside a
zero-excess receiver that contains the center. These entrants are distinct. -/
theorem saturated_receiver_missing_ge_moves
    {I K H R : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G x l) (hx : x ∈ R ∩ H) (hxNew : x ∉ K \ I)
    (hGood : ∀ z ∈ K \ I, ∀ l ∉ H, G.Adj z l → Bare G z l)
    (hInd : G.IsIndepSet R)
    (hZero : (∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2)) = 0) :
    m ≤ ((K \ I) \ R).card := by
  classical
  obtain ⟨hKeep, hDiscard, hAllHigh⟩ := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  obtain ⟨pair, hPair, hUnique⟩ := ordinary_saturated_terminal_pairing hChain hGain
  have hMissing (l : ↥(I \ K)) : ∃ z ∈ pair l, z ∉ R := by
    by_contra hNone
    push Not at hNone
    obtain ⟨hCard, hNew, hAdj⟩ := hPair l l.property
    have hl := mem_sdiff.mp l.property
    have hLow : l.val ∉ H := fun he => hl.2 (hKeep (mem_inter.mpr ⟨hl.1, he⟩))
    apply zero_omitted_low_excess_excludes_three_mask_contacts (T := insert x (pair l)) hInd hZero hLow
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · exact mem_inter.mpr ⟨hNone z hz, hAllHigh (hNew hz)⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_bareHighMask.mpr ⟨(mem_inter.mp hx).2, compulsory_budget_bare_reverse (hOld l hl.1)⟩
      · exact mem_bareHighMask.mpr ⟨hAllHigh (hNew hz),
          compulsory_budget_bare_reverse (hGood z (hNew hz) l hLow (hAdj z hz))⟩
    · rw [card_insert_of_notMem (fun hz => hxNew (hNew hz)), hCard]
  choose miss hMissPair hMissR using hMissing
  have hMissNew (l : ↥(I \ K)) : miss l ∈ K \ I := (hPair l l.property).2.1 (hMissPair l)
  have hInj : Function.Injective miss := by
    intro a b hab
    apply Subtype.ext
    exact (hUnique (miss a) (hMissNew a)).unique
      ⟨a.property, hMissPair a⟩ ⟨b.property, hab.symm ▸ hMissPair b⟩
  have hSubset : (I \ K).attach.image miss ⊆ (K \ I) \ R := by
    intro z hz
    obtain ⟨l, _, rfl⟩ := mem_image.mp hz
    exact mem_sdiff.mpr ⟨hMissNew l, hMissR l⟩
  calc
    m = ((I \ K).attach.image miss).card := by
      rw [card_image_of_injective _ hInj, card_attach, hDiscard]
    _ ≤ _ := card_le_card hSubset

/-- A two-swap terminal has two disjoint replacement pairs. Its center
cannot belong to a zero-excess receiver that misses at most one entrant. -/
theorem saturated_two_swap_receiver_must_miss_two
    {I K H R : Finset (Fin n)} {x y : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ l ∈ I, Bare G x l) (hx : x ∈ R ∩ H) (hxNew : x ∉ K \ I)
    (hMiss : ∀ z ∈ K \ I, z ∉ R → z = y)
    (hGood : ∀ z ∈ K \ I, ∀ l ∉ H, G.Adj z l → Bare G z l)
    (hInd : G.IsIndepSet R)
    (hZero : (∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2)) = 0) : False := by
  have hCount := saturated_receiver_missing_ge_moves hChain hGain hOld hx hxNew hGood hInd hZero
  have hCap : ((K \ I) \ R).card ≤ 1 := by
    calc
      _ ≤ ({y} : Finset (Fin n)).card := card_le_card fun z hz =>
        mem_singleton.mpr (hMiss z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
      _ = 1 := card_singleton _
  omega

end Erdos151.Order67
