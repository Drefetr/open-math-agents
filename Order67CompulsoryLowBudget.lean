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

/-- A two-swap terminal has two disjoint replacement pairs. A zero-excess
receiver containing its center must miss an entrant from each pair. -/
theorem saturated_two_swap_receiver_must_miss_two
    {I K H R : Finset (Fin n)} {x y : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ l ∈ I, Bare G x l) (hx : x ∈ R ∩ H) (hxNew : x ∉ K \ I)
    (hMiss : ∀ z ∈ K \ I, z ∉ R → z = y)
    (hGood : ∀ z ∈ K \ I, ∀ l ∉ H, G.Adj z l → Bare G z l)
    (hInd : G.IsIndepSet R)
    (hZero : (∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2)) = 0) : False := by
  classical
  obtain ⟨a, b, haH, hbH, hab, hDiscard, P, Q, hpCard, hqCard, hDisjoint, hNew, hpAdj, hqAdj⟩ :=
    ordinary_saturated_two_swap_pairs hChain hGain
  have hAllHigh := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).2.2
  have hPairImpossible {l : Fin n} {W : Finset (Fin n)} (hl : l ∈ I) (hlH : l ∉ H)
      (hW : W ⊆ K \ I) (hCard : W.card = 2) (hAdj : ∀ z ∈ W, G.Adj z l)
      (hSelected : W ⊆ R) : False := by
    apply zero_omitted_low_excess_excludes_three_mask_contacts (T := insert x W) hInd hZero hlH
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · exact mem_inter.mpr ⟨hSelected hz, hAllHigh (hW hz)⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_bareHighMask.mpr ⟨(mem_inter.mp hx).2, compulsory_budget_bare_reverse (hOld l hl)⟩
      · exact mem_bareHighMask.mpr ⟨hAllHigh (hW hz),
          compulsory_budget_bare_reverse (hGood z (hW hz) l hlH (hAdj z hz))⟩
    · rw [card_insert_of_notMem (fun hz => hxNew (hW hz)), hCard]
  have hpSub : P ⊆ K \ I := hNew ▸ subset_union_left
  have hqSub : Q ⊆ K \ I := hNew ▸ subset_union_right
  have haI : a ∈ I := (mem_sdiff.mp (show a ∈ I \ K by simp [hDiscard])).1
  have hbI : b ∈ I := (mem_sdiff.mp (show b ∈ I \ K by simp [hDiscard])).1
  by_cases hyP : y ∈ P
  · apply hPairImpossible hbI hbH hqSub hqCard hqAdj
    intro z hz
    by_contra hzR
    have hzY := hMiss z (hqSub hz) hzR
    exact disjoint_left.mp hDisjoint hyP (hzY ▸ hz)
  · apply hPairImpossible haI haH hpSub hpCard hpAdj
    intro z hz
    by_contra hzR
    have hzY := hMiss z (hpSub hz) hzR
    exact hyP (hzY ▸ hz)

end Erdos151.Order67
