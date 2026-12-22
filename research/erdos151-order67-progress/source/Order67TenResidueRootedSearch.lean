import Order67ResidualRootWidths

/-! Check a leaf predicate at every completion of a prescribed rooted cut. -/

namespace Erdos151.Order67.TenResidueRooted

private def packedPair (neighbors : Array Nat) (common touching : Nat)
    (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then residualRootPackedLookup common (m &&& other)
  else residualRootPackedLookup touching (m ||| other)

private theorem packedPair_eq {s : Nat} {outside neighbors : Array Nat} {common touching i j m other : Nat}
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (hm : m < 2^s) (ho : other < 2^s) :
    packedPair neighbors common touching i j m other = residualRootPairCheck s outside neighbors i j m other := by
  have hc := (tables ⟨m &&& other, Nat.and_lt_two_pow m ho⟩).1
  have ht := (tables ⟨m ||| other, Nat.or_lt_two_pow hm ho⟩).2
  simpa [packedPair, residualRootPairCheck] using
    congrArg₂ (fun a b => if residualRootAdj neighbors i j then a else b) hc ht

private def checkCompletions (pair : Nat → Nat → Nat → Nat → Bool) (leaf : (Nat → Nat) → Bool) :
    Nat → List (Nat × List Nat) → (Nat → Nat) → Bool
  | _, [], fixed => leaf fixed
  | 0, _ :: _, _ => false
  | fuel + 1, (i, domain) :: rest, fixed =>
    domain.all fun m =>
      let next := rest.map fun (j, opts) => (j, opts.filter fun other => pair i j m other)
      checkCompletions pair leaf fuel next (Function.update fixed i m)

private theorem checkCompletions_sound (d : Nat) (pair : Nat → Nat → Nat → Nat → Bool)
    (leaf : (Nat → Nat) → Bool) (actual : Nat → Nat)
    (leafExt : ∀ a b : Nat → Nat, (∀ i < d, a i = b i) → leaf a = leaf b) :
    ∀ (fuel : Nat) (domains : List (Nat × List Nat)) (fixed : Nat → Nat),
      domains.length ≤ fuel →
      (domains.map Prod.fst).Nodup →
      (∀ row ∈ domains, actual row.1 ∈ row.2) →
      (∀ i ∈ domains.map Prod.fst, ∀ j ∈ domains.map Prod.fst, i ≠ j → pair i j (actual i) (actual j) = true) →
      (∀ i < d, i ∉ domains.map Prod.fst → fixed i = actual i) →
      checkCompletions pair leaf fuel domains fixed = true → leaf actual = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro domains fixed hLength _ _ _ hFixed hCheck
    have hEmpty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hLength)
    subst domains
    rw [← leafExt fixed actual (fun i hi => hFixed i hi (by simp))]
    exact hCheck
  | succ fuel ih =>
    intro domains fixed hLength hDistinct hDomain hPair hFixed hCheck
    cases domains with
    | nil =>
      rw [checkCompletions] at hCheck
      rw [← leafExt fixed actual (fun i hi => hFixed i hi (by simp))]
      exact hCheck
    | cons row rest =>
      obtain ⟨i, opts⟩ := row
      let next := rest.map fun (j, options) => (j, options.filter fun other => pair i j (actual i) other)
      have hIndices : next.map Prod.fst = rest.map Prod.fst := by
        simp [next, List.map_map, Function.comp_def]
      have hNe : i ∉ rest.map Prod.fst := (List.nodup_cons.mp hDistinct).1
      have hCurrent := hDomain (i, opts) (by simp)
      rw [checkCompletions] at hCheck
      have hNext : checkCompletions pair leaf fuel next (Function.update fixed i (actual i)) = true :=
        List.all_eq_true.mp hCheck _ hCurrent
      apply ih next (Function.update fixed i (actual i)) _ _ _ _ _ hNext
      · simpa [next] using hLength
      · rw [hIndices]
        exact (List.nodup_cons.mp hDistinct).2
      · intro row hr
        obtain ⟨⟨j, options⟩, hj, rfl⟩ := List.mem_map.mp hr
        have hj' : j ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(j, options), hj, rfl⟩
        exact List.mem_filter.mpr ⟨hDomain (j, options) (by simp [hj]),
          hPair i (by simp) j (by simp [hj']) (fun he => hNe (he.symm ▸ hj'))⟩
      · rw [hIndices]
        exact fun j hj k hk hne => hPair j (by simp [hj]) k (by simp [hk]) hne
      · rw [hIndices]
        intro j hj hNot
        by_cases he : j = i
        · subst j
          simp
        · rw [Function.update_of_ne he]
          exact hFixed j hj (by simp [he, hNot])

private def domainsAtWidths (s d : Nat) (outside neighbors : Array Nat)
    (widths : List Nat) : List (Nat × List Nat) :=
  (List.range d).map fun i =>
    (i, (List.range (2^s)).filter fun m =>
      residualRootMaskCard s m == widths[i]?.getD 0 && residualRootRowCheck s d outside neighbors i m)

private theorem checkCompletions_mono (pair : Nat → Nat → Nat → Nat → Bool)
    {leaf₀ leaf₁ : (Nat → Nat) → Bool}
    (hLeaf : ∀ masks, leaf₀ masks = true → leaf₁ masks = true) (fuel : Nat)
    (domains : List (Nat × List Nat)) (fixed : Nat → Nat)
    (h : checkCompletions pair leaf₀ fuel domains fixed = true) :
    checkCompletions pair leaf₁ fuel domains fixed = true := by
  induction fuel generalizing domains fixed with
  | zero =>
    cases domains with
    | nil => exact hLeaf fixed h
    | cons row rest => simp [checkCompletions] at h
  | succ fuel ih =>
    cases domains with
    | nil => exact hLeaf fixed h
    | cons row rest =>
      obtain ⟨i, opts⟩ := row
      simp only [checkCompletions, List.all_eq_true] at h ⊢
      exact fun m hm => ih _ _ (h m hm)

/-- Verify a Boolean conclusion at every cut with the given row widths. -/
def checkWidth (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (leaf : (Nat → Nat) → Bool) (widths : List Nat) : Bool :=
  checkCompletions (packedPair neighbors common touching) leaf d
    (domainsAtWidths s d outside neighbors widths) (fun _ => 0)

theorem checkWidth_mono (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths : List Nat) {leaf₀ leaf₁ : (Nat → Nat) → Bool}
    (hLeaf : ∀ masks, leaf₀ masks = true → leaf₁ masks = true)
    (h : checkWidth s d outside neighbors common touching leaf₀ widths = true) :
    checkWidth s d outside neighbors common touching leaf₁ widths = true :=
  checkCompletions_mono (packedPair neighbors common touching) hLeaf d _ _ h

theorem checkWidth_sound {s d : Nat} {outside neighbors : Array Nat} {budget common touching : Nat}
    {actual : Nat → Nat} {leaf : (Nat → Nat) → Bool}
    (model : ResidualRootCutModel s d outside neighbors budget actual)
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (leafExt : ∀ a b : Nat → Nat, (∀ i < d, a i = b i) → leaf a = leaf b)
    (checked : checkWidth s d outside neighbors common touching leaf
      ((List.range d).map fun i => residualRootMaskCard s (actual i)) = true) : leaf actual = true := by
  let widths := (List.range d).map fun i => residualRootMaskCard s (actual i)
  let domains := domainsAtWidths s d outside neighbors widths
  have hIndices : domains.map Prod.fst = List.range d := by
    simp [domains, domainsAtWidths, List.map_map, Function.comp_def]
  apply checkCompletions_sound d (packedPair neighbors common touching) leaf actual leafExt d domains (fun _ => 0)
  · simp [domains, domainsAtWidths]
  · simpa only [hIndices] using List.nodup_range
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hId := List.mem_range.mp hi
    simp [List.mem_range, model.maskBound i hId, widths, List.getElem?_range hId, model.rowsOK i hId]
  · rw [hIndices]
    intro i hi j hj hne
    have hId := List.mem_range.mp hi
    have hJd := List.mem_range.mp hj
    rw [packedPair_eq tables (model.maskBound i hId) (model.maskBound j hJd)]
    exact model.pairsOK i j hId hJd hne
  · rw [hIndices]
    exact fun i hi ho => False.elim (ho (List.mem_range.mpr hi))
  · exact checked

def exactWidths (s d : Nat) (neighbors : Array Nat) (budget : Nat) : List (List Nat) :=
  (residualRootWidthCandidates s d neighbors budget).filter fun widths => widths.sum == budget

theorem checkWidths_sound {s d : Nat} {outside neighbors : Array Nat} {budget common touching : Nat}
    {actual : Nat → Nat} {leaf : (Nat → Nat) → Bool}
    (model : ResidualRootCutModel s d outside neighbors budget actual)
    (pairWidth : ResidualRootPairWidthBound s d neighbors actual)
    (exactCost : ((List.range d).map fun i => residualRootMaskCard s (actual i)).sum = budget)
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (leafExt : ∀ a b : Nat → Nat, (∀ i < d, a i = b i) → leaf a = leaf b)
    (checked : ∀ widths ∈ exactWidths s d neighbors budget,
      checkWidth s d outside neighbors common touching leaf widths = true) : leaf actual = true :=
  checkWidth_sound model tables leafExt (checked _ (List.mem_filter.mpr
    ⟨residual_root_model_widths_mem model pairWidth, by simp [exactCost]⟩))

end Erdos151.Order67.TenResidueRooted
