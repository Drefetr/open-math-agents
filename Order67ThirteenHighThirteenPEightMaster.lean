import Order67ThirteenHighThirteenPEight

/-!
# The master low-contact count at eight `(10,8)` highs

For a maximum thirteen-set `I` with six selected highs, let

* `F` be the exclusive lows of `P = (10,8)`,
* `F0` the exclusive lows belonging to omitted members of `P`,
* `e` the selected exclusive lows,
* `d` the total low bare degree of the selected highs, and
* `E` the total excess of the outsiders over two bare contacts.

Splitting the `d` low contacts of the selected highs into exclusive and
non-exclusive lows gives

  `F + F0 + d <= 94 + 2 * e + E`.

The non-exclusive contacts number `d - (F - F0)` and land on the `47 - F + e`
non-exclusive low outsiders, which carry at most two contacts each plus the
total excess `E`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

/-- The total excess of outsiders over two bare contacts to `I`. -/
noncomputable def outsiderExcess (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) : ℕ :=
  ∑ j ∈ univ \ I, (bareContacts G I j - 2)

private theorem bare_symm_master {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- A member of `exclusiveLows p` has exactly one bare contact from `I ∩ H` when
`p` is selected, and none when `p` is omitted. -/
theorem exclusiveLows_contacts
    (_hI : G.IsIndepSet I) (_hH : H.card = 13)
    {p : Fin 67} (hpP : p ∈ eightTenHighs G H)
    {x : Fin 67} (hx : x ∈ exclusiveLows G H p) :
    bareContacts G (I ∩ H) x = if p ∈ I then 1 else 0 := by
  classical
  have hpH : p ∈ H := (mem_filter.mp hpP).1
  obtain ⟨-, hpx, huniq⟩ := mem_filter.mp hx
  by_cases hpI : p ∈ I
  · rw [if_pos hpI]
    have hfilter : (I ∩ H).filter (Bare G x) = {p} := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyIH, hyx⟩ := mem_filter.mp hy
        have hyH : y ∈ H := (mem_inter.mp hyIH).2
        exact mem_singleton.mpr (huniq y hyH (bare_symm_master hyx))
      · intro hy
        rw [mem_singleton] at hy
        subst hy
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hpI, hpH⟩, bare_symm_master hpx⟩
    change ((I ∩ H).filter (Bare G x)).card = 1
    rw [hfilter]
    simp
  · rw [if_neg hpI]
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyIH, hyx⟩ := mem_filter.mp hy
    have hyH : y ∈ H := (mem_inter.mp hyIH).2
    exact hpI ((huniq y hyH (bare_symm_master hyx)) ▸ (mem_inter.mp hyIH).1)

open Classical in
/-- The master contact inequality. -/
theorem P_eight_master
    (hH : H.card = 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hWidth : (I ∩ H).card = 6)
    (hF47 : (exclusiveLowSet G H (eightTenHighs G H)).card ≤ 47) :
    (exclusiveLowSet G H (eightTenHighs G H)).card +
      (∑ p ∈ (eightTenHighs G H) \ I, (exclusiveLows G H p).card) +
      (∑ v ∈ I ∩ H, spokes G H v) ≤
        94 + 2 * ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card +
          outsiderExcess G I := by
  classical
  let P := eightTenHighs G H
  let Exc := exclusiveLowSet G H P
  let L := lows H
  let Rest := L \ Exc
  let R2 := Rest \ I
  let f : Fin 67 → ℕ := fun x => bareContacts G (I ∩ H) x
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFlem : Exc.card ≤ 47 := hF47
  have hExclows : Exc ⊆ L := exclusiveLowSet_subset_lows
  have hHlows : L.card = 54 := by
    have : L = univ \ H := rfl
    rw [this, card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin, hH]
  have hExceq : Exc = P.biUnion (fun p => exclusiveLows G H p) :=
    exclusiveLowSet_eq_biUnion hPsubH
  have hdisj : (P : Set (Fin 67)).PairwiseDisjoint (fun p => exclusiveLows G H p) := by
    intro a ha b hb hne
    exact exclusiveLows_disjoint hne (hPsubH ha) (hPsubH hb)
  -- `d` as a sum over the lows
  have hd : (∑ v ∈ I ∩ H, spokes G H v) = ∑ x ∈ L, f x := by
    have hsp : (∑ v ∈ I ∩ H, spokes G H v) =
        ∑ v ∈ I ∩ H, bareContacts G L v := rfl
    rw [hsp]
    exact sum_bareContacts_comm (I ∩ H) L
  -- the exclusive part of `d`
  have hA : (∑ x ∈ Exc, f x) =
      Exc.card - ∑ p ∈ P \ I, (exclusiveLows G H p).card := by
    rw [hExceq, sum_biUnion hdisj]
    have hstep : ∀ p ∈ P, (∑ x ∈ exclusiveLows G H p, f x) =
        if p ∈ I then (exclusiveLows G H p).card else 0 := by
      intro p hp
      by_cases hpI : p ∈ I
      · rw [if_pos hpI]
        rw [sum_congr rfl (fun x hx => exclusiveLows_contacts hI hH hp hx)]
        rw [sum_const, smul_eq_mul, if_pos hpI, mul_one]
      · rw [if_neg hpI]
        rw [sum_congr rfl (fun x hx => exclusiveLows_contacts hI hH hp hx)]
        simp [hpI]
    rw [sum_congr rfl hstep, ← Finset.sum_filter]
    have hPF : P.filter (fun p => p ∈ I) = P ∩ I := by
      ext x
      simp only [mem_filter, mem_inter]
    rw [hPF]
    have hFsum : (P.biUnion (fun p => exclusiveLows G H p)).card =
        ∑ p ∈ P, (exclusiveLows G H p).card := card_biUnion hdisj
    have hsplit := Finset.sum_sdiff (f := fun p => (exclusiveLows G H p).card)
      (show P ∩ I ⊆ P from inter_subset_left)
    have hdiff : P \ (P ∩ I) = P \ I := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hdiff] at hsplit
    omega
  -- the selected exclusive lows are `e`
  have hExcCard : Exc.card = ∑ p ∈ P, (exclusiveLows G H p).card := by
    rw [hExceq, card_biUnion hdisj]
  -- the non-exclusive low outsiders
  have hR2eq : R2 = (L \ I) \ Exc := by
    ext x
    simp only [R2, Rest, mem_sdiff]
    tauto
  have hLIncard : (L \ I).card = 47 := by
    have hpart := card_sdiff_add_card_inter L I
    have hLI : (L ∩ I).card = 7 := by
      have heq : L ∩ I = I \ H := by
        ext x
        simp only [L, lows, mem_inter, mem_sdiff, mem_univ]
        tauto
      rw [heq]
      have := card_sdiff_add_card_inter I H
      omega
    rw [hLI, hHlows] at hpart
    omega
  have hR2card : R2.card = 47 - Exc.card + (Exc ∩ I).card := by
    have hee : (Exc ∩ I).card ≤ Exc.card := card_le_card (inter_subset_left : Exc ∩ I ⊆ Exc)
    rw [hR2eq]
    have hcard := card_sdiff_add_card_inter (L \ I) Exc
    have hinter : (L \ I) ∩ Exc = Exc \ I := by
      ext x
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨hxL, hxI⟩, hxE⟩
        exact ⟨hxE, hxI⟩
      · rintro ⟨hxE, hxI⟩
        exact ⟨⟨hExclows hxE, hxI⟩, hxE⟩
    rw [hinter] at hcard
    have hExcIcard : (Exc \ I).card = Exc.card - (Exc ∩ I).card := by
      have := card_sdiff_add_card_inter Exc I
      omega
    rw [hExcIcard, hLIncard] at hcard
    omega
  -- the non-exclusive contacts are bounded by two per outsider plus excess
  have hR2sub : R2 ⊆ univ \ I := by
    intro x hx
    have hxR : x ∈ Rest := (mem_sdiff.mp hx).1
    have hxL : x ∈ L := (mem_sdiff.mp hxR).1
    have hxI : x ∉ I := (mem_sdiff.mp hx).2
    exact mem_sdiff.mpr ⟨mem_univ x, hxI⟩
  have hB : (∑ x ∈ R2, f x) ≤ 2 * R2.card + outsiderExcess G I := by
    have hle : (∑ x ∈ R2, f x) ≤ ∑ x ∈ R2, bareContacts G I x := by
      apply sum_le_sum
      intro x hx
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
    have hpoint : ∀ x ∈ R2, bareContacts G I x ≤
        2 + (bareContacts G I x - 2) := by
      intro x hx
      omega
    have hsum := sum_le_sum hpoint
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
    have hexc : (∑ x ∈ R2, (bareContacts G I x - 2)) ≤ outsiderExcess G I := by
      exact sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G I x - 2)
        hR2sub (fun _ _ _ => Nat.zero_le _)
    omega
  -- selected non-exclusive lows contribute nothing
  have hRestIzero : (∑ x ∈ Rest ∩ I, f x) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hxRest, hxI⟩ := mem_inter.mp hx
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyIH, hyx⟩ := mem_filter.mp hy
    exact hI hxI (mem_inter.mp hyIH).1 hyx.1.ne hyx.1
  have hRestSplit : (∑ x ∈ Rest, f x) = ∑ x ∈ R2, f x := by
    have hsub : Rest ∩ I ⊆ Rest := inter_subset_left
    have hs := Finset.sum_sdiff (f := f) hsub
    have heq : Rest \ (Rest ∩ I) = R2 := by
      ext x
      simp only [R2, mem_sdiff, mem_inter]
      tauto
    rw [heq, hRestIzero, add_zero] at hs
    exact hs.symm
  have hLowSplit : (∑ x ∈ L, f x) = (∑ x ∈ Exc, f x) + (∑ x ∈ Rest, f x) := by
    have hRestdef : Rest = L \ Exc := rfl
    have hs := Finset.sum_sdiff (f := f) hExclows
    rw [hRestdef, ← hs, add_comm]
  have hdSplit : (∑ v ∈ I ∩ H, spokes G H v) = (∑ x ∈ Exc, f x) + ∑ x ∈ R2, f x := by
    rw [hd, hLowSplit, hRestSplit]
  have hF0le : (∑ p ∈ P \ I, (exclusiveLows G H p).card) ≤ Exc.card := by
    rw [hExcCard]
    have hsub : P \ I ⊆ P := sdiff_subset
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  change Exc.card + (∑ p ∈ P \ I, (exclusiveLows G H p).card) +
      (∑ v ∈ I ∩ H, spokes G H v) ≤ 94 + 2 * (Exc ∩ I).card + outsiderExcess G I
  have hFsum47 : (∑ p ∈ P, (exclusiveLows G H p).card) ≤ 47 := by
    rw [← hExcCard]
    exact hF47
  rw [hExcCard] at hR2card ⊢
  omega

#print axioms exclusiveLows_contacts
#print axioms P_eight_master

end Erdos151.Order67.ThirteenHighThirteen
