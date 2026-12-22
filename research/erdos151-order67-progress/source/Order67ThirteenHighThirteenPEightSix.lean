import Order67ThirteenHighThirteenPEightMaster

/-!
# Excluding six selected `(10,8)` highs

At `|P| = 8`, a maximum thirteen-set with six selected `P` highs has total bare
degree `95`.  Hence every outsider has at most two bare contacts to it and the
total excess `E` vanishes.  The master inequality then gives
`F + F₀ <= 94 - d = 46`, while `F >= 40` and `F₀ >= 8` for the two omitted
members of `P`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_six {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- For an independent set the degree sum equals the contact sum of the outside. -/
theorem sum_bareDegree_eq_sum_contacts
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    (∑ y ∈ I, bareDegree G y) = ∑ x ∈ univ \ I, bareContacts G I x := by
  classical
  have hDegree (y : Fin 67) (hy : y ∈ I) :
      bareDegree G y = ((univ \ I).bipartiteAbove (Bare G) y).card := by
    change (univ.filter (Bare G y)).card = _
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_bipartiteAbove]
    constructor
    · rintro hbare
      exact ⟨mem_sdiff.mpr ⟨mem_univ x, fun hxI => hI hy hxI hbare.1.ne hbare.1⟩, hbare⟩
    · rintro ⟨-, hbare⟩
      exact hbare
  calc
    (∑ y ∈ I, bareDegree G y)
        = ∑ y ∈ I, ((univ \ I).bipartiteAbove (Bare G) y).card := sum_congr rfl hDegree
    _ = ∑ x ∈ univ \ I, (I.bipartiteBelow (Bare G) x).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
    _ = ∑ x ∈ univ \ I, bareContacts G I x := by
          apply sum_congr rfl
          intro x _
          change (I.bipartiteBelow (Bare G) x).card = (I.filter (Bare G x)).card
          congr 1
          ext a
          simp only [mem_bipartiteBelow, mem_filter]
          exact and_congr_right (fun _ => ⟨bare_symm_six, bare_symm_six⟩)

open Classical in
/-- In a maximum set that selects all six highs from `P`, the total bare degree is
exactly `95`, so the outsider excess vanishes. -/
theorem i_six_E_zero
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi6 : (I ∩ eightTenHighs G H).card = 6) :
    outsiderExcess G I = 0 := by
  classical
  let P := eightTenHighs G H
  let U := univ \ I
  let g : Fin 67 → ℕ := fun x => bareContacts G I x
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hw : (I ∩ H).card = 6 := P_eight_width_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13
  have hIH : I ∩ H = I ∩ P := by
    have hi6' : (I ∩ P).card = 6 := hi6
    apply Subset.antisymm
    · intro x hx
      have hxH := (mem_inter.mp hx).2
      have hxI := (mem_inter.mp hx).1
      by_contra hxNot
      have hsub : I ∩ P ⊆ I ∩ H := inter_subset_inter_left hPsubH
      have hle := card_le_card hsub
      have hlt : (I ∩ P).card < (I ∩ H).card := by
        apply Finset.card_lt_card
        refine ⟨hsub, ?_⟩
        intro hcontra
        exact hxNot (hcontra hx)
      omega
    · exact inter_subset_inter_left hPsubH
  -- upper bound for the total bare degree
  have hBle : (∑ y ∈ I, bareDegree G y) ≤ 95 := by
    have hsplit := Finset.sum_sdiff (f := fun y => bareDegree G y)
      (show I ∩ H ⊆ I from inter_subset_left)
    have hhigh : (∑ y ∈ I ∩ H, bareDegree G y) = 60 := by
      rw [hIH]
      have hEach : ∀ y ∈ I ∩ P, bareDegree G y = 10 := by
        intro y hy
        exact (mem_filter.mp (mem_inter.mp hy).2).2.2
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi6]
    have hLI : (I \ H).card = 7 := by
      have := card_sdiff_add_card_inter I H
      omega
    have hlow : (∑ y ∈ I \ H, bareDegree G y) ≤ 35 := by
      have hEach : ∀ y ∈ I \ H, bareDegree G y ≤ 5 :=
        fun y hy => hLow y (mem_sdiff.mp hy).2
      have hsum := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, hLI] at hsum
      exact hsum
    rw [hhigh] at hsplit
    have hdiff : I \ (I ∩ H) = I \ H := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hdiff] at hsplit
    have htotal : (∑ y ∈ I, bareDegree G y) =
        (∑ y ∈ I \ H, bareDegree G y) + 60 := by
      rw [← hsplit]
    omega
  have hsum := sum_bareDegree_eq_sum_contacts (G := G) (I := I) hI
  have hB95 : (∑ y ∈ I, bareDegree G y) = 95 := by
    have hge := thirteen_thirteen_bare_sum_ge hG hNo14 hI hI13
    omega
  have hB_g : (∑ x ∈ U, g x) = 95 := by
    rw [← hsum]
    exact hB95
  have hUcard : U.card = 54 := by
    have : U = univ \ I := rfl
    rw [this, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hI13]
  let a := (U.filter (fun x => g x = 1)).card
  have ha13 : a ≤ 13 := by
    have h := thirteen_thirteen_one_contact_card_le hNo14 hI hI13
    have haEq : a = ((univ \ I).filter (fun x => (I.filter (Bare G x)).card = 1)).card := rfl
    rw [haEq]
    exact h
  have hpos : ∀ x ∈ U, 1 ≤ g x := by
    intro x hx
    obtain ⟨y, hyI, hyB⟩ := bare_contact_of_independent_thirteen hNo14 hI hI13 (mem_sdiff.mp hx).2
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hyI, bare_symm_six hyB⟩⟩
  -- every outsider has at most two contacts
  have hle2 : ∀ x ∈ U, g x ≤ 2 := by
    intro x hx
    by_contra hx2
    have hx3 : 3 ≤ g x := by omega
    have hunion := Finset.sum_erase_add (s := U) (f := g) hx
    -- the ones in `U.erase x` are exactly the ones in `U`
    have hfilterErase : (U.erase x).filter (fun y => g y = 1) = U.filter (fun y => g y = 1) := by
      ext y
      constructor
      · intro hy
        exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
      · intro hy
        have hyU := (mem_filter.mp hy).1
        have hy1 := (mem_filter.mp hy).2
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hyU⟩, hy1⟩
        intro hyx
        exact (by omega : g x ≠ 1) (hyx ▸ hy1)
    have hEraseCard : (U.erase x).card = 53 := by
      rw [card_erase_of_mem hx, hUcard]
    -- split the erased part into ones and non-ones
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := U.erase x)
      (p := fun y => g y = 1) (f := g)
    have hones : (∑ y ∈ (U.erase x).filter (fun y => g y = 1), g y) = a := by
      have hc : ((U.erase x).filter (fun y => g y = 1)).card = a := by rw [hfilterErase]
      rw [show (∑ y ∈ (U.erase x).filter (fun y => g y = 1), g y) =
        ∑ _y ∈ (U.erase x).filter (fun y => g y = 1), (1 : ℕ) from
        sum_congr rfl fun y hy => (mem_filter.mp hy).2]
      simp [hc]
    have hnonOne : 2 * ((U.erase x).filter (fun y => ¬ g y = 1)).card ≤
        ∑ y ∈ (U.erase x).filter (fun y => ¬ g y = 1), g y := by
      have hEach : ∀ y ∈ (U.erase x).filter (fun y => ¬ g y = 1), 2 ≤ g y := by
        intro y hy
        have hyU := (mem_erase.mp (mem_filter.mp hy).1).2
        have hne := (mem_filter.mp hy).2
        have := hpos y hyU
        omega
      have hsum := sum_le_sum hEach
      rw [sum_const, smul_eq_mul] at hsum
      omega
    have hnonCard : ((U.erase x).filter (fun y => ¬ g y = 1)).card = 53 - a := by
      have hPart := card_filter_add_card_filter_not (s := U.erase x) (p := fun y => g y = 1)
      have hc : ((U.erase x).filter (fun y => g y = 1)).card = a := by rw [hfilterErase]
      rw [hc, hEraseCard] at hPart
      omega
    -- combine
    have hcEq : (∑ y ∈ U.erase x, g y) =
        a + ∑ y ∈ (U.erase x).filter (fun y => ¬ g y = 1), g y := by
      rw [← hsplit, hones]
    have hnonLower : 106 - 2 * a ≤
        ∑ y ∈ (U.erase x).filter (fun y => ¬ g y = 1), g y := by
      have := hnonOne
      rw [hnonCard] at this
      omega
    have htot := hunion
    rw [hB_g] at htot
    omega
  -- total excess vanishes
  change (∑ x ∈ U, (g x - 2)) = 0
  apply sum_eq_zero
  intro x hx
  have := hle2 x hx
  omega

#print axioms sum_bareDegree_eq_sum_contacts
#print axioms i_six_E_zero

open Classical in
/-- A `P` high has eight low bare spokes. -/
theorem P_spokes_eq_eight {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    spokes G H u = 8 :=
  (mem_filter.mp hu).2.1

open Classical in
/-- With six selected `P` highs, the selected high spokes total `48`. -/
theorem i_six_d
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi6 : (I ∩ eightTenHighs G H).card = 6) :
    (∑ v ∈ I ∩ H, spokes G H v) = 48 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hw : (I ∩ H).card = 6 := P_eight_width_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13
  have hIH : I ∩ H = I ∩ P := by
    have hi6' : (I ∩ P).card = 6 := hi6
    apply Subset.antisymm
    · intro x hx
      by_contra hxNot
      have hsub : I ∩ P ⊆ I ∩ H := inter_subset_inter_left hPsubH
      have hle := card_le_card hsub
      have hlt : (I ∩ P).card < (I ∩ H).card := by
        apply Finset.card_lt_card
        refine ⟨hsub, ?_⟩
        intro hcontra
        exact hxNot (hcontra hx)
      omega
    · exact inter_subset_inter_left hPsubH
  rw [hIH]
  have hEach : ∀ v ∈ I ∩ P, spokes G H v = 8 := by
    intro v hv
    exact P_spokes_eq_eight (mem_inter.mp hv).2
  rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi6]

open Classical in
/-- With six selected `P` highs, the two omitted members contribute at least
`8` exclusive lows. -/
theorem i_six_F0_ge
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)}
    (hi6 : (I ∩ eightTenHighs G H).card = 6) :
    8 ≤ ∑ p ∈ (eightTenHighs G H) \ I, (exclusiveLows G H p).card := by
  classical
  let P := eightTenHighs G H
  have hOcard : (P \ I).card = 2 := by
    have hp8' : P.card = 8 := hp8
    have hPeq : P \ I = P \ (I ∩ P) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hPeq, card_sdiff_of_subset (show I ∩ P ⊆ P from inter_subset_right)]
    have : (I ∩ P).card = 6 := hi6
    omega
  have hEach : ∀ p ∈ P \ I, 4 ≤ (exclusiveLows G H p).card := by
    intro p hp
    obtain ⟨I', T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le
      (mem_sdiff.mp hp).1
    exact (Nat.le_add_right 4 (spokeDeficit G H I')).trans T.exclusiveCount
  have hsum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hOcard] at hsum
  omega

#print axioms P_spokes_eq_eight
#print axioms i_six_d
#print axioms i_six_F0_ge

end Erdos151.Order67.ThirteenHighThirteen
