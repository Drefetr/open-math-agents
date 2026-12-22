import Order67ThirteenHighThirteenPEightSix

/-!
# Contact-splitting identities on the `P` family

For `P = (10,8)` and a maximum set `I`, the high bare neighbours of `p ∈ P` split
into the selected part `S = I ∩ P` and the omitted part `P \ I`.  Since `S` is
independent, a selected `p` has all of its `P`-neighbours in `P \ I`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_omitted {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- The outgoing high count of a `P` high is `2` minus its internal `P`-contacts. -/
theorem P_out_eq_two_sub
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    bareContacts G (H \ eightTenHighs G H) u =
      2 - bareContacts G (eightTenHighs G H) u := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hHunion : P ∪ (H \ P) = H := by
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hxP | ⟨hxH, -⟩)
      · exact hPsubH hxP
      · exact hxH
    · intro hxH
      by_cases hxP : x ∈ P
      · exact Or.inl hxP
      · exact Or.inr ⟨hxH, hxP⟩
  have hdisj : Disjoint P (H \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxH
    exact (mem_sdiff.mp hxH).2 hxP
  have hun := bareContacts_union_disjoint (G := G) hdisj u
  rw [hHunion] at hun
  have h2 := P_high_contacts_eq_two (G := G) (H := H) (u := u) hu
  change bareContacts G (H \ P) u = 2 - bareContacts G P u
  omega

open Classical in
/-- The `P`-contacts split into the selected and omitted parts. -/
theorem P_contacts_split (I : Finset (Fin 67)) (u : Fin 67) :
    bareContacts G (eightTenHighs G H) u =
      bareContacts G (I ∩ eightTenHighs G H) u +
        bareContacts G (eightTenHighs G H \ I) u := by
  classical
  let P := eightTenHighs G H
  have hunion : P = (I ∩ P) ∪ (P \ I) := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisj : Disjoint (I ∩ P) (P \ I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).1
  have hun := bareContacts_union_disjoint (G := G) hdisj u
  rw [← hunion] at hun
  change bareContacts G P u = bareContacts G (I ∩ P) u + bareContacts G (P \ I) u
  exact hun

open Classical in
/-- A selected `P` high has all of its `P`-neighbours among the omitted ones. -/
theorem S_contacts_eq_omitted
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ I ∩ eightTenHighs G H) :
    bareContacts G (eightTenHighs G H) u =
      bareContacts G (eightTenHighs G H \ I) u := by
  classical
  have hsplit := P_contacts_split (G := G) (H := H) I u
  have hzero : bareContacts G (I ∩ eightTenHighs G H) u = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvS, hvu⟩ := mem_filter.mp hv
    exact hI (mem_inter.mp hu).1 (mem_inter.mp hvS).1 hvu.1.ne hvu.1
  omega

#print axioms P_out_eq_two_sub
#print axioms P_contacts_split
#print axioms S_contacts_eq_omitted

open Classical in
/-- A vertex of a two-element set has a single bare contact exactly when it is
bare-adjacent to the other member. -/
theorem bareContacts_pair_left {a b : Fin 67} (_hab : a ≠ b) :
    bareContacts G ({a, b} : Finset (Fin 67)) a = if Bare G a b then 1 else 0 := by
  classical
  change (({a, b} : Finset (Fin 67)).filter (Bare G a)).card = if Bare G a b then 1 else 0
  have haa : ¬ Bare G a a := fun h => h.1.ne rfl
  rw [show ({a, b} : Finset (Fin 67)) = insert a {b} from rfl, Finset.filter_insert,
    if_neg haa, Finset.filter_singleton]
  by_cases h : Bare G a b <;> simp [h]

open Classical in
/-- Symmetric form of `bareContacts_pair_left`. -/
theorem bareContacts_pair_right {a b : Fin 67} (hab : a ≠ b) :
    bareContacts G ({a, b} : Finset (Fin 67)) b = if Bare G b a then 1 else 0 := by
  classical
  have h := bareContacts_pair_left (G := G) (a := b) (b := a) hab.symm
  rwa [show ({b, a} : Finset (Fin 67)) = {a, b} from by
    ext x; simp only [mem_insert, mem_singleton]; tauto] at h

open Classical in
/-- The total internal bare contacts of a two-element set is even. -/
theorem sum_pair_contacts_even {a b : Fin 67} (hab : a ≠ b) :
    (∑ u ∈ ({a, b} : Finset (Fin 67)), bareContacts G ({a, b}) u) =
      2 * (if Bare G a b then 1 else 0) := by
  classical
  rw [Finset.sum_pair hab, bareContacts_pair_left (G := G) hab,
    bareContacts_pair_right (G := G) hab]
  by_cases h : Bare G a b
  · rw [if_pos h, if_pos (bare_symm_omitted h)]
  · rw [if_neg h, if_neg (fun hh => h (bare_symm_omitted hh))]

#print axioms bareContacts_pair_left
#print axioms bareContacts_pair_right
#print axioms sum_pair_contacts_even

open Classical in
/-- With eight members of `P` and six selected, each omitted member of `P` has
exactly two selected `P`-neighbours. -/
theorem i_six_omitted_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hi6 : (I ∩ eightTenHighs G H).card = 6) :
    ∀ p ∈ (eightTenHighs G H) \ I,
      bareContacts G (I ∩ eightTenHighs G H) p = 2 := by
  classical
  let P := eightTenHighs G H
  let S := I ∩ P
  let O := P \ I
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hSsubP : S ⊆ P := inter_subset_right
  have hOsubP : O ⊆ P := sdiff_subset
  have hOsubH : O ⊆ H := hOsubP.trans hPsubH
  have hS6 : S.card = 6 := hi6
  have hp8' : P.card = 8 := hp8
  have hO2 : O.card = 2 := by
    have hi6' : (I ∩ P).card = 6 := hi6
    have hPeq : P \ I = P \ (I ∩ P) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [show O = P \ I from rfl, hPeq, card_sdiff_of_subset (show I ∩ P ⊆ P from inter_subset_right)]
    omega
  let cross := ∑ u ∈ S, bareContacts G O u
  let oo := ∑ u ∈ O, bareContacts G O u
  have hSpoint : ∀ u ∈ S, bareContacts G (H \ P) u = 2 - bareContacts G O u := by
    intro u hu
    have huP : u ∈ P := hSsubP hu
    have h1 := P_out_eq_two_sub (G := G) (H := H) (u := u) huP
    have h2 := S_contacts_eq_omitted (G := G) (H := H) (I := I) hI hu
    have h2' : bareContacts G P u = bareContacts G O u := h2
    have h1' : bareContacts G (H \ P) u = 2 - bareContacts G P u := h1
    omega
  have hSterm2 : ∀ u ∈ S, bareContacts G O u ≤ 2 := by
    intro u hu
    have huP : u ∈ P := hSsubP hu
    have hle : bareContacts G O u ≤ bareContacts G H u := by
      apply card_le_card
      intro x hx
      obtain ⟨hxO, hxu⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hOsubH hxO, hxu⟩
    have := P_high_contacts_eq_two (G := G) (H := H) (u := u) huP
    omega
  have hSout : (∑ u ∈ S, bareContacts G (H \ P) u) = 12 - cross := by
    rw [sum_congr rfl hSpoint]
    rw [Finset.sum_tsub_distrib (s := S) (f := fun _ => 2)
      (g := fun u => bareContacts G O u) hSterm2]
    rw [sum_const, smul_eq_mul, hS6]
  have hOpoint : ∀ u ∈ O, bareContacts G (H \ P) u = 2 - bareContacts G P u := by
    intro u hu
    exact P_out_eq_two_sub (G := G) (H := H) (u := u) (hOsubP hu)
  have hOterm2 : ∀ u ∈ O, bareContacts G P u ≤ 2 := by
    intro u hu
    have huP : u ∈ P := hOsubP hu
    have hle : bareContacts G P u ≤ bareContacts G H u := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨hPsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have := P_high_contacts_eq_two (G := G) (H := H) (u := u) huP
    omega
  have hOPsplit : ∀ u ∈ O, bareContacts G P u =
      bareContacts G S u + bareContacts G O u := by
    intro u hu
    have h := P_contacts_split (G := G) (H := H) I u
    have hS : I ∩ P = S := rfl
    have hO : P \ I = O := rfl
    rw [hS, hO] at h
    exact h
  have hOSsum : (∑ u ∈ O, bareContacts G S u) = cross := by
    have h := sum_bareContacts_comm (G := G) O S
    have h' : (∑ u ∈ O, bareContacts G S u) = ∑ v ∈ S, bareContacts G O v := h
    exact h'
  have hsumOP : (∑ u ∈ O, bareContacts G P u) = cross + oo := by
    rw [sum_congr rfl hOPsplit, sum_add_distrib, hOSsum]
  have hOout : (∑ u ∈ O, bareContacts G (H \ P) u) = 4 - (cross + oo) := by
    rw [sum_congr rfl hOpoint]
    rw [Finset.sum_tsub_distrib (s := O) (f := fun _ => 2)
      (g := fun u => bareContacts G P u) hOterm2]
    rw [sum_const, smul_eq_mul, hO2, hsumOP]
  have hPd : (∑ u ∈ P, bareContacts G (H \ P) u) =
      (∑ u ∈ S, bareContacts G (H \ P) u) + ∑ u ∈ O, bareContacts G (H \ P) u := by
    have := Finset.sum_sdiff (f := fun u => bareContacts G (H \ P) u) hSsubP
    have hOS : P \ S = O := by
      ext x
      simp only [O, S, mem_sdiff, mem_inter]
      constructor
      · rintro ⟨hxP, hxNotS⟩
        exact ⟨hxP, fun hxI => hxNotS ⟨hxI, hxP⟩⟩
      · rintro ⟨hxP, hxNotI⟩
        exact ⟨hxP, fun hxS => hxNotI hxS.1⟩
    rw [hOS] at this
    omega
  have hSge : 8 ≤ ∑ u ∈ S, bareContacts G (H \ P) u := by
    have h := six_selected_out_ge (G := G) (H := H) (I0 := I) hI hi6
    rw [hp8'] at h
    simpa [S] using h
  have hPle : (∑ u ∈ P, bareContacts G (H \ P) u) ≤ 9 := by
    have hFge := P_exclusive_ge_four_p_add_dOut hG hNo14 hH hLow hSpokes hAlpha hQ
    have hFge' : 4 * P.card + ∑ u ∈ P, bareContacts G (H \ P) u ≤
        (exclusiveLowSet G H P).card := hFge
    have hFle := exclusive_lowSet_P_card_le_41 hG hNo14 hH hLow hSpokes hAlpha
    have hFle' : (exclusiveLowSet G H P).card ≤ 41 := hFle
    omega
  have hcrossoo : cross + oo ≤ 4 := by
    have hle : (∑ u ∈ O, bareContacts G P u) ≤ ∑ _u ∈ O, (2 : ℕ) :=
      sum_le_sum hOterm2
    rw [sum_const, smul_eq_mul, hO2, hsumOP] at hle
    omega
  have hcrossle : cross ≤ 4 := by
    have h := hSge
    rw [hSout] at h
    omega
  -- `oo` is even, hence `0` or `2`
  have hoo : oo = 0 ∨ oo = 2 := by
    obtain ⟨a, b, hab, hOab⟩ := Finset.card_eq_two.mp hO2
    have hooVal : oo = ∑ u ∈ ({a, b} : Finset (Fin 67)), bareContacts G ({a, b}) u := by
      rw [show oo = ∑ u ∈ O, bareContacts G O u from rfl, hOab]
    have heven := sum_pair_contacts_even (G := G) (a := a) (b := b) hab
    rw [hooVal, heven]
    by_cases h : Bare G a b <;> simp [h]
  have hcross4 : cross = 4 := by
    have hreq : 16 - 2 * cross - oo ≤ 9 := by
      rw [hPd, hSout, hOout] at hPle
      omega
    rcases hoo with h0 | h2
    · omega
    · omega
  have hoo0 : oo = 0 := by
    rcases hoo with h0 | h2
    · exact h0
    · omega
  intro p hpO
  have hpO' : p ∈ O := hpO
  have hsumOS : (∑ u ∈ O, bareContacts G S u) = 4 := by
    rw [hOSsum, hcross4]
  have htermS2 : ∀ u ∈ O, bareContacts G S u ≤ 2 := by
    intro u hu
    have huP : u ∈ P := hOsubP hu
    have hle : bareContacts G S u ≤ bareContacts G H u := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨hPsubH (hSsubP (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩
    have := P_high_contacts_eq_two (G := G) (H := H) (u := u) huP
    omega
  have hp2 : bareContacts G S p = 2 := by
    have herase : (∑ u ∈ O.erase p, bareContacts G S u) ≤ 2 := by
      have hle : (∑ u ∈ O.erase p, bareContacts G S u) ≤ ∑ _u ∈ O.erase p, (2 : ℕ) :=
        sum_le_sum (fun u hu => htermS2 u (mem_of_mem_erase hu))
      rw [sum_const, smul_eq_mul] at hle
      have hc : (O.erase p).card = 1 := by
        rw [card_erase_of_mem hpO', hO2]
      omega
    have hsplit := Finset.sum_erase_add (s := O) (f := fun u => bareContacts G S u) hpO'
    rw [hsumOS] at hsplit
    have hpterm : bareContacts G S p ≤ 2 := htermS2 p hpO'
    omega
  have : bareContacts G (I ∩ P) p = 2 := hp2
  simpa [S] using this

#print axioms i_six_omitted_two

end Erdos151.Order67.ThirteenHighThirteen
