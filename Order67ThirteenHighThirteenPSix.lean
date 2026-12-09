import Order67ThirteenHighThirteenPCount

/-!
# The `(10,8)` family has at least six members

Assume `P = (10,8)` is nonempty at independence thirteen.  The terminal about
any member of `P` omits its hub and selects at least four members of `P`, so
`|P| >= 5`.

If `|P| = 5` then each terminal selects every member of `P` other than its hub,
so the graph induced on `P` is edgeless.  Each hub has exactly two high bare
neighbours; they are the two non-`P` selected highs and are shared by no other
member of `P`, because they would be adjacent to a selected member of `P` inside
an independent set.  Five hubs therefore need `2 * 5 = 10` distinct non-`P`
highs, but only `13 - 5 = 8` exist.  Hence `|P| >= 6`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- A `(10,8)` terminal's hub is omitted. -/
theorem eightTen_hub_not_mem {s : Fin 67} {I : Finset (Fin 67)}
    (T : EightTenThirteenTerminal G H s I) : s ∉ I := by
  classical
  intro hsI
  have hzero : bareContacts G (I \ H) s = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxIH, hxB⟩ := mem_filter.mp hx
    exact T.independent hsI (mem_sdiff.mp hxIH).1 hxB.1.ne hxB.1
  have hret := T.retain
  omega

open Classical in
/-- If `P` is nonempty, it has at least five members. -/
theorem P_card_ge_five_of_nonempty
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hPne : (eightTenHighs G H).Nonempty) :
    5 ≤ (eightTenHighs G H).card := by
  classical
  obtain ⟨u0, hu0⟩ := hPne
  obtain ⟨I0, T0⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu0
  have hsel := eight_ten_terminal_selects_four_P hG hNo14 hH hLow hSpokes hAlpha hQ T0
  have hu0I : u0 ∉ I0 := eightTen_hub_not_mem T0
  have hsub : I0 ∩ eightTenHighs G H ⊆ (eightTenHighs G H).erase u0 := by
    intro v hv
    have hvP : v ∈ eightTenHighs G H := (mem_inter.mp hv).2
    refine mem_erase.mpr ⟨?_, hvP⟩
    intro hvu
    exact hu0I (hvu ▸ (mem_inter.mp hv).1)
  have hle : (I0 ∩ eightTenHighs G H).card ≤ ((eightTenHighs G H).erase u0).card :=
    card_le_card hsub
  rw [card_erase_of_mem hu0] at hle
  omega

open Classical in
/-- If `P` is nonempty, its graph has no internal edge. -/
theorem P_indep_edges
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp5 : (eightTenHighs G H).card = 5)
    {a b : Fin 67} (ha : a ∈ eightTenHighs G H) (hb : b ∈ eightTenHighs G H)
    (hab : a ≠ b) : ¬ G.Adj a b := by
  classical
  let P := eightTenHighs G H
  have hp5' : P.card = 5 := hp5
  -- a terminal for each member of `P`
  have hterm : ∀ u ∈ P, ∃ I : Finset (Fin 67), EightTenThirteenTerminal G H u I :=
    fun u hu => eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  choose I hTI using hterm
  -- each terminal selects exactly the other members of `P`
  have hselP (u : Fin 67) (hu : u ∈ P) : I u hu ∩ P = P.erase u := by
    have huI : u ∉ I u hu := eightTen_hub_not_mem (hTI u hu)
    have hsub : I u hu ∩ P ⊆ P.erase u := by
      intro v hv
      have hvP : v ∈ P := (mem_inter.mp hv).2
      refine mem_erase.mpr ⟨?_, hvP⟩
      intro hvu
      exact huI (hvu ▸ (mem_inter.mp hv).1)
    have hge := eight_ten_terminal_selects_four_P hG hNo14 hH hLow hSpokes hAlpha hQ
      (hTI u hu)
    have hle : (I u hu ∩ P).card ≤ (P.erase u).card := card_le_card hsub
    rw [card_erase_of_mem hu, hp5'] at hle
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem hu, hp5']
    omega
  intro hadj
  -- a third member of `P` selects both endpoints
  have hcard : 0 < ((P.erase a).erase b).card := by
    have hbErase : b ∈ P.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [card_erase_of_mem hbErase, card_erase_of_mem ha, hp5']
    omega
  obtain ⟨c, hc⟩ := card_pos.mp hcard
  obtain ⟨hcb, hcP⟩ := mem_erase.mp hc
  obtain ⟨hca, hcP'⟩ := mem_erase.mp hcP
  have hac : a ∈ I c hcP' := by
    have hmem : a ∈ P.erase c := mem_erase.mpr ⟨hca.symm, ha⟩
    have : a ∈ I c hcP' ∩ P := by
      rw [hselP c hcP']
      exact hmem
    exact (mem_inter.mp this).1
  have hbc : b ∈ I c hcP' := by
    have hmem : b ∈ P.erase c := mem_erase.mpr ⟨hcb.symm, hb⟩
    have : b ∈ I c hcP' ∩ P := by
      rw [hselP c hcP']
      exact hmem
    exact (mem_inter.mp this).1
  exact (hTI c hcP').independent hac hbc hab hadj

open Classical in
/-- If `P` is nonempty, it has at least six members. -/
theorem P_card_ge_six_of_nonempty
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hPne : (eightTenHighs G H).Nonempty) :
    6 ≤ (eightTenHighs G H).card := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hpge5 := P_card_ge_five_of_nonempty hG hNo14 hH hLow hSpokes hAlpha hQ hPne
  have hpge5' : 5 ≤ P.card := hpge5
  by_cases hp6 : 6 ≤ P.card
  · exact hp6
  have hle5 : P.card ≤ 5 := by
    have := not_le.mp hp6
    omega
  have hp5 : P.card = 5 := le_antisymm hle5 hpge5'
  -- a terminal for each member of `P`
  have hterm : ∀ u ∈ P, ∃ I : Finset (Fin 67), EightTenThirteenTerminal G H u I :=
    fun u hu => eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  choose I hTI using hterm
  let N : Fin 67 → Finset (Fin 67) := fun u => H.filter (Bare G u)
  -- each hub has exactly two high bare neighbours
  have hNcard (u : Fin 67) (hu : u ∈ P) : (N u).card = 2 := by
    obtain ⟨-, hu8, hu10⟩ := mem_filter.mp hu
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hCut2 := (bare_row_cut (G := G) (H := H) u).2
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (bareRow G u ∩ H).card = bareContacts G H u at hCut2
    have : (N u).card = bareContacts G H u := rfl
    omega
  -- neighbours of a hub are selected by its terminal
  have hNsub (u : Fin 67) (hu : u ∈ P) : N u ⊆ I u hu := fun x hx =>
    (mem_inter.mp ((hTI u hu).oldHighs hx)).1
  -- and lie outside `P`
  have hNnonP (u : Fin 67) (hu : u ∈ P) : N u ⊆ H \ P := by
    intro x hx
    have hxH : x ∈ H := (mem_filter.mp hx).1
    have hxB : Bare G u x := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxP
    exact (P_indep_edges hG hNo14 hH hLow hSpokes hAlpha hQ hp5 hu hxP hxB.1.ne) hxB.1
  -- each terminal selects exactly the other members of `P`
  have hselP (u : Fin 67) (hu : u ∈ P) : I u hu ∩ P = P.erase u := by
    have huI : u ∉ I u hu := eightTen_hub_not_mem (hTI u hu)
    have hsub : I u hu ∩ P ⊆ P.erase u := by
      intro v hv
      have hvP : v ∈ P := (mem_inter.mp hv).2
      refine mem_erase.mpr ⟨?_, hvP⟩
      intro hvu
      exact huI (hvu ▸ (mem_inter.mp hv).1)
    have hge := eight_ten_terminal_selects_four_P hG hNo14 hH hLow hSpokes hAlpha hQ
      (hTI u hu)
    have hle : (I u hu ∩ P).card ≤ (P.erase u).card := card_le_card hsub
    rw [card_erase_of_mem hu, hp5] at hle
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem hu, hp5]
    omega
  -- neighbour sets of distinct members of `P` are disjoint
  have hNdisj (u : Fin 67) (hu : u ∈ P) (v : Fin 67) (hv : v ∈ P) (huv : u ≠ v) :
      Disjoint (N u) (N v) := by
    apply Finset.disjoint_left.mpr
    intro x hxu hxv
    have hxuI : x ∈ I u hu := hNsub u hu hxu
    have hvu : v ∈ P.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    have hvI : v ∈ I u hu := by
      have : v ∈ I u hu ∩ P := by
        rw [hselP u hu]
        exact hvu
      exact (mem_inter.mp this).1
    have hxvB : Bare G v x := (mem_filter.mp hxv).2
    exact (hTI u hu).independent hxuI hvI hxvB.1.ne' hxvB.1.symm
  -- sum of the neighbour-set sizes over `P`
  have hdisjAll : (P : Set (Fin 67)).PairwiseDisjoint N := by
    intro u hu v hv huv
    exact hNdisj u hu v hv huv
  have hcardUnion : (P.biUnion N).card = ∑ u ∈ P, (N u).card := card_biUnion hdisjAll
  have hUnionSub : P.biUnion N ⊆ H \ P := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    exact hNnonP u hu hxu
  have hUnionLe : (P.biUnion N).card ≤ (H \ P).card := card_le_card hUnionSub
  have hHcard : (H \ P).card = 8 := by
    have := card_sdiff_of_subset hPsubH
    rw [hH, hp5] at this
    omega
  have hsum : (∑ u ∈ P, (N u).card) = 10 := by
    rw [sum_congr rfl fun u hu => hNcard u hu, sum_const, smul_eq_mul, hp5]
  omega

#print axioms eightTen_hub_not_mem
#print axioms P_card_ge_five_of_nonempty
#print axioms P_indep_edges
#print axioms P_card_ge_six_of_nonempty

end Erdos151.Order67.ThirteenHighThirteen
