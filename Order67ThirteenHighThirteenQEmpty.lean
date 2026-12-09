import Order67ThirteenHighThirteenExclusive

/-!
# The `(b,c) = (11,7)` type is empty at independence thirteen

Let `P` denote the `(b,c) = (10,8)` highs and `Q` the `(b,c) = (11,7)` highs.

Every member of `P` has a terminal yielding at least four exclusive lows, and
every member of `Q` has a terminal yielding at least six.  Since the exclusive
lows of distinct highs are disjoint, the family `P ∪ Q` owns at least
`4|P| + 6|Q|` exclusive lows.

A `Q` terminal also shows that every high outside `P ∪ Q` must receive two bare
contacts from its four selected `P` vertices, while those four send only eight
high bare edges in total and at least two go to the hub.  Hence at most three
highs lie outside `P ∪ Q`, so `|P| + |Q| ≥ 10`.  The same terminal shows
`|Q| ≥ 3`.  Altogether the exclusive collection has at least `46` lows.

On the other hand, the exclusive-low capacity bound with an independent
thirteen-set has high width at least six, giving at most `41` exclusive lows.
This contradiction forces `Q = ∅`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H X I : Finset (Fin 67)}

private theorem bare_symm_q {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

/-- Bare-contact counts add over a disjoint union of target sets. -/
private theorem bareContacts_union_disjoint {A B : Finset (Fin 67)} (hAB : Disjoint A B)
    (v : Fin 67) :
    bareContacts G (A ∪ B) v = bareContacts G A v + bareContacts G B v := by
  classical
  simp only [bareContacts]
  rw [filter_union, card_union_of_disjoint]
  exact hAB.mono (filter_subset _ _) (filter_subset _ _)

/-- Exclusive lows of distinct highs are disjoint. -/
theorem exclusiveLows_disjoint {u v : Fin 67} (huv : u ≠ v)
    (_huH : u ∈ H) (hvH : v ∈ H) :
    Disjoint (exclusiveLows G H u) (exclusiveLows G H v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨-, hxu, huniq⟩ := mem_filter.mp hx
  obtain ⟨-, hxv, -⟩ := mem_filter.mp hy
  exact huv (huniq v hvH hxv).symm

theorem exclusiveLows_subset_exclusiveLowSet {u : Fin 67} (huX : u ∈ X) :
    exclusiveLows G H u ⊆ exclusiveLowSet G H X := by
  classical
  intro x hx
  obtain ⟨hxLow, hxu, huniq⟩ := mem_filter.mp hx
  exact mem_exclusiveLowSet.mpr ⟨(mem_sdiff.mp hxLow).2, u, huX, hxu, huniq⟩

/-- The exclusive lows of the members of `X` number at most the exclusive lows of `X`. -/
theorem sum_exclusiveLows_le_exclusiveLowSet (hXH : X ⊆ H) :
    (∑ u ∈ X, (exclusiveLows G H u).card) ≤ (exclusiveLowSet G H X).card := by
  classical
  let Y := X.biUnion (fun u => exclusiveLows G H u)
  have hYcard : Y.card = ∑ u ∈ X, (exclusiveLows G H u).card := by
    rw [show Y = X.biUnion (fun u => exclusiveLows G H u) from rfl, card_biUnion]
    intro a ha b hb hne
    exact exclusiveLows_disjoint hne (hXH ha) (hXH hb)
  have hYsub : Y ⊆ exclusiveLowSet G H X := by
    intro x hx
    rw [show Y = X.biUnion (fun u => exclusiveLows G H u) from rfl, mem_biUnion] at hx
    obtain ⟨u, huX, hxu⟩ := hx
    exact exclusiveLows_subset_exclusiveLowSet huX hxu
  rw [← hYcard]
  exact card_le_card hYsub

open Classical in
/-- The exclusive lows of a family are the disjoint union of the exclusive lows of
its individual highs. -/
theorem exclusiveLowSet_eq_biUnion (_hXH : X ⊆ H) :
    exclusiveLowSet G H X = X.biUnion (fun u => exclusiveLows G H u) := by
  classical
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx
    obtain ⟨hxH, u, huX, hux, huniq⟩ := mem_exclusiveLowSet.mp hx
    exact ⟨u, huX, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ x, hxH⟩, hux, huniq⟩⟩
  · rintro ⟨u, huX, hxu⟩
    exact exclusiveLows_subset_exclusiveLowSet huX hxu

open Classical in
/-- The family `P ∪ Q` owns at least `4|P| + 6|Q|` exclusive lows. -/
theorem exclusive_lowSet_card_ge_four_p_six_q
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13) :
    4 * (eightTenHighs G H).card + 6 * (sevenElevenHighs G H).card ≤
      (exclusiveLowSet G H (eightTenHighs G H ∪ sevenElevenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  let Q := sevenElevenHighs G H
  let Xi := P ∪ Q
  have hXH : Xi ⊆ H := by
    intro v hv
    rcases mem_union.mp hv with hvP | hvQ
    · exact (mem_filter.mp hvP).1
    · exact (mem_filter.mp hvQ).1
  have hPQdisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    have h8 := (mem_filter.mp hvP).2.1
    have h7 := (mem_filter.mp hvQ).2.1
    omega
  have hPle : 4 * P.card ≤ ∑ u ∈ P, (exclusiveLows G H u).card := by
    have hEach : ∀ u ∈ P, 4 ≤ (exclusiveLows G H u).card := by
      intro u hu
      obtain ⟨I, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
      exact (Nat.le_add_right 4 (spokeDeficit G H I)).trans T.exclusiveCount
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at hsum
    omega
  have hQle : 6 * Q.card ≤ ∑ u ∈ Q, (exclusiveLows G H u).card := by
    have hEach : ∀ u ∈ Q, 6 ≤ (exclusiveLows G H u).card := by
      intro u hu
      obtain ⟨I, T⟩ := seven_eleven_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
      exact T.exclusiveCount
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at hsum
    omega
  have hSumSplit : (∑ u ∈ Xi, (exclusiveLows G H u).card) =
      (∑ u ∈ P, (exclusiveLows G H u).card) + (∑ u ∈ Q, (exclusiveLows G H u).card) := by
    rw [show Xi = P ∪ Q from rfl, sum_union hPQdisj]
  have hBound := sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := Xi) hXH
  have hmain : 4 * P.card + 6 * Q.card ≤ (∑ u ∈ Xi, (exclusiveLows G H u).card) := by
    rw [hSumSplit]
    exact add_le_add hPle hQle
  have hthis := hmain.trans hBound
  dsimp only [P, Q, Xi] at hthis ⊢
  exact hthis

open Classical in
/-- Every high bare neighbour of a `(11,7)` high lies in `P ∪ Q`. -/
theorem sevenEleven_high_neighbors_subset
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {q x : Fin 67} (hq : q ∈ sevenElevenHighs G H) (hxH : x ∈ H) (hqx : Bare G q x) :
    x ∈ eightTenHighs G H ∪ sevenElevenHighs G H := by
  obtain ⟨I, T⟩ := seven_eleven_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hq
  exact T.types (T.oldHighs (mem_filter.mpr ⟨hxH, hqx⟩))

/-- A `(11,7)` terminal's hub is omitted. -/
private theorem sevenEleven_hub_not_mem {s : Fin 67} {I : Finset (Fin 67)}
    (T : SevenElevenThirteenTerminal G H s I) : s ∉ I := by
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
/-- A `(11,7)` terminal leaves at most three highs outside `P ∪ Q`. -/
theorem seven_eleven_outside_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {s : Fin 67} (hs : s ∈ sevenElevenHighs G H)
    {I : Finset (Fin 67)} (T : SevenElevenThirteenTerminal G H s I) :
    (H \ (eightTenHighs G H ∪ sevenElevenHighs G H)).card ≤ 3 := by
  classical
  let P := eightTenHighs G H
  let Q := sevenElevenHighs G H
  let Xi := P ∪ Q
  let IP := I ∩ P
  let IQ := I ∩ Q
  have hsH : s ∈ H := (mem_filter.mp hs).1
  have hsI : s ∉ I := sevenEleven_hub_not_mem T
  have hPQdisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    have h8 := (mem_filter.mp hvP).2.1
    have h7 := (mem_filter.mp hvQ).2.1
    omega
  have hPQInter : Disjoint IP IQ := by
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    exact Finset.disjoint_left.mp hPQdisj (mem_inter.mp hvP).2 (mem_inter.mp hvQ).2
  have hIH : I ∩ H ⊆ Xi := T.types
  have hIHeq : I ∩ H = IP ∪ IQ := by
    ext x
    constructor
    · intro hx
      have hxX := hIH hx
      have hxI := (mem_inter.mp hx).1
      rcases mem_union.mp hxX with hxP | hxQ
      · exact mem_union_left _ (mem_inter.mpr ⟨hxI, hxP⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxI, hxQ⟩)
    · intro hx
      rcases mem_union.mp hx with hxP | hxQ
      · exact mem_inter.mpr ⟨(mem_inter.mp hxP).1, (mem_filter.mp (mem_inter.mp hxP).2).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hxQ).1, (mem_filter.mp (mem_inter.mp hxQ).2).1⟩
  have hIPH : IP ⊆ H := by
    intro v hv
    exact (mem_filter.mp (mem_inter.mp hv).2).1
  -- the width of the hub is four
  have hcontact : bareContacts G H s = 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) s).1
    have hCut2 := (bare_row_cut (G := G) (H := H) s).2
    change (bareRow G s ∩ H).card + spokes G H s = bareDegree G s at hCut
    change (bareRow G s ∩ H).card = bareContacts G H s at hCut2
    obtain ⟨-, hs7, hs11⟩ := mem_filter.mp hs
    omega
  have hsWidth : (H.filter (Bare G s)).card = 4 := hcontact
  -- contacts from `I ∩ H` to the hub are exactly its four high neighbours
  have hContactsIH : bareContacts G (I ∩ H) s = 4 := by
    have heq : (I ∩ H).filter (Bare G s) = H.filter (Bare G s) := by
      ext x
      constructor
      · intro hx
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
      · intro hx
        exact mem_filter.mpr ⟨T.oldHighs hx, (mem_filter.mp hx).2⟩
    change ((I ∩ H).filter (Bare G s)).card = 4
    rw [heq]
    exact hsWidth
  have hsIP : 2 ≤ bareContacts G IP s := by
    have hsplit : bareContacts G (I ∩ H) s = bareContacts G IP s + bareContacts G IQ s := by
      rw [hIHeq]
      exact bareContacts_union_disjoint hPQInter s
    have hIQcard : bareContacts G IQ s ≤ 2 := by
      have hle : (IQ.filter (Bare G s)).card ≤ IQ.card := card_le_card (filter_subset _ _)
      have hc : IQ.card = 2 := T.countQ
      change (IQ.filter (Bare G s)).card ≤ 2
      omega
    omega
  -- every selected member of `P` has exactly two high bare neighbours
  have hPdeg (x : Fin 67) (hx : x ∈ IP) : bareContacts G H x = 2 := by
    have hxP : x ∈ P := (mem_inter.mp hx).2
    obtain ⟨-, hx8, hx10⟩ := mem_filter.mp hxP
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hCut2 := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
    change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
    omega
  have hTotal : (∑ x ∈ IP, bareContacts G H x) = 8 := by
    have hc : IP.card = 4 := T.countP
    rw [sum_congr rfl hPdeg, sum_const, smul_eq_mul]
    change IP.card * 2 = 8
    omega
  have hTotalSwap : (∑ v ∈ H, bareContacts G IP v) = 8 := by
    rw [sum_bareContacts_comm]
    exact hTotal
  let Y := H \ Xi
  have hYsubI : Y ⊆ H \ I := by
    intro v hv
    have hvH := (mem_sdiff.mp hv).1
    have hvX := (mem_sdiff.mp hv).2
    refine mem_sdiff.mpr ⟨hvH, ?_⟩
    intro hvI
    exact hvX (hIH (mem_inter.mpr ⟨hvI, hvH⟩))
  have hterm (v : Fin 67) (hv : v ∈ (H \ I).erase s) (hvNotX : v ∉ Xi) :
      2 ≤ bareContacts G IP v := by
    have hle : 2 - bareContacts G (I ∩ H) v ≤ markedShortage G H I s :=
      single_le_sum (s := (H \ I).erase s) (f := fun v => 2 - bareContacts G (I ∩ H) v)
        (fun _ _ => Nat.zero_le _) hv
    have hz := T.shortageZero
    have hge : 2 ≤ bareContacts G (I ∩ H) v := by omega
    have hvH : v ∈ H := (mem_sdiff.mp (mem_erase.mp hv).2).1
    have hIQ0 : bareContacts G IQ v = 0 := by
      apply card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqIQ, hqv⟩ := mem_filter.mp hq
      have hqQ : q ∈ Q := (mem_inter.mp hqIQ).2
      exact hvNotX (sevenEleven_high_neighbors_subset hG hNo14 hH hLow hSpokes hAlpha
        hqQ hvH (bare_symm_q hqv))
    have hsplit : bareContacts G (I ∩ H) v = bareContacts G IP v + bareContacts G IQ v := by
      rw [hIHeq]
      exact bareContacts_union_disjoint hPQInter v
    omega
  have hLowY : 2 * Y.card ≤ ∑ v ∈ Y, bareContacts G IP v := by
    have hEach : ∀ v ∈ Y, 2 ≤ bareContacts G IP v := by
      intro v hv
      refine hterm v (mem_erase.mpr ⟨?_, hYsubI hv⟩) (mem_sdiff.mp hv).2
      intro hvs
      subst hvs
      exact (mem_sdiff.mp hv).2 (mem_union_right _ hs)
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at hsum
    omega
  have hsOutI : s ∈ H \ I := mem_sdiff.mpr ⟨hsH, hsI⟩
  have hsX : s ∈ Xi := mem_union_right _ hs
  have hYdisj : Disjoint Y {s} := by
    apply Finset.disjoint_left.mpr
    intro v hvY hvs
    have hvs' : v = s := mem_singleton.mp hvs
    subst hvs'
    exact (mem_sdiff.mp hvY).2 hsX
  have hYUsub : Y ∪ {s} ⊆ H \ I := by
    intro v hv
    rcases mem_union.mp hv with hvY | hvs
    · exact hYsubI hvY
    · rw [mem_singleton.mp hvs]
      exact hsOutI
  have hPairLe : 2 * Y.card + 2 ≤ ∑ v ∈ H \ I, bareContacts G IP v := by
    have hsub := sum_le_sum_of_subset_of_nonneg (f := bareContacts G IP) hYUsub
      (fun _ _ _ => Nat.zero_le _)
    have hunion : (∑ v ∈ Y ∪ {s}, bareContacts G IP v) =
        (∑ v ∈ Y, bareContacts G IP v) + bareContacts G IP s := by
      rw [sum_union hYdisj, sum_singleton]
    rw [hunion] at hsub
    omega
  have hYle : (∑ v ∈ H \ I, bareContacts G IP v) ≤ 8 := by
    rw [← hTotalSwap]
    exact sum_le_sum_of_subset_of_nonneg (f := bareContacts G IP) sdiff_subset
      (fun _ _ _ => Nat.zero_le _)
  have : Y.card ≤ 3 := by omega
  simpa only [Y, Xi, P, Q] using this

open Classical in
/-- The type `(b,c) = (11,7)` is empty at thirteen highs and independence thirteen. -/
theorem seven_eleven_empty
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13) :
    sevenElevenHighs G H = ∅ := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨I, T⟩ := seven_eleven_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hs
  let P := eightTenHighs G H
  let Q := sevenElevenHighs G H
  let Xi := P ∪ Q
  have hPQdisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    have h8 := (mem_filter.mp hvP).2.1
    have h7 := (mem_filter.mp hvQ).2.1
    omega
  have hout : (H \ Xi).card ≤ 3 := seven_eleven_outside_le_three hG hNo14 hH hLow hSpokes
    hAlpha hs T
  have hq3 : 3 ≤ (sevenElevenHighs G H).card := by
    have hQcard : (I ∩ sevenElevenHighs G H).card = 2 := T.countQ
    have hsI : s ∉ I := sevenEleven_hub_not_mem T
    have hsub : I ∩ sevenElevenHighs G H ⊆ (sevenElevenHighs G H).erase s := by
      intro x hx
      have hxI := (mem_inter.mp hx).1
      have hxQ := (mem_inter.mp hx).2
      exact mem_erase.mpr ⟨fun h => hsI (h ▸ hxI), hxQ⟩
    have hle := card_le_card hsub
    rw [hQcard, card_erase_of_mem hs] at hle
    omega
  have hpadd : 10 ≤ (eightTenHighs G H).card + (sevenElevenHighs G H).card := by
    have hXH : Xi ⊆ H := by
      intro v hv
      rcases mem_union.mp hv with hvP | hvQ
      · exact (mem_filter.mp hvP).1
      · exact (mem_filter.mp hvQ).1
    have hXcard : Xi.card = (eightTenHighs G H).card + (sevenElevenHighs G H).card :=
      card_union_of_disjoint hPQdisj
    have hpart : (H \ Xi).card + (H ∩ Xi).card = H.card := card_sdiff_add_card_inter H Xi
    have hinter : H ∩ Xi = Xi := by rw [inter_comm]; exact inter_eq_left.mpr hXH
    rw [hinter, hH] at hpart
    omega
  have hFge : 46 ≤ (exclusiveLowSet G H Xi).card := by
    have hbase := exclusive_lowSet_card_ge_four_p_six_q hG hNo14 hH hLow hSpokes hAlpha
    have hsame : exclusiveLowSet G H (eightTenHighs G H ∪ sevenElevenHighs G H) =
        exclusiveLowSet G H Xi := by rfl
    rw [hsame] at hbase
    omega
  obtain ⟨I0, hI0⟩ := G.exists_isNIndepSet_indepNum
  have hI0card : I0.card = 13 := by rw [hI0.card_eq, hAlpha]
  have hI0ind : G.IsIndepSet I0 := hI0.isIndepSet
  have hprof := thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes hI0ind hI0card
  have ht6 : 6 ≤ (I0 ∩ H).card := hprof.2.1
  have hXH : Xi ⊆ H := by
    intro v hv
    rcases mem_union.mp hv with hvP | hvQ
    · exact (mem_filter.mp hvP).1
    · exact (mem_filter.mp hvQ).1
  have hFbound := exclusive_low_card_le (H := H) (X := Xi) hNo14 hLow hXH hI0ind hI0card
  have hXInter : (Xi ∩ I0).card ≤ (I0 ∩ H).card := by
    apply card_le_card
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hXH (mem_inter.mp hv).1⟩
  have hf13 : (I0 ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  omega

#print axioms seven_eleven_empty

end Erdos151.Order67.ThirteenHighThirteen
