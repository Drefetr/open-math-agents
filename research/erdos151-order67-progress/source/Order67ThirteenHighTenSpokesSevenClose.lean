import Order67ThirteenHighTenSpokesSeven
import Order67PrivateGroups

/-!
# Thirteen highs at independence ten: no eight-spoke high

This closes the `c = 8` case left open in `Order67ThirteenHighTenSpokesSeven`.
The counting mirrors the twelve-high exclusion, except that the arithmetic leaves
one unit of slack: all inequalities are tight.  The tight fiber profile then
contradicts `thirteen_ten_four_one_low_pure` through
`thirteen_ten_equality_contradiction`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two
  four_clique_absurd low_holder_seen ordinaryContacts fiber_card_le_two)
open Erdos151.Order67.ThirteenHighTen (LowPure)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- No independent set of three ordinary private high vertices can sit at a
common low anchor of an eight-set: replacing the anchor by them gives a ten-set
of width three retaining seven low spokes. -/
private theorem thirteen_ten_private_high_triple_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {C : Finset (Fin 67)} {u a : Fin 67}
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ v ∈ C, Bare G u v) (ha : a ∈ C)
    {T : Finset (Fin 67)} (hT3 : T.card = 3)
    (hPriv : ∀ v ∈ T, OrdinaryPrivateAt G C a v) : ¬ G.IsIndepSet T := by
  intro hT
  let I := C.erase a ∪ T
  have hI : G.IsIndepSet I := by
    intro x hx y hy hxy hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
    · exact (hPriv y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
    · exact (hPriv x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
    · exact hT hx hy hxy hEdge
  have hDis : Disjoint (C.erase a) T :=
    disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
  have hI10 : I.card = 10 := by
    change (C.erase a ∪ T).card = 10
    rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hC8, hT3]
  have hISub : I ∩ H ⊆ T := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_union.mp hvI with hvC | hvT
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvC))).2 hvH).elim
    · exact hvT
  have hKeepSub : C.erase a ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    have hvC := mem_of_mem_erase hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hv, (mem_sdiff.mp (hCL hvC)).2⟩,
      hOld v hvC⟩
  have hWidth := card_le_card hISub
  have hKeep : (C.erase a).card ≤ bareContacts G (I \ H) u := card_le_card hKeepSub
  rw [card_erase_of_mem ha, hC8] at hKeep
  exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLow hI hI10
    (by omega) (by omega : 5 ≤ bareContacts G (I \ H) u)

open Classical in
/-- A nonadjacent pair of high sole holders at a low anchor of a maximum low
eight-set has a `LowPure` member. -/
private theorem thirteen_ten_holder_pair_low_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {C : Finset (Fin 67)} {u a x y : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ v ∈ C, Bare G u v)
    (ha : a ∈ C) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G C a x) (hy : OrdinaryPrivateAt G C a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    LowPure G H x ∨ LowPure G H y := by
  let J := insert x (insert y (C.erase a))
  obtain ⟨hJ, hSize⟩ := swap_two hC ha hx hy hxy hMiss
  change G.IsIndepSet J at hJ
  change J.card = C.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hJSub : J ∩ H ⊆ {x, y} := by
    intro v hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvJ with rfl | hvJ
    · exact mem_insert_self _ _
    rcases mem_insert.mp hvJ with rfl | hvJ
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvJ))).2 hvH).elim
  have hJWidth : (J ∩ H).card ≤ 2 := by simpa [hxy] using card_le_card hJSub
  have hRetainSub : C.erase a ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    have hvC := mem_of_mem_erase hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv),
      (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩
  have hKeepJ : 7 ≤ bareContacts G (J \ H) u := by
    have hCard : (C.erase a).card ≤ bareContacts G (J \ H) u := card_le_card hRetainSub
    rwa [card_erase_of_mem ha, hC8] at hCard
  have huJ := Erdos151.Order67.TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLow J
    have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    have hPart := bareContacts_partition (I := J) (H := H) (G := G) u
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hLoss := Erdos151.Order67.TwelveHighUpper.low_contacts_drop_at_most_one
    (H := H) u hStep
  have hKeep : 6 ≤ bareContacts G (I \ H) u := by omega
  have hWidth : 4 ≤ (I ∩ H).card := by
    by_contra! hSmall
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLow hI hI10 (by omega)
      (by omega : 5 ≤ bareContacts G (I \ H) u)
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hCap : ((J ∩ H) \ I).card = 0 := by omega
  have hKeepHigh : J ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hCap)
  have hxI : x ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩), hxH⟩
  have hyI : y ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩), hyH⟩
  have huI : u ∉ I := by
    intro huI
    have hpos : 0 < ((I \ H).filter (Bare G u)).card := by
      change 0 < bareContacts G (I \ H) u
      omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    exact hI huI (mem_sdiff.mp (mem_filter.mp hc).1).1
      (mem_filter.mp hc).2.1.ne (mem_filter.mp hc).2.1
  exact Erdos151.Order67.ThirteenHighTen.thirteen_ten_four_one_low_pure
    hG hNo14 hH hAlpha hLow hu hu8 hI hI10 hu huI hKeep (by omega) hxI hyI hxy

#print axioms thirteen_ten_holder_pair_low_pure

open Classical in
/-- Thirteen highs at ordinary independence ten have at most seven bare low spokes
each. -/
theorem ten_spokes_le_seven_of_thirteen_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 13)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by
    have hCap := ten_spokes_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade u
    change C.card ≤ 8 at hCap
    change 7 < C.card at hLarge
    omega
  have hu8 : spokes G H u = 8 := by simpa [C, spokes, bareContacts] using hC8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have huC : u ∉ C := fun hv => (mem_sdiff.mp (hCL hv)).2 hu
  have hMeet {J : Finset (Fin 67)} (hJL : J ⊆ lows H)
      (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hNear : 7 ≤ (C ∩ J).card)
      {x : Fin 67} (hxH : x ∈ H) : 0 < ordinaryContacts G J x := by
    have hSub : C ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
    have hKeep : 7 ≤ bareContacts G J u := hNear.trans (card_le_card hSub)
    obtain ⟨v, hv, hEdge⟩ := ten_low_eight_retaining_seven_meets_high hG hNo14 hAlpha
      hLowGrade hJ hJ8 hJL hKeep hxH
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hEdge⟩⟩
  have hDom : ∀ x ∉ C, ∃ a ∈ C, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hxC, hNo⟩ := hMiss
    by_cases hxH : x ∈ H
    · have hNear : 7 ≤ (C ∩ C).card := by simp [hC8]
      obtain ⟨v, hv⟩ := card_pos.mp (hMeet hCL hC hC8 hNear hxH)
      exact hNo v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    · have hIL : insert x C ⊆ lows H := insert_subset (mem_sdiff.mpr ⟨mem_univ x, hxH⟩) hCL
      have hI : G.IsIndepSet (insert x C : Finset (Fin 67)) := indep_insert_of_misses hC hNo
      have hCap := ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade hI hIL
      rw [card_insert_of_notMem hxC, hC8] at hCap
      omega
  let O := univ \ C
  let F (a : Fin 67) := fiber G C O a
  let L (a : Fin 67) := fiber G C (lows H \ C) a
  let U (a : Fin 67) := fiber G C (H \ C) a
  have hFPart (a : Fin 67) : (F a).card = (L a).card + (U a).card := by
    have hLEq : L a = (F a).filter (· ∉ H) := by
      ext x
      simp only [L, F, O, lows, fiber, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    have hUEq : U a = (F a).filter (· ∈ H) := by
      ext x
      simp only [U, F, O, fiber, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    have h := card_filter_add_card_filter_not (s := F a) (fun x => x ∈ H)
    rw [← hUEq, ← hLEq] at h
    omega
  have hPL {a x : Fin 67} (hx : x ∈ L a) : OrdinaryPrivateAt G C a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hPU {a x : Fin 67} (hx : x ∈ U a) : OrdinaryPrivateAt G C a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hUH {a x : Fin 67} (hx : x ∈ U a) : x ∈ H :=
    (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hSeen {a p z : Fin 67} (ha : a ∈ C) (hp : p ∈ U a) (hz : z ∈ L a) :
      G.Adj p z := by
    have hpHolder : p ∈ fiber G C H a := mem_filter.mpr ⟨hUH hp, (mem_filter.mp hp).2⟩
    exact low_holder_seen hC hCL hC8 ha hpHolder hz (fun _ hJL hJ hJ8 hNear =>
      hMeet hJL hJ hJ8 hNear (hUH hp))
  have hLClique (a : Fin 67) (ha : a ∈ C) : G.IsClique (L a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    obtain ⟨hJ, hSize⟩ := swap_two hC ha (hPL hx) (hPL hy) hxy hMiss
    have hJL : insert x (insert y (C.erase a)) ⊆ lows H :=
      insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
        (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hCL))
    have hCap := ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade hJ hJL
    omega
  have hNonedge {a : Fin 67} {T : Finset (Fin 67)} (hSub : T ⊆ U a) (hT3 : 3 ≤ T.card) :
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hClique
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq hT3
    have hR : G.IsNClique 3 R := ⟨fun x hx y hy hne => hClique x (hRT hx) y (hRT hy) hne, hR3⟩
    exact hG _ (hR.insert (a := a) fun v hv => (hPU (hSub (hRT hv))).2.1.symm)
  -- A full low fiber admits no high holder.
  have hU0 (a : Fin 67) (ha : a ∈ C) (hL2a : (L a).card = 2) : (U a).card = 0 := by
    by_contra hPos
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
    exact four_clique_absurd hG (hPL hx).2.1.symm (hPL hy).2.1.symm (hLClique a ha hx hy hxy)
      (hPU hp).2.1 (hSeen ha hp hx) (hSeen ha hp hy)
  -- A singleton low fiber admits at most one high holder.
  have hU1 (a : Fin 67) (ha : a ∈ C) (hL1a : (L a).card = 1) : (U a).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (L a).card by omega)
    by_cases hAdj : G.Adj x y
    · exact four_clique_absurd hG (hPU hx).2.1.symm (hPU hy).2.1.symm hAdj
        (hPL hz).2.1 (hSeen ha hx hz).symm (hSeen ha hy hz).symm
    · have hnotPureX : ¬ LowPure G H x := by
        intro hP
        have hBare := hP a (mem_sdiff.mp (hCL ha)).2 (hPU hx).2.1
        exact hBare.2 ⟨z, (hSeen ha hx hz).symm, (hPL hz).2.1⟩
      have hnotPureY : ¬ LowPure G H y := by
        intro hP
        have hBare := hP a (mem_sdiff.mp (hCL ha)).2 (hPU hy).2.1
        exact hBare.2 ⟨z, (hSeen ha hy hz).symm, (hPL hz).2.1⟩
      rcases thirteen_ten_holder_pair_low_pure hG hNo14 hH hAlpha hLowGrade hu hu8 hC hC8
        hCL hOld ha (hUH hx) (hUH hy) (hPU hx) (hPU hy) hxy hAdj with h | h
      · exact hnotPureX h
      · exact hnotPureY h
  -- An empty low fiber admits at most three high holders.
  have hU3 (a : Fin 67) (ha : a ∈ C) : (U a).card ≤ 3 := by
    by_contra! hBig
    obtain ⟨x, hxU, y, hyU, hxy, hNA⟩ := hNonedge (Subset.rfl : U a ⊆ U a) (by omega)
    obtain ⟨p, hpU, hPure⟩ : ∃ p ∈ U a, LowPure G H p := by
      rcases thirteen_ten_holder_pair_low_pure hG hNo14 hH hAlpha hLowGrade hu hu8 hC hC8
        hCL hOld ha (hUH hxU) (hUH hyU) (hPU hxU) (hPU hyU) hxy hNA with h | h
      · exact ⟨x, hxU, h⟩
      · exact ⟨y, hyU, h⟩
    have hpNA (z : Fin 67) (hz : z ∈ U a) (hzp : z ≠ p) : ¬ G.Adj p z := by
      intro hAdj
      have hBare : Bare G p a := hPure a (mem_sdiff.mp (hCL ha)).2 (hPU hpU).2.1
      exact hBare.2 ⟨z, hAdj.symm, (hPU hz).2.1⟩
    obtain ⟨z1, hz1⟩ := card_pos.mp (by rw [card_erase_of_mem hpU]; omega :
      0 < ((U a).erase p).card)
    obtain ⟨z2, hz2⟩ := card_pos.mp (by
      rw [card_erase_of_mem hz1, card_erase_of_mem hpU]
      omega : 0 < (((U a).erase p).erase z1).card)
    obtain ⟨z3, hz3⟩ := card_pos.mp (by
      rw [card_erase_of_mem hz2, card_erase_of_mem hz1, card_erase_of_mem hpU]
      omega : 0 < ((((U a).erase p).erase z1).erase z2).card)
    have hz2' : z2 ∈ (U a).erase p := mem_of_mem_erase hz2
    have hz2U : z2 ∈ U a := mem_of_mem_erase hz2'
    have hz2p : z2 ≠ p := ne_of_mem_erase hz2'
    have hz12 : z2 ≠ z1 := ne_of_mem_erase hz2
    have hz3' : z3 ∈ ((U a).erase p).erase z1 := mem_of_mem_erase hz3
    have hz3'' : z3 ∈ (U a).erase p := mem_of_mem_erase hz3'
    have hz3U : z3 ∈ U a := mem_of_mem_erase hz3''
    have hz3p : z3 ≠ p := ne_of_mem_erase hz3''
    have hz23 : z3 ≠ z2 := ne_of_mem_erase hz3
    have hz13 : z3 ≠ z1 := ne_of_mem_erase hz3'
    have hTriple (v w : Fin 67) (hv : v ∈ U a) (hw : w ∈ U a) (hvw : v ≠ w)
        (hvp : v ≠ p) (hwp : w ≠ p) (hNAvw : ¬ G.Adj v w) : False := by
      let T := ({p, v, w} : Finset (Fin 67))
      have hpv : p ≠ v := fun h => hvp h.symm
      have hpw : p ≠ w := fun h => hwp h.symm
      have hpn : p ∉ insert v ({w} : Finset (Fin 67)) := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact hpv h
        · exact hpw (mem_singleton.mp h)
      have hvn : v ∉ ({w} : Finset (Fin 67)) := by
        simp only [mem_singleton]
        exact hvw
      have hT3 : T.card = 3 := by
        change (insert p (insert v ({w} : Finset (Fin 67)))).card = 3
        rw [card_insert_of_notMem hpn, card_insert_of_notMem hvn, card_singleton]
      have hTind : G.IsIndepSet T := by
        have hw1 : G.IsIndepSet (({w} : Finset (Fin 67)) : Set (Fin 67)) := by
          intro a ha b hb hne hAdj
          rw [mem_singleton.mp ha, mem_singleton.mp hb] at hne
          exact hne rfl
        have hvw : G.IsIndepSet
            (((insert v ({w} : Finset (Fin 67))) : Finset (Fin 67)) : Set (Fin 67)) :=
          indep_insert_of_misses (I := ({w} : Finset (Fin 67))) hw1 (by
            intro z hz
            rw [mem_singleton.mp hz]
            exact hNAvw)
        have hpvw : G.IsIndepSet
            (((insert p (insert v ({w} : Finset (Fin 67)))) : Finset (Fin 67)) :
              Set (Fin 67)) :=
          indep_insert_of_misses (I := (insert v ({w} : Finset (Fin 67)))) hvw (by
            intro z hz
            rcases mem_insert.mp hz with hzv | hz
            · rw [hzv]
              exact hpNA v hv hvp
            · rw [mem_singleton.mp hz]
              exact hpNA w hw hwp)
        simpa [T] using hpvw
      have hTpriv : ∀ z ∈ T, OrdinaryPrivateAt G C a z := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hPU hpU
        rcases mem_insert.mp hz with rfl | hz
        · exact hPU hv
        · rw [mem_singleton.mp hz]
          exact hPU hw
      exact thirteen_ten_private_high_triple_impossible hG hNo14 hAlpha hLowGrade
        hC hC8 hCL hOld ha hT3 hTpriv hTind
    have hz1U : z1 ∈ U a := mem_of_mem_erase hz1
    have hz1p : z1 ≠ p := ne_of_mem_erase hz1
    by_cases h12 : G.Adj z1 z2
    · by_cases h23 : G.Adj z2 z3
      · by_cases h13 : G.Adj z1 z3
        · exact four_clique_absurd hG (hPU hz1U).2.1.symm (hPU hz2U).2.1.symm h12
            (hPU hz3U).2.1 h13.symm h23.symm
        · exact hTriple z1 z3 hz1U hz3U hz13.symm hz1p hz3p h13
      · exact hTriple z2 z3 hz2U hz3U hz23.symm hz2p hz3p h23
    · exact hTriple z1 z2 hz1U hz2U hz12.symm hz1p hz2p h12
  have hWeight (a : Fin 67) (ha : a ∈ C) : 3 * (F a).card ≤ 6 + (U a).card := by
    have hL2a : (L a).card ≤ 2 := fiber_card_le_two hG (hLClique a ha)
    have hPart := hFPart a
    by_cases hL0 : (L a).card = 0
    · have hU := hU3 a ha
      omega
    by_cases hL1 : (L a).card = 1
    · have hU := hU1 a ha hL1
      omega
    · have hL2' : (L a).card = 2 := by omega
      have hU := hU0 a ha hL2'
      omega
  have hSubOne : oneContact G C (H \ C) ⊆ H.erase u := by
    intro x hx
    obtain ⟨hxH, _⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    refine mem_erase.mpr ⟨?_, hxH⟩
    intro h
    subst x
    have hOne : (C.filter (G.Adj u)).card = 1 := (mem_filter.mp hx).2
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC8] at hOne
    omega
  have hHighPrivate : (oneContact G C (H \ C)).card ≤ 12 := by
    have hCard := card_le_card hSubOne
    rw [card_erase_of_mem hu, hH] at hCard
    exact hCard
  have hUSum : (∑ a ∈ C, (U a).card) = (oneContact G C (H \ C)).card :=
    sum_fiber_sizes G C (H \ C)
  have hFSum : (∑ a ∈ C, (F a).card) = (oneContact G C O).card := sum_fiber_sizes G C O
  have hWsum := sum_le_sum (s := C) hWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hC8] at hWsum
  rw [hFSum, hUSum] at hWsum
  have hOrd := ordinary_private_card_add_degree_sum hC hDom
  change (∑ v ∈ C, G.degree v) + (oneContact G C O).card =
    2 * (67 - C.card) + ∑ v ∈ O, ((C.filter (G.Adj v)).card - 2) at hOrd
  have hCharge := single_le_sum (s := O) (f := fun v => (C.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
  rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC8] at hCharge
  have hDegreeCap (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hDegrees := sum_le_sum (s := C) (fun v _ => hDegreeCap v)
  simp only [sum_const, smul_eq_mul, hC8] at hDegrees
  have hPge : 20 ≤ (oneContact G C O).card := by omega
  have hPle : (oneContact G C O).card ≤ 20 := by omega
  have hPeq : (oneContact G C O).card = 20 := le_antisymm hPle hPge
  have hUsum : (oneContact G C (H \ C)).card = 12 := by omega
  have hSumF : (∑ a ∈ C, (fiber G C (univ \ C) a).card) = 20 := by
    have h := hFSum.trans hPeq
    simpa [F, O] using h
  have hSumU : (∑ a ∈ C, (fiber G C (H \ C) a).card) = 12 := by
    have h := hUSum.trans hUsum
    simpa [U] using h
  have hWeight' (a : Fin 67) (ha : a ∈ C) :
      3 * (fiber G C (univ \ C) a).card ≤ 6 + (fiber G C (H \ C) a).card := by
    have h := hWeight a ha
    simpa [F, U, O] using h
  have hL2' (a : Fin 67) (ha : a ∈ C) : (fiber G C (lows H \ C) a).card ≤ 2 := by
    have h := fiber_card_le_two hG (hLClique a ha)
    simpa [L] using h
  have hU3' (a : Fin 67) (ha : a ∈ C) : (fiber G C (H \ C) a).card ≤ 3 := by
    have h := hU3 a ha
    simpa [U] using h
  have hProf := Erdos151.Order67.ThirteenHighTen.thirteen_ten_fiber_equality_profile
    hC hC8 hCL hL2' hU3' hWeight' hSumF hSumU
  have hEqErase : oneContact G C (H \ C) = H.erase u := by
    apply Finset.eq_of_subset_of_card_le hSubOne
    rw [card_erase_of_mem hu, hH, hUsum]
  have hAllSole : ∀ z ∈ H, z ≠ u → (C.filter (G.Adj z)).card = 1 := by
    intro z hzH hzu
    have hzErase : z ∈ H.erase u := mem_erase.mpr ⟨hzu, hzH⟩
    have hzOne : z ∈ oneContact G C (H \ C) := by rw [hEqErase]; exact hzErase
    exact (mem_filter.mp hzOne).2
  exact Erdos151.Order67.ThirteenHighTen.thirteen_ten_equality_contradiction
    hG hNo14 hH hAlpha hLowGrade hu hu8 hC hC8 hCL hOld hAllSole hProf hSumU

#print axioms ten_spokes_le_seven_of_thirteen_highs

end

end Erdos151.Order67.ElevenHighThirteen
