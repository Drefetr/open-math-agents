import Order67ThirteenHighTenFiveLowCoverage

/-! Equality in the five-high row forces all low private fibres to saturate. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows sum_ordinaryContacts_comm)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {x : Fin 67}

/-- In the grade-ten, five-high row with exactly 28 ordinary high-to-low
incidences, each selected low anchor has two private exterior lows, and each
exterior low has at most two ordinary contacts to the row. -/
theorem five_grade_ten_low_equality_profile
    (c : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (cut : SixSpokesAboveEight G) (xh : x ∈ H) (gx : bareDegree G x = 10)
    (dx : bareContacts G H x = 5)
    (h28 : (∑ v ∈ H.filter (Bare G x), ordinaryContacts G (lows H) v) = 28) :
    let J := bareRow G x
    (∀ i ∈ J \ H, ∃ u ∈ lows H \ J, ∃ w ∈ lows H \ J,
      u ≠ w ∧ OrdinaryPrivateAt G J i u ∧ OrdinaryPrivateAt G J i w) ∧
    (∀ u ∈ lows H \ J, ordinaryContacts G J u ≤ 2) := by
  classical
  let J := bareRow G x
  let L := J \ H
  let U := H.filter (Bare G x)
  let O := lows H \ J
  let Priv (a y : Fin 67) := OrdinaryPrivateAt G J a y
  have hJcard : J.card = 10 := (TwelveHighUpper.bare_row_card x).trans gx
  have hJind : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hLoc : OrdinaryLocal G J := ordinary_local_of_maximum_independent hJind (hJcard.trans ha.symm)
  have hU : J ∩ H = U := by ext z; simp [J,U,bareRow,and_comm]
  have hUcard : U.card = 5 := by
    rw [← hU]
    exact (bare_row_cut (G := G) (H := H) x).2.trans dx
  have hLcard : L.card = 5 := by
    have h := card_sdiff_add_card_inter J H
    rw [hU] at h
    change (J \ H).card = 5
    omega
  have hOcard : O.card = 49 := by
    have hLow : (lows H).card = 54 := by
      unfold lows
      rw [card_sdiff_of_subset (subset_univ H), hH, card_univ, Fintype.card_fin]
    have hInter : lows H ∩ J = L := by
      ext z
      simp [L,lows,and_comm]
    have h := card_sdiff_add_card_inter (lows H) J
    rw [hInter] at h
    change (lows H \ J).card = 49
    omega
  have hMiss (a : Fin 67) (haJ : a ∈ J ∩ H) (v : Fin 67)
      (hvH : v ∉ H) (hvJ : v ∉ J) : ∃ z ∈ J.erase a, G.Adj v z := by
    exact five_private c hH ha cut xh gx dx (mem_inter.mp haJ).2
      (mem_filter.mp (mem_inter.mp haJ).1).2 v hvH hvJ
  have hAgg := low_private_count c.fourFree hLoc hMiss
  have hHighSum : (∑ v ∈ J ∩ H, ordinaryContacts G (lows H) v) = 28 := by
    rw [hU]
    exact h28
  have hLowPoint (v : Fin 67) (hv : v ∈ L) : ordinaryContacts G (lows H) v ≤ 12 := by
    have hvJ : v ∈ J := (mem_sdiff.mp hv).1
    have hvH : v ∉ H := (mem_sdiff.mp hv).2
    have hxv : Bare G x v := (mem_filter.mp hvJ).2
    have hOrdPos : 0 < ordinaryContacts G H v := by
      apply card_pos.mpr
      exact ⟨x, mem_filter.mpr ⟨xh, hxv.1.symm⟩⟩
    have hdeg := degree_le_thirteen_of_no_safe_fourteen c.fourFree
      (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (c.no14 S hSafe)) v
    have hpart := RankTenJoint.degree_partition G H v
    omega
  have hLowSumLe : (∑ v ∈ L, ordinaryContacts G (lows H) v) ≤ 60 := by
    have hs := sum_le_sum hLowPoint
    rw [sum_const, smul_eq_mul] at hs
    omega
  have hSplitJ : (∑ v ∈ J, ordinaryContacts G (lows H) v) =
      (∑ v ∈ J ∩ H, ordinaryContacts G (lows H) v) +
        (∑ v ∈ L, ordinaryContacts G (lows H) v) := by
    have hs := sum_sdiff (f := ordinaryContacts G (lows H)) (show J ∩ H ⊆ J from inter_subset_left)
    have hset : J \ (J ∩ H) = L := by ext z; simp [L]
    rw [hset] at hs
    simpa [Nat.add_comm] using hs.symm
  have hLowSumGe : 60 ≤ (∑ v ∈ L, ordinaryContacts G (lows H) v) := by
    have hagg' : 98 ≤ (∑ v ∈ J, ordinaryContacts G (lows H) v) + 10 := by
      have := hAgg
      rw [hOcard, hLcard] at this
      norm_num at this ⊢
      exact this
    rw [hSplitJ, hHighSum] at hagg'
    omega
  have hLowSum : (∑ v ∈ L, ordinaryContacts G (lows H) v) = 60 := by omega
  have hRowSum : (∑ y ∈ O, ordinaryContacts G J y) = 88 := by
    have hComm := sum_ordinaryContacts_comm (G := G) J (lows H)
    have hRest : (∑ y ∈ lows H, ordinaryContacts G J y) =
        ∑ y ∈ O, ordinaryContacts G J y := by
      have hSub : O ⊆ lows H := sdiff_subset
      have hs := sum_sdiff (f := ordinaryContacts G J) hSub
      have hComp : lows H \ O = lows H ∩ J := by ext y; simp [O]
      rw [hComp] at hs
      have hZero : (∑ y ∈ lows H ∩ J, ordinaryContacts G J y) = 0 := by
        apply sum_eq_zero
        intro y hy
        have hyJ := (mem_inter.mp hy).2
        unfold ordinaryContacts
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hzJ := (mem_filter.mp hz).1
        have hAdj := (mem_filter.mp hz).2
        have hne : y ≠ z := by
          intro he
          subst z
          exact G.irrefl hAdj
        exact hJind hyJ hzJ hne hAdj
      rw [hZero, zero_add] at hs
      exact hs.symm
    rw [← hRest, ← hComm, hSplitJ, hHighSum, hLowSum]

  have hFewFiber (a : Fin 67) (haL : a ∈ L) : (O.filter (Priv a)).card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨T,hTsub,hTcard⟩ := exists_subset_card_eq
      (show 3 ≤ (O.filter (Priv a)).card by omega)
    have hPriv (v : Fin 67) (hv : v ∈ T) : Priv a v := (mem_filter.mp (hTsub hv)).2
    have hClique : G.IsNClique 3 T := by
      refine ⟨?_, hTcard⟩
      intro u hu v hv huv
      exact hLoc.2 a (mem_sdiff.mp haL).1 u v (hPriv u hu) (hPriv v hv) huv
    exact c.fourFree _ (hClique.insert (a := a) (fun v hv => (hPriv v hv).2.1.symm))

  have hDouble : (∑ y ∈ O, (L.filter (fun a => Priv a y)).card) =
      ∑ a ∈ L, (O.filter (Priv a)).card := by
    have h := (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := fun a y => Priv a y) (s := L) (t := O))
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using h.symm
  have hPrivSumLe : (∑ y ∈ O, (L.filter (fun a => Priv a y)).card) ≤ 10 := by
    rw [hDouble]
    have hs := sum_le_sum hFewFiber
    rw [sum_const, smul_eq_mul] at hs
    omega
  have hPay (y : Fin 67) (hy : y ∈ O) :
      2 ≤ ordinaryContacts G J y + (L.filter (fun a => Priv a y)).card := by
    obtain ⟨hyLow,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨a,haJ,hya⟩ := hLoc.1 y hyJ
    have hpos : 0 < ordinaryContacts G J y := card_pos.mpr ⟨a,mem_filter.mpr ⟨haJ,hya⟩⟩
    by_cases htwo : 2 ≤ ordinaryContacts G J y
    · omega
    have honely : ∀ z ∈ J, G.Adj y z → z = a := by
      intro z hzJ hyz
      have hdegOne : ordinaryContacts G J y ≤ 1 := by omega
      have hcard : (J.filter (G.Adj y)).card ≤ 1 := by simpa [ordinaryContacts] using hdegOne
      exact (card_le_one.mp hcard) z (mem_filter.mpr ⟨hzJ,hyz⟩)
        a (mem_filter.mpr ⟨haJ,hya⟩)
    have haNotH : a ∉ H := by
      intro haH
      obtain ⟨z,hz,hzy⟩ := hMiss a (mem_inter.mpr ⟨haJ,haH⟩) y
        (mem_sdiff.mp hyLow).2 hyJ
      have hzJ := (mem_erase.mp hz).2
      have hzy' : G.Adj y z := hzy
      have := honely z hzJ hzy'
      exact (mem_erase.mp hz).1 this
    have hPriv : Priv a y := by
      refine ⟨hyJ,hya,?_⟩
      intro z hzJ hne hAdj
      have heq := honely z hzJ hAdj
      exact hne heq
    have haL : a ∈ L := mem_sdiff.mpr ⟨haJ,haNotH⟩
    have hInc : a ∈ L.filter (fun b => Priv b y) := mem_filter.mpr ⟨haL,hPriv⟩
    have hpositive : 0 < (L.filter (fun b => Priv b y)).card := card_pos.mpr ⟨a,hInc⟩
    omega

  have hPaySumLower : 98 ≤
      (∑ y ∈ O, ordinaryContacts G J y) +
        (∑ y ∈ O, (L.filter (fun a => Priv a y)).card) := by
    have hs := sum_le_sum hPay
    rw [sum_const, smul_eq_mul, hOcard] at hs
    have hcombine :
        (∑ y ∈ O, (ordinaryContacts G J y + (L.filter (fun a => Priv a y)).card)) =
          (∑ y ∈ O, ordinaryContacts G J y) +
            (∑ y ∈ O, (L.filter (fun a => Priv a y)).card) := sum_add_distrib
    calc
      98 = 2 * O.card := by omega
      _ ≤ ∑ y ∈ O, (ordinaryContacts G J y + (L.filter (fun a => Priv a y)).card) := by
        simpa [hOcard, Nat.mul_comm] using hs
      _ = _ := hcombine
  have hPrivSum : (∑ y ∈ O, (L.filter (fun a => Priv a y)).card) = 10 := by
    omega
  have hPayExact (y : Fin 67) (hy : y ∈ O) :
      ordinaryContacts G J y + (L.filter (fun a => Priv a y)).card = 2 := by
    have hgap : (∑ y ∈ O,
        (ordinaryContacts G J y + (L.filter (fun a => Priv a y)).card - 2)) = 0 := by
      have hpoint (z : Fin 67) (hz : z ∈ O) :
          ordinaryContacts G J z + (L.filter (fun a => Priv a z)).card =
            2 + (ordinaryContacts G J z + (L.filter (fun a => Priv a z)).card - 2) := by
        have h := hPay z hz
        omega
      have hsCong := sum_congr rfl hpoint
      have hcontactpriv :
          (∑ z ∈ O, (ordinaryContacts G J z + (L.filter (fun a => Priv a z)).card)) =
            (∑ z ∈ O, ordinaryContacts G J z) +
              (∑ z ∈ O, (L.filter (fun a => Priv a z)).card) := sum_add_distrib
      have hsplit :
          (∑ z ∈ O, (2 + (ordinaryContacts G J z + (L.filter (fun a => Priv a z)).card - 2))) =
            (∑ z ∈ O, 2) +
              (∑ z ∈ O, (ordinaryContacts G J z + (L.filter (fun a => Priv a z)).card - 2)) := by
        exact sum_add_distrib
      -- Keep the pointwise second term explicit (the anchor variable is z).
      have hs := hsCong.trans hsplit
      rw [hcontactpriv, sum_const, smul_eq_mul, hOcard, hRowSum, hPrivSum] at hs
      omega
    have hsingle := single_le_sum (s := O)
      (f := fun z => ordinaryContacts G J z + (L.filter (fun a => Priv a z)).card - 2)
      (fun _ _ => Nat.zero_le _) hy
    have hz : ordinaryContacts G J y + (L.filter (fun a => Priv a y)).card - 2 = 0 := by
      have := hgap
      have hs := hsingle
      omega
    have h := hPay y hy
    omega
  have hContactCap (y : Fin 67) (hy : y ∈ O) : ordinaryContacts G J y ≤ 2 := by
    have := hPayExact y hy
    omega
  have hFiberSum : (∑ a ∈ L, (O.filter (Priv a)).card) = 10 := by
    rw [← hDouble, hPrivSum]
  have hFiberExact (a : Fin 67) (haL : a ∈ L) : (O.filter (Priv a)).card = 2 := by
    have hsplit := Finset.sum_erase_add (s := L) (f := fun b => (O.filter (Priv b)).card) haL
    have hrest : (∑ b ∈ L.erase a, (O.filter (Priv b)).card) ≤ 2 * (L.card - 1) := by
      have hs := sum_le_sum (s := L.erase a) (fun b hb => hFewFiber b (mem_erase.mp hb).2)
      rw [sum_const, smul_eq_mul] at hs
      rw [card_erase_of_mem haL] at hs
      nlinarith [hs]
    have hsum' : (∑ b ∈ L.erase a, (O.filter (Priv b)).card) +
        (O.filter (Priv a)).card = 10 := by
      calc
        _ = ∑ b ∈ L, (O.filter (Priv b)).card := hsplit
        _ = 10 := hFiberSum
    have hupper := hFewFiber a haL
    omega
  have hWitness (a : Fin 67) (haL : a ∈ L) :
      ∃ u ∈ O, ∃ w ∈ O, u ≠ w ∧ Priv a u ∧ Priv a w := by
    have hcard := hFiberExact a haL
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (O.filter (Priv a)).card)
    obtain ⟨w,hw⟩ := card_pos.mp (by
      have hnecard : 0 < ((O.filter (Priv a)).erase u).card := by
        have hmem : u ∈ O.filter (Priv a) := hu
        have hErase := card_erase_of_mem hmem
        rw [hcard] at hErase
        omega
      exact hnecard)
    have hwFilter : w ∈ O.filter (Priv a) := (mem_erase.mp hw).2
    refine ⟨u,(mem_filter.mp hu).1,w,(mem_filter.mp hwFilter).1,?_,(mem_filter.mp hu).2,(mem_filter.mp hwFilter).2⟩
    exact (mem_erase.mp hw).1.symm
  exact ⟨hWitness,hContactCap⟩

#print axioms five_grade_ten_low_equality_profile
end Erdos151.Order67.TenSlack
