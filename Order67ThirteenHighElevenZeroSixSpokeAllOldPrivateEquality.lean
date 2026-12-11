import Order67ThirteenHighElevenZeroSixSpokeNineSixPureOld
import Order67PrivateGroups

/-! The all-old (9,6) row forces an exact private-count profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (fiber fiber_contact fiber_private sum_fiber_sizes oneContact ordinaryContacts)

open Classical in
theorem rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    let A := bareRow G u
    let L := A \ H
    let O := univ \ A
    let R := ((H \ A).erase u).filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
    (oneContact G A O).card = 18 ∧
    (∑ x ∈ O.erase u, (ordinaryContacts G A x - 2)) = 0 ∧
    6 ≤ R.card ∧ R.card ≤ 7 ∧
    (∑ a ∈ L, (fiber G A O a).card) = 15 ∧
    6 ≤ (∑ a ∈ L, (fiber G A R a).card) ∧
    (∑ a ∈ L, (fiber G A R a).card) ≤ 7 ∧
    (∀ a ∈ L, 2 * (fiber G A O a).card ≤ 4 + (fiber G A R a).card) ∧
    (∑ a ∈ L, (fiber G A R a).card) = R.card := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let L := A \ H
  let O := univ \ A
  let W := (H \ A).erase u
  let Q := oneContact G A O
  let R := W.filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have huO : u ∈ O := mem_sdiff.mpr ⟨mem_univ _,huA⟩
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hL6 : L.card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at h
    omega
  have hW9 : W.card = 9 := by
    have h := card_sdiff_add_card_inter H A
    rw [inter_comm H A] at h
    change (H \ A).card + S.card = H.card at h
    have hW := card_erase_add_one (mem_sdiff.mpr ⟨hu,huA⟩)
    change W.card + 1 = (H \ A).card at hW
    omega
  obtain ⟨hDom,hPair⟩ := rank_eleven_six_spoke_nine_six_fiber_geometry c hH hAlpha hSp hGrade hu hu9 hu6
  have hU : ordinaryContacts G A u = 9 := by
    change (A.filter (G.Adj u)).card = 9
    rw [(filter_eq_self (s := A)).mpr (fun z hz => (mem_filter.mp hz).2.1),hA9]
  have hCenter := sum_erase_add O (fun x => ordinaryContacts G A x - 2) huO
  let E := ∑ x ∈ O.erase u, (ordinaryContacts G A x - 2)
  change E + (ordinaryContacts G A u - 2) = _ at hCenter
  have hHS (x : Fin 67) (hx : x ∈ S) : G.degree x = 9 := by
    obtain ⟨hp,h9⟩ := hPure x hx
    have he : G.neighborFinset x = bareRow G x := by
      ext y
      simp only [mem_neighborFinset,bareRow,mem_filter,mem_univ,true_and]
      exact ⟨hp y,fun h => h.1⟩
    rw [←card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card,h9]
  have hNoSafe : ¬ ∃ I : Finset (Fin 67), 14 ≤ I.card ∧ Safe G I :=
    fun ⟨I,hI,hSafe⟩ => by have := c.no14 I hSafe; omega
  have hLow := sum_le_sum (s := L) (g := fun _ => 13)
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  rw [sum_const,smul_eq_mul,hL6] at hLow
  have hHi := sum_congr (f := fun x => G.degree x) (g := fun _ => 9) rfl hHS
  rw [sum_const,smul_eq_mul,hS3] at hHi
  have hDS := sum_sdiff (f := fun x => G.degree x) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hDS
  change (∑ x ∈ L, G.degree x) + (∑ x ∈ S, G.degree x) = ∑ x ∈ A, G.degree x at hDS
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + Q.card =
    2 * (67 - A.card) + ∑ x ∈ O, (ordinaryContacts G A x - 2) at hLedger
  have hLower : 18 + E ≤ Q.card := by omega
  have hSbound (a : Fin 67) (ha : a ∈ S) : (fiber G A O a).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hxP := fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyP := fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hadj : G.Adj x y := by
      by_contra hn
      exact (hPair a (mem_inter.mp ha).1 x y hxP hyP hne hn).1 (mem_inter.mp ha).2
    exact ((hPure a ha).1 x hxP.2.1.symm).2 ⟨y,hyP.2.1,hadj.symm⟩
  have hRsub (a : Fin 67) (ha : a ∈ L) : fiber G A (H \ A) a ⊆ fiber G A R a := by
    intro x hx
    obtain ⟨hxH,hContact⟩ := mem_filter.mp hx
    obtain ⟨hxH,hxA⟩ := mem_sdiff.mp hxH
    have hPriv := fiber_private hx hxA
    have hxne : x ≠ u := by
      intro h
      subst x
      have hOne := congrArg Finset.card hContact
      rw [card_singleton] at hOne
      change ordinaryContacts G A u = 1 at hOne
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hxne,mem_sdiff.mpr ⟨hxH,hxA⟩⟩,
      ⟨a,ha,hPriv⟩⟩,hContact⟩
  have hLbound (a : Fin 67) (ha : a ∈ L) :
      2 * (fiber G A O a).card ≤ 4 + (fiber G A R a).card := by
    let P := fiber G A (lows H \ A) a
    let V := fiber G A (H \ A) a
    have hSlot := rank_eleven_six_spoke_nine_six_low_slot_linear_budget c hH hAlpha hSp hGrade
      hu hu9 hu6 (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
    change 2 * (P.card + V.card) ≤ 4 + V.card at hSlot
    have hSub : fiber G A O a ⊆ P ∪ V := by
      intro x hx
      obtain ⟨hxO,hxContact⟩ := mem_filter.mp hx
      obtain ⟨_,hxA⟩ := mem_sdiff.mp hxO
      by_cases hxH : x ∈ H
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH,hxA⟩,hxContact⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,hxA⟩,hxContact⟩)
    have hC := (card_le_card hSub).trans (card_union_le _ _)
    have hR := card_le_card (hRsub a ha)
    change V.card ≤ (fiber G A R a).card at hR
    omega
  have hUppL := sum_le_sum hLbound
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hL6] at hUppL
  have hUppS := sum_le_sum hSbound
  rw [sum_const,smul_eq_mul,mul_one,hS3] at hUppS
  have hPart := sum_sdiff (f := fun a => (fiber G A O a).card) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,sum_fiber_sizes] at hPart
  change (∑ x ∈ L, (fiber G A O x).card) + (∑ x ∈ S, (fiber G A O x).card) = Q.card at hPart
  have hCountR := sum_le_sum_of_subset_of_nonneg (sdiff_subset : L ⊆ A)
    (f := fun a => (fiber G A R a).card) (fun _ _ _ => Nat.zero_le _)
  rw [sum_fiber_sizes] at hCountR
  change (∑ a ∈ L, (fiber G A R a).card) ≤ (oneContact G A R).card at hCountR
  have hRC : (oneContact G A R).card ≤ R.card := card_le_card (filter_subset _ _)
  have hBound : 2 * Q.card ≤ 30 + R.card := by omega
  have hR6 : 6 ≤ R.card := by omega
  let D := W \ R
  have hRD : R ⊆ W := filter_subset _ _
  have hD : D.card + R.card = 9 := by
    change (W \ R).card + R.card = 9
    rw [card_sdiff_add_card_eq_card hRD,hW9]
  have hD3 : D.card ≤ 3 := by omega
  have hCuts (s : Fin 67) (hs : s ∈ S) : bareContacts G D s + 1 + spokes G H s = 9 := by
    obtain ⟨hsA,hsH⟩ := mem_inter.mp hs
    have hus := (mem_filter.mp hsA).2
    have hsu : Bare G s u := ⟨hus.1.symm,fun ⟨z,hzs,hzu⟩ => hus.2 ⟨z,hzu,hzs⟩⟩
    have he : H.filter (Bare G s) = insert u (D.filter (Bare G s)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxH,hxs⟩ := mem_filter.mp hx
        by_cases hxU : x = u
        · exact mem_insert.mpr (Or.inl hxU)
        have hxA : x ∉ A := fun h => hA hsA h hxs.1.ne hxs.1
        have hxW : x ∈ W := mem_erase.mpr ⟨hxU,mem_sdiff.mpr ⟨hxH,hxA⟩⟩
        have hxR : x ∉ R := by
          intro h
          obtain ⟨a,ha,hPriv⟩ := (mem_filter.mp h).2
          exact hPriv.2.2 s hsA (fun h => (mem_sdiff.mp ha).2 (h ▸ hsH)) hxs.1.symm
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxW,hxR⟩,hxs⟩)
      · intro hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hu,hsu⟩
        · obtain ⟨hxD,hxs⟩ := mem_filter.mp hx
          have hxH := (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hxD).1).2).1
          exact mem_filter.mpr ⟨hxH,hxs⟩
    have huF : u ∉ D.filter (Bare G s) := fun h =>
      (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) s
    rw [h2] at h1
    change (H.filter (Bare G s)).card + _ = _ at h1
    rw [he,card_insert_of_notMem huF,(hPure s hs).2] at h1
    exact h1
  have hD2 : 2 ≤ D.card := by
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc := hCuts s hs
    have hs6 := hAllSix s hs
    have hContacts : 2 ≤ bareContacts G D s := by omega
    exact hContacts.trans (card_le_card (filter_subset _ _))
  have hR7 : R.card ≤ 7 := by omega
  have hQ18 : Q.card = 18 := by omega
  have hE0 : E = 0 := by omega
  have hLow15 : (∑ a ∈ L, (fiber G A O a).card) = 15 := by
    have hPart' := hPart
    have hUpperHi' := hUppS
    have hUpperLo' := hUppL
    have hSlotHi' := hCountR.trans hRC
    have hSlotHi7 : (∑ a ∈ L, (fiber G A R a).card) ≤ 7 := hSlotHi'.trans hR7
    omega
  have hSlotLow : 6 ≤ (∑ a ∈ L, (fiber G A R a).card) := by
    have h := hUppL
    rw [hLow15] at h
    omega
  have hSlotHigh : (∑ a ∈ L, (fiber G A R a).card) ≤ 7 := by
    exact (hCountR.trans hRC).trans hR7
  have hOneEq : oneContact G A R = R := by
    ext x
    constructor
    · intro hx
      exact (mem_filter.mp hx).1
    · intro hxR
      obtain ⟨a,ha,hPriv⟩ := (mem_filter.mp hxR).2
      apply mem_filter.mpr
      refine ⟨hxR, ?_⟩
      have hContacts : A.filter (G.Adj x) = {a} := by
        ext y
        constructor
        · intro hy
          obtain ⟨hyA,hyAdj⟩ := mem_filter.mp hy
          by_cases hya : y = a
          · simp [hya]
          · exact False.elim (hPriv.2.2 y hyA hya hyAdj)
        · intro hy
          have : y = a := mem_singleton.mp hy
          subst y
          exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hPriv.2.1⟩
      change (A.filter (G.Adj x)).card = 1
      rw [hContacts]
      simp
  have hSfiber (a : Fin 67) (ha : a ∈ S) : fiber G A R a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxR,hxContact⟩ := mem_filter.mp hx
    obtain ⟨b,hb,hPriv⟩ := (mem_filter.mp hxR).2
    have hba : b ≠ a := by
      intro heq
      subst b
      exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
    exact hPriv.2.2 a (mem_inter.mp ha).1 hba.symm (fiber_contact hx).2
  have hFiberSplit := sum_sdiff (f := fun a => (fiber G A R a).card)
    (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hFiberSplit
  change (∑ a ∈ L, (fiber G A R a).card) +
      (∑ a ∈ S, (fiber G A R a).card) =
      ∑ a ∈ A, (fiber G A R a).card at hFiberSplit
  have hFiberSzero : (∑ a ∈ S, (fiber G A R a).card) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [hSfiber a ha]
    simp
  have hSumAll := sum_fiber_sizes G A R
  have hSumR : (∑ a ∈ L, (fiber G A R a).card) = R.card := by
    rw [hFiberSzero,hSumAll,hOneEq] at hFiberSplit
    simpa using hFiberSplit
  exact ⟨hQ18,hE0,hR6,hR7,hLow15,hSlotLow,hSlotHigh,⟨hLbound,hSumR⟩⟩

open Classical in
theorem rank_eleven_all_old_six_slot_slack_classification
    {α : Type} [DecidableEq α] (L : Finset α) (p q : α → ℕ)
    (hL : L.card = 6)
    (hBound : ∀ a ∈ L, 2 * p a ≤ 4 + q a)
    (hp : (∑ a ∈ L, p a) = 15)
    (hqLow : 6 ≤ (∑ a ∈ L, q a)) (hqHigh : (∑ a ∈ L, q a) ≤ 7) :
    ((∑ a ∈ L, q a) = 6 ∧ ∀ a ∈ L, 2 * p a = 4 + q a) ∨
    ((∑ a ∈ L, q a) = 7 ∧ ∃ a ∈ L,
      2 * p a + 1 = 4 + q a ∧
      ∀ b ∈ L, b ≠ a → 2 * p b = 4 + q b) := by
  let d (a : α) := 4 + q a - 2 * p a
  have hd (a : α) (ha : a ∈ L) : d a + 2 * p a = 4 + q a := by
    have hb := hBound a ha
    dsimp [d]
    omega
  have hsum : (∑ a ∈ L, d a) + 2 * (∑ a ∈ L, p a) =
      4 * L.card + (∑ a ∈ L, q a) := by
    calc
      _ = ∑ a ∈ L, (d a + 2 * p a) := by rw [sum_add_distrib, ← mul_sum]
      _ = ∑ a ∈ L, (4 + q a) := by
        apply sum_congr rfl
        intro a ha
        exact hd a ha
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hDlo : 0 ≤ ∑ a ∈ L, d a := by
    exact sum_nonneg fun a ha => Nat.zero_le _
  have hDhi : ∑ a ∈ L, d a ≤ 1 := by
    have h := hsum
    rw [hL,hp] at h
    omega
  by_cases hq6 : (∑ a ∈ L, q a) = 6
  · left
    refine ⟨hq6, ?_⟩
    have hD0 : (∑ a ∈ L, d a) = 0 := by
      have h := hsum
      rw [hL,hp,hq6] at h
      omega
    intro a ha
    have hsingle := single_le_sum (s := L) (f := d) (fun _ _ => Nat.zero_le _) ha
    have hda : d a = 0 := by omega
    have hb := hBound a ha
    have h := hd a ha
    rw [hda] at h
    omega
  · right
    have hq7 : (∑ a ∈ L, q a) = 7 := by omega
    refine ⟨hq7, ?_⟩
    have hD1 : (∑ a ∈ L, d a) = 1 := by
      have h := hsum
      rw [hL,hp,hq7] at h
      omega
    have hExists : ∃ a ∈ L, 0 < d a := by
      by_contra hn
      push Not at hn
      have hZero : (∑ a ∈ L, d a) = 0 := by
        apply sum_eq_zero
        intro a ha
        have hna := hn a ha
        omega
      omega
    obtain ⟨a,ha,hdaPos⟩ := hExists
    have hSingle := single_le_sum (s := L) (f := d) (fun _ _ => Nat.zero_le _) ha
    have hda : d a = 1 := by omega
    refine ⟨a,ha,?_,?_⟩
    · have h := hd a ha
      rw [hda] at h
      omega
    · intro b hb hba
      have hRest : (∑ x ∈ L.erase a, d x) = 0 := by
        have he := sum_erase_add L d ha
        rw [hD1,hda] at he
        omega
      have hbErase : b ∈ L.erase a := mem_erase.mpr ⟨hba,hb⟩
      have hbSingle := single_le_sum (s := L.erase a) (f := d)
        (fun _ _ => Nat.zero_le _) hbErase
      have hdb : d b = 0 := by omega
      have h := hd b hb
      rw [hdb] at h
      omega

#print axioms rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
#print axioms rank_eleven_all_old_six_slot_slack_classification
end Erdos151.Order67