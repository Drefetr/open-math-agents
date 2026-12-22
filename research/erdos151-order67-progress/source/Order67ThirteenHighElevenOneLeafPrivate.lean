import Order67ThirteenHighElevenOneStarCap
import Order67DominatingEightPrivate
import Order67AtMostFiveHighCommon
import Order67NormalForm

/-! The full star leaves too few private vertices at its seven low anchors and its centre. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts fiber fiber_contact fiber_private oneContact sum_fiber_sizes fiber_card_le_two)

open Classical in
theorem rank_eleven_one_eight_small_star_leaf_private_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp2 : spokes G H p ≤ 2) (hs : s ∈ H.filter (Bare G p)) (hs7 : spokes G H s = 7)
    (hNear : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 9 →
      (J ∩ H).card ≤ 2 → 6 ≤ bareContacts G (J \ H) s → OrdinaryLocal G J) : False := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let X := (H \ insert p U) \ S
  obtain ⟨_,_,_,hX,_,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change X.card = spokes G H p at hX
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  let L := lows H
  let C := L.filter (Bare G s)
  let A := insert p C
  have hC7 : C.card = 7 := hs7
  have hC : G.IsIndepSet C := bareNeighbors_independent G L s
  have hpC : p ∉ C := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hp
  have hA : G.IsIndepSet A := indep_insert_of_misses hC fun x hx hpx =>
    hps.2 ⟨x,hpx.symm,(mem_filter.mp hx).2.1.symm⟩
  have hA8 : A.card = 8 := by rw [card_insert_of_notMem hpC,hC7]
  have hAH : A ∩ H = {p} := by
    ext x
    simp only [A,mem_inter,mem_insert,mem_singleton]
    refine ⟨?_,fun h => ⟨Or.inl h,h.symm ▸ hp⟩⟩
    rintro ⟨rfl | hx,hxH⟩
    · rfl
    · exact ((mem_sdiff.mp (mem_filter.mp hx).1).2 hxH).elim
  have hCountRet (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) s := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨hxL,hsx⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hsx⟩
  have hFullRet (J : Finset (Fin 67)) : C ⊆ J → p ∈ J → 8 ≤ bareContacts G J s := by
    intro hCJ hpJ
    have hSub : A ⊆ J.filter (Bare G s) := by
      intro x hx
      rcases mem_insert.mp hx with he | he
      · subst x
        exact mem_filter.mpr ⟨hpJ,hps.1.symm,fun ⟨z,hsz,hzp⟩ => hps.2 ⟨z,hzp,hsz⟩⟩
      · exact mem_filter.mpr ⟨hCJ he,(mem_filter.mp he).2⟩
    exact hA8 ▸ card_le_card hSub
  have hRawLower (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hn : J.card = 9)
      (hLoc : OrdinaryLocal G J) (r : ℕ) (hr : 1 ≤ r) (hRet : r ≤ bareContacts G J s) :
      52 + (r - 2) ≤ ∑ x ∈ J, bareDegree G x := by
    have hsJ : s ∉ J := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < bareContacts G J s by omega)
      have hAdj := (mem_filter.mp hx).2.1
      exact fun h => hJ h (mem_filter.mp hx).1 hAdj.ne hAdj
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
    have hf : 52 ≤ ElevenHighThirteen.effective G J :=
      effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc hn
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change _ = ElevenHighThirteen.effective G J + _ at hRaw
    omega
  have hRawUpper (J : Finset (Fin 67)) (hn : J.card = 9) (t b : ℕ)
      (ht : (J ∩ H).card ≤ t) (hb5 : 5 ≤ b)
      (hB : ∀ x ∈ J ∩ H, bareDegree G x ≤ b) :
      (∑ x ∈ J, bareDegree G x) ≤ 45 + (b - 5) * t := by
    have hHi := sum_le_sum hB
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hSum
    have hCard := card_sdiff_add_card_inter J H
    have he : b = 5 + (b - 5) := by omega
    have hCap := Nat.mul_le_mul_right (b - 5) ht
    calc
      _ ≤ (J \ H).card * 5 + (J ∩ H).card * b := by omega
      _ = 45 + (J ∩ H).card * (b - 5) := by
        nth_rw 1 [he]
        rw [Nat.mul_add,←add_assoc,←Nat.add_mul,hCard,hn]
      _ ≤ _ := by simpa [Nat.mul_comm] using Nat.add_le_add_left hCap 45
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hn
    have hJ := indep_insert_of_misses hA hn
    have hnJ : (insert x A).card = 9 := by rw [card_insert_of_notMem hx,hA8]
    have hSub : (insert x A) ∩ H ⊆ {x,p} := by
      intro y hy
      obtain ⟨hyA,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyA with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (hAH ▸ mem_inter.mpr ⟨h,hyH⟩)
    have ht : ((insert x A) ∩ H).card ≤ 2 := by
      have hh := (card_le_card hSub).trans (card_insert_le x ({p} : Finset (Fin 67)))
      simpa using hh
    have hKeep : C ⊆ C ∩ insert x A := fun y hy => mem_inter.mpr ⟨hy,mem_insert_of_mem (mem_insert_of_mem hy)⟩
    have hCkeep := (card_le_card hKeep).trans (hCountRet (insert x A))
    have hLoc := hNear _ hJ hnJ ht (by omega)
    have hRet := hFullRet (insert x A) (fun y hy => mem_insert_of_mem (mem_insert_of_mem hy))
      (mem_insert_of_mem (mem_insert_self _ _))
    have hLower := hRawLower _ hJ hnJ hLoc 8 (by decide) hRet
    have hUpper := hRawUpper _ hnJ 2 11 ht (by decide) (fun y _ =>
      (bare_degree_le_independence_number G y).trans_eq hAlpha)
    omega
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y)
      (hCase : a = p ∨ (x ∉ H ∧ y ∉ H)) : G.Adj x y := by
    by_contra hn
    let J := insert x (insert y (A.erase a))
    have hErase : G.IsIndepSet (A.erase a : Set (Fin 67)) :=
      fun _ hu _ hv => hA (mem_of_mem_erase hu) (mem_of_mem_erase hv)
    have hY := indep_insert_of_misses hErase (fun v hv => hy.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hn
      · exact hx.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hnJ : J.card = 9 := by
      dsimp [J]
      rw [card_insert_of_notMem (by simp [hxy,hx.1]),card_insert_of_notMem (fun h => hy.1 (mem_of_mem_erase h)),
        card_erase_of_mem ha,hA8]
    have hKeep : C.erase a ⊆ C ∩ J := by
      intro v hv
      obtain ⟨hne,hvC⟩ := mem_erase.mp hv
      exact mem_inter.mpr ⟨hvC,mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨hne,mem_insert_of_mem hvC⟩))⟩
    have hr := (card_le_card hKeep).trans (hCountRet J)
    have hLow : 6 ≤ bareContacts G (J \ H) s := by
      by_cases he : a ∈ C
      · rw [card_erase_of_mem he,hC7] at hr
        exact hr
      · rw [erase_eq_of_notMem he,hC7] at hr
        omega
    have ht : (J ∩ H).card ≤ 2 := by
      rcases hCase with h | ⟨hxH,hyH⟩
      · subst a
        have hSub : J ∩ H ⊆ {x,y} := by
          intro v hv
          obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert.mpr (Or.inl h)
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert_of_mem (mem_singleton.mpr h)
          have hm : v ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hvJ,hvH⟩
          exact ((mem_erase.mp hvJ).1 (mem_singleton.mp (hAH ▸ hm))).elim
        have hh := card_le_card hSub
        rwa [card_pair hxy] at hh
      · have hSub : J ∩ H ⊆ ({p} : Finset (Fin 67)) := by
          intro v hv
          obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with h | hvJ
          · exact (hxH (h ▸ hvH)).elim
          rcases mem_insert.mp hvJ with h | hvJ
          · exact (hyH (h ▸ hvH)).elim
          exact hAH ▸ mem_inter.mpr ⟨mem_of_mem_erase hvJ,hvH⟩
        have hh := card_le_card hSub
        rw [card_singleton] at hh
        omega
    have hLoc := hNear _ hJ hnJ ht hLow
    have hR0 := card_le_card (filter_subset_filter (Bare G s) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) s ≤ bareContacts G J s at hR0
    have hLower := hRawLower _ hJ hnJ hLoc 6 (by decide) (by omega)
    have hUpper : (∑ v ∈ J, bareDegree G v) ≤ 53 := by
      rcases hCase with he | ⟨hxH,hyH⟩
      · have hh (v : Fin 67) (hv : v ∈ J ∩ H) : bareDegree G v ≤ 9 := by
          obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
          have hva : G.Adj v p := by
            rcases mem_insert.mp hvJ with h | h
            · subst v; exact he ▸ hx.2.1
            rcases mem_insert.mp h with h' | h'
            · subst v; exact he ▸ hy.2.1
            have hvP := mem_singleton.mp (hAH ▸ mem_inter.mpr ⟨mem_of_mem_erase h',hvH⟩)
            exact False.elim ((mem_erase.mp h').1 (he.symm ▸ hvP))
          exact rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 ((hAdj v hvH).mp hva.symm)
        exact hRawUpper _ hnJ 2 9 ht (by decide) hh
      · have ht1 : (J ∩ H).card ≤ 1 := by
          have hSub : J ∩ H ⊆ ({p} : Finset (Fin 67)) := by
            intro v hv
            obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
            rcases mem_insert.mp hvJ with h | hvJ
            · exact (hxH (h ▸ hvH)).elim
            rcases mem_insert.mp hvJ with h | hvJ
            · exact (hyH (h ▸ hvH)).elim
            exact hAH ▸ mem_inter.mpr ⟨mem_of_mem_erase hvJ,hvH⟩
          simpa using card_le_card hSub
        have hh := hRawUpper _ hnJ 1 11 ht1 (by decide) (fun y _ =>
          (bare_degree_le_independence_number G y).trans_eq hAlpha)
        omega
    omega
  let W := univ \ A
  have hpIn : p ∈ A := mem_insert_self _ _
  have hOut (X : Finset (Fin 67)) (hX : X ⊆ W) (a x : Fin 67) (hx : x ∈ fiber G A X a) : x ∉ A :=
    (mem_sdiff.mp (hX (mem_filter.mp hx).1)).2
  have hPCap : (fiber G A W p).card ≤ 2 := by
    apply fiber_card_le_two c.fourFree
    intro x hx y hy hxy
    exact hPair p hpIn x y (fiber_private hx (hOut W Subset.rfl p x hx))
      (fiber_private hy (hOut W Subset.rfl p y hy)) hxy (Or.inl rfl)
  let WL := L \ A
  have hWL : WL ⊆ W := fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have hCL (a : Fin 67) (ha : a ∈ C) : (fiber G A WL a).card ≤ 2 := by
    apply fiber_card_le_two c.fourFree
    intro x hx y hy hxy
    have hxL : x ∈ L := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hyL : y ∈ L := (mem_sdiff.mp (mem_filter.mp hy).1).1
    exact hPair a (mem_insert_of_mem ha) x y (fiber_private hx (hOut WL hWL a x hx))
      (fiber_private hy (hOut WL hWL a y hy)) hxy (Or.inr ⟨(mem_sdiff.mp hxL).2,(mem_sdiff.mp hyL).2⟩)
  have hCover (a : Fin 67) (ha : a ∈ C) :
      fiber G A W a ⊆ fiber G A WL a ∪ fiber G A (U ∪ X) a := by
    intro x hx
    obtain ⟨hxW,hRow⟩ := mem_filter.mp hx
    have hxA : x ∉ A := (mem_sdiff.mp hxW).2
    by_cases hxH : x ∈ H
    · have hxUX : x ∈ U ∪ X := by
        by_cases hxU : x ∈ U
        · exact mem_union_left _ hxU
        · have hxp : x ≠ p := fun h => hxA (h.symm ▸ hpIn)
          have hxS : x ∉ S := fun h =>
            (fiber_private hx hxA).2.2 p hpIn (fun he => hpC (he.symm ▸ ha)) (mem_filter.mp h).2.1.symm
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
            fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hxUX,hRow⟩)
    · have hxWL : x ∈ WL := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,hxA⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hxWL,hRow⟩)
  have hSum (a : Fin 67) (ha : a ∈ C) :
      (fiber G A W a).card ≤ 2 + (fiber G A (U ∪ X) a).card := by
    have hh := (card_le_card (hCover a ha)).trans (card_union_le _ _)
    have := hCL a ha
    omega
  have hUU := sum_le_sum_of_subset_of_nonneg (f := fun a => (fiber G A (U ∪ X) a).card)
    (subset_insert p C) (fun _ _ _ => Nat.zero_le _)
  rw [sum_fiber_sizes] at hUU
  change (∑ a ∈ C, (fiber G A (U ∪ X) a).card) ≤ (oneContact G A (U ∪ X)).card at hUU
  have hU3 : (oneContact G A (U ∪ X)).card ≤ 3 := by
    have he := (card_le_card (filter_subset _ _ : oneContact G A (U ∪ X) ⊆ U ∪ X)).trans
      (card_union_le _ _)
    change (oneContact G A (U ∪ X)).card ≤ U.card + X.card at he
    change U.card = 1 at hOne
    omega
  have hBig := sum_le_sum hSum
  rw [sum_add_distrib,sum_const,smul_eq_mul,hC7] at hBig
  have hAcount := sum_fiber_sizes G A W
  change (∑ a ∈ insert p C, (fiber G A W a).card) = _ at hAcount
  rw [sum_insert hpC] at hAcount
  have hPriv : (oneContact G A W).card ≤ 19 := by omega
  have hNoSafe : ¬ ∃ X : Finset (Fin 67), 14 ≤ X.card ∧ Safe G X :=
    fun ⟨X,hSize,hSafe⟩ => by have := c.no14 X hSafe; omega
  have hDeg (v : Fin 67) : G.degree v ≤ 13 := degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe v
  have hpDeg : G.degree p = 11 := by
    have he : G.neighborFinset p = ManyHigh.bareRow G p := by
      ext x
      simp only [mem_neighborFinset,ManyHigh.bareRow,mem_filter,mem_univ,true_and]
      exact ⟨rank_eleven_grade_eleven_pure hAlpha hp11 x,fun h => h.1⟩
    rw [←card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card p,hp11]
  have hDegSum := sum_le_sum (s := C) (g := fun _ => 13) (fun x _ => hDeg x)
  rw [sum_const,smul_eq_mul,hC7] at hDegSum
  have hsA : s ∉ A := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hps.1.ne h.symm
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2 hsH
  have hCenter (x : Fin 67) (hx : x ∈ A) : G.Adj s x := by
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ hps.1.symm
    · exact (mem_filter.mp h).2.1
  have hContacts : ordinaryContacts G A s = 8 := by
    change (A.filter (G.Adj s)).card = 8
    rw [filter_eq_self.mpr hCenter,hA8]
  have hEx := single_le_sum (s := W) (f := fun v => ordinaryContacts G A v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsA⟩)
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A W).card =
    2 * (67 - A.card) + ∑ v ∈ W, (ordinaryContacts G A v - 2) at hLedger
  have hAdeg : (∑ x ∈ A, G.degree x) = G.degree p + ∑ x ∈ C, G.degree x := sum_insert hpC
  omega

#print axioms rank_eleven_one_eight_small_star_leaf_private_impossible
end Erdos151.Order67
