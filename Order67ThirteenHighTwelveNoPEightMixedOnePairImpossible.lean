import Order67ThirteenHighTwelveNoPEightMixedOnePairDiscarded
import Order67ThirteenHighTwelveNoPEightMixedOnePairPurity

/-! The two doubles and two singles overload the discarded lows of a double leaf. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_one_pair_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM2 : (noPEightPairMembers G H).card = 2) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let M := noPEightPairMembers G H
  let D := X.filter fun p => (L p).card = 2
  let S := X.filter fun p => (L p).card = 1
  obtain ⟨z,hzX,hzEq,hS2,hD2,_,_⟩ := rank_twelve_no_p_eight_one_pair_centers ctx hH hAlpha hP h8 hI0 hM2
  obtain ⟨A,B,hAB,hDE⟩ := card_eq_two.mp (show D.card = 2 from hD2)
  obtain ⟨C,E,hCE,hSE⟩ := card_eq_two.mp (show S.card = 2 from hS2)
  obtain ⟨hAX,hA2⟩ := mem_filter.mp (show A ∈ D from hDE.symm ▸ mem_insert_self _ _)
  obtain ⟨hBX,hB2⟩ := mem_filter.mp (show B ∈ D from hDE.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hCX,hC1⟩ := mem_filter.mp (show C ∈ S from hSE.symm ▸ mem_insert_self _ _)
  obtain ⟨hEX,hE1⟩ := mem_filter.mp (show E ∈ S from hSE.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hzZ : z ∈ X.filter (fun q => (L q).card = 0) := hzEq.symm ▸ mem_singleton_self z
  have hz0 := (mem_filter.mp hzZ).2
  have hPure := rank_twelve_no_p_eight_one_pair_all_pure ctx hH hAlpha hP h8 hI0 hM2
  have hAttach := rank_twelve_no_p_eight_one_pair_attachment ctx hH hAlpha hP h8 hM2 z hzX hzEq ⟨A,hAX,hA2⟩
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (L A).card by omega)
  obtain ⟨huU,hAu⟩ := mem_filter.mp hu
  obtain ⟨v,w,hvw,hV⟩ := card_eq_two.mp (show (L B).card = 2 from hB2)
  have hv : v ∈ L B := hV.symm ▸ mem_insert_self _ _
  have hw : w ∈ L B := hV.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hvU,hBv⟩ := mem_filter.mp hv
  obtain ⟨hwU,hBw⟩ := mem_filter.mp hw
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (L C).card by omega)
  obtain ⟨hcU,hCc⟩ := mem_filter.mp hc
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (L E).card by omega)
  obtain ⟨heU,hEe⟩ := mem_filter.mp he
  have hNe {p q : Fin 67} (h : (L p).card ≠ (L q).card) : p ≠ q :=
    fun he => h (congrArg (fun t => (L t).card) he)
  have hAC : A ≠ C := hNe (by omega)
  have hAE : A ≠ E := hNe (by omega)
  have hAz : A ≠ z := hNe (by omega)
  have hBC : B ≠ C := hNe (by omega)
  have hBE : B ≠ E := hNe (by omega)
  have hBz : B ≠ z := hNe (by omega)
  have hCz : C ≠ z := hNe (by omega)
  have hEz : E ≠ z := hNe (by omega)
  have hLeafNe {x y p q : Fin 67} (hx : x ∈ L p) (hy : y ∈ L q) (hp : p ∈ X) (hq : q ∈ X)
      (hpq : p ≠ q) : x ≠ y := fun h => Finset.disjoint_left.mp
    (no_p_mixed_leaves_disjoint ctx hH hAlpha hP (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 hpq) hx (h.symm ▸ hy)
  have huv := hLeafNe hu hv hAX hBX hAB
  have huw := hLeafNe hu hw hAX hBX hAB
  have huc := hLeafNe hu hc hAX hCX hAC
  have hue := hLeafNe hu he hAX hEX hAE
  have hvc := hLeafNe hv hc hBX hCX hBC
  have hve := hLeafNe hv he hBX hEX hBE
  have hwc := hLeafNe hw hc hBX hCX hBC
  have hwe := hLeafNe hw he hBX hEX hBE
  have hce := hLeafNe hc he hCX hEX hCE
  have hDis {p q : Fin 67} (hp : p ∈ X) (hq : q ∈ U) : p ≠ q :=
    fun he => (mem_sdiff.mp hp).2 (he.symm ▸ hq)
  let f : Fin 8 → Fin 67 := ![B,C,E,z,v,w,c,e]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp [f,hBC,hBE,hBz,hBz.symm,hCE,hCz,hCz.symm,hEz,hEz.symm,hvw,hvc,hve,hwc,hwe,hce,
      hDis hBX hvU,hDis hBX hwU,hDis hBX hcU,hDis hBX heU,
      hDis hCX hvU,hDis hCX hwU,hDis hCX hcU,hDis hCX heU,
      hDis hEX hvU,hDis hEX hwU,hDis hEX hcU,hDis hEX heU,
      hDis hzX hvU,hDis hzX hwU,hDis hzX hcU,hDis hzX heU,eq_comm]
  have hfH : ∀ i, f i ∈ H := by
    intro i
    fin_cases i
    all_goals simp [f,(mem_sdiff.mp hBX).1,(mem_sdiff.mp hCX).1,(mem_sdiff.mp hEX).1,
      (mem_sdiff.mp hzX).1,hUH hvU,hUH hwU,hUH hcU,hUH heU]
  have hfU : ∀ i, f i ≠ u := by
    intro i
    fin_cases i
    all_goals simp [f,hDis hBX huU,hDis hCX huU,hDis hEX huU,hDis hzX huU,huv.symm,huw.symm,huc.symm,hue.symm]
  have hfA : ∀ i, f i ≠ A := by
    intro i
    fin_cases i
    all_goals simp [f,hAB.symm,hAC.symm,hAE.symm,hAz.symm,
      (hDis hAX hvU).symm,(hDis hAX hwU).symm,(hDis hAX hcU).symm,(hDis hAX heU).symm]
  have hDT (a t : Fin 67) (ha : a ∈ X) (ha2 : (L a).card = 2) (ht : t ∈ L a) :
      ∃ K : EightMixedProbe G H t a, (K.anchors ∩ U).card = 5 ∧ K.anchors ∩ X = {a,z} ∧
        H.filter (Bare G a) = L a ∧ ∀ b ∈ X, b ≠ a → L b ⊆ K.anchors := by
    obtain ⟨haH,haU⟩ := mem_sdiff.mp ha
    have ha8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have hta : Bare G t a := flipBare (mem_filter.mp ht).2
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 ha ht
    obtain ⟨hFive,_,_,hRow,q,hq,hq0,hT,_,_⟩ :=
      K.one_pair_double_constraints ctx hH hAlpha hP h8 htH ht8 haH ha8 hta hM2 ha2
    have hqz : q = z := mem_singleton.mp (hzEq ▸ mem_filter.mpr ⟨mem_of_mem_erase hq,hq0⟩)
    subst q
    have hO := (K.five_companion_leaf_count ctx hH hAlpha hP h8 htH ht8 haH ha8 hta hFive hq hT).1
    refine ⟨K,hFive,hT,hRow,?_⟩
    intro b hb hba y hy
    have hbH := (mem_sdiff.mp hb).1
    have hb8 : spokes G H b ≠ 8 := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbH,h⟩)
    have hyNoA : y ∉ L a := fun h => Finset.disjoint_left.mp
      (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hbH haH hba) hy h
    have hyNoZ : y ∉ L z := by rw [show L z = ∅ from card_eq_zero.mp hz0]; simp
    have hyNoM : y ∉ M := fun h => Finset.disjoint_left.mp
      (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hbH hb8) hy h
    by_contra hyJ
    have hyO : y ∈ U \ K.anchors := mem_sdiff.mpr ⟨(mem_filter.mp hy).1,hyJ⟩
    rcases mem_union.mp (hO ▸ hyO) with h | h
    · exact (mem_union.mp h).elim hyNoA hyNoZ
    · exact hyNoM (mem_sdiff.mp h).1
  have hST (a t : Fin 67) (ha : a ∈ X) (ha1 : (L a).card = 1) (ht : t ∈ L a) :
      ∃ K : EightMixedProbe G H t a, ∀ b ∈ X, (L b).card = 2 → L b ⊆ K.anchors := by
    obtain ⟨haH,haU⟩ := mem_sdiff.mp ha
    have ha8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have hta : Bare G t a := flipBare (mem_filter.mp ht).2
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 ha ht
    exact ⟨K,K.one_pair_single_keeps_doubles ctx hH hAlpha hP h8 htH ht8 haH ha8 hta hM2 ha1⟩
  obtain ⟨K,hFive,hKX,hRow,hKeep⟩ := hDT A u hAX hA2 hu
  obtain ⟨Kb,_,hKbX,_,hKeepB⟩ := hDT B v hBX hB2 hv
  obtain ⟨Kc,hKeepC⟩ := hST C c hCX hC1 hc
  obtain ⟨Ke,hKeepE⟩ := hST E e hEX hE1 he
  have hAH := (mem_sdiff.mp hAX).1
  have huH := hUH huU
  have hu8 := (mem_filter.mp huU).2
  have hNoX (p : Fin 67) (hp : p ∈ X) : ¬ G.Adj A p := by
    intro h
    have hpRow : p ∈ H.filter (Bare G A) := mem_filter.mpr ⟨(mem_sdiff.mp hp).1,(hPure A hAH).2 p h⟩
    rw [hRow] at hpRow
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hpRow).1
  have hNoLeaf {x q : Fin 67} (hx : x ∈ L q) (hq : q ∈ X) (haq : A ≠ q) : ¬ G.Adj A x := by
    intro h
    have hxL : x ∈ L A := hRow ▸ mem_filter.mpr ⟨hUH (mem_filter.mp hx).1,(hPure A hAH).2 x h⟩
    exact Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hAH (mem_sdiff.mp hq).1 haq) hxL hx
  have hMiss : ∀ i, ¬ G.Adj A (f i) := by
    intro i
    fin_cases i
    · exact hNoX B hBX
    · exact hNoX C hCX
    · exact hNoX E hEX
    · exact hNoX z hzX
    · exact hNoLeaf hv hBX hAB
    · exact hNoLeaf hw hBX hAB
    · exact hNoLeaf hc hCX hAC
    · exact hNoLeaf he hEX hAE
  have hCaps {j a : Fin 67} (haH : a ∈ H) (hja : Bare G j a)
      (K' : EightMixedProbe G H j a) : ∀ l, l ≠ j → bareContacts G K'.anchors l ≤ 2 :=
    (K'.grade_nine_terminal ctx hAlpha haH hja (fun x hx => (hPure x (mem_inter.mp hx).2).1.le)).2
  have hCap := hCaps hAH (flipBare hAu) K
  have hCapB := hCaps (mem_sdiff.mp hBX).1 (flipBare hBv) Kb
  have hCapC := hCaps (mem_sdiff.mp hCX).1 (flipBare hCc) Kc
  have hCapE := hCaps (mem_sdiff.mp hEX).1 (flipBare hEe) Ke
  have hTargetCut (x : Fin 67) (hx : x ∈ X) (hxA : x ≠ A) (hxz : x ≠ z) :
      2 ≤ bareContacts G (K.anchors ∩ H) x := by
    have hxJ : x ∉ K.anchors := fun h => by
      have hh : x ∈ K.anchors ∩ X := mem_inter.mpr ⟨h,hx⟩
      rw [hKX] at hh
      exact (mem_insert.mp hh).elim hxA (fun he => hxz (mem_singleton.mp he))
    have hh := (K.five_spokes_and_columns hFive).2 x
      (mem_erase.mpr ⟨hDis hx huU,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hxJ⟩⟩)
    change (if x ∈ U then 1 else 2) ≤ _ at hh
    rwa [if_neg (show x ∉ U from (mem_sdiff.mp hx).2)] at hh
  have hSel (i : Fin 8) (hi : i ∈ ({3,4,5,6,7} : Finset (Fin 8))) : f i ∈ K.anchors := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact (mem_inter.mp (show z ∈ K.anchors ∩ X from hKX.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    · exact hKeep B hBX hAB.symm hv
    · exact hKeep B hBX hAB.symm hw
    · exact hKeep C hCX hAC.symm hc
    · exact hKeep E hEX hAE.symm he
  have hSelB (i : Fin 8) (hi : i ∈ ({0,3,6,7} : Finset (Fin 8))) : f i ∈ Kb.anchors := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Kb.center_selected
    · exact (mem_inter.mp (show z ∈ Kb.anchors ∩ X from hKbX.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    · exact hKeepB C hCX hBC.symm hc
    · exact hKeepB E hEX hBE.symm he
  have hSelC (i : Fin 8) (hi : i ∈ ({1,4,5} : Finset (Fin 8))) : f i ∈ Kc.anchors := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Kc.center_selected
    · exact hKeepC B hBX hB2 hv
    · exact hKeepC B hBX hB2 hw
  have hSelE (i : Fin 8) (hi : i ∈ ({2,4,5} : Finset (Fin 8))) : f i ∈ Ke.anchors := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Ke.center_selected
    · exact hKeepE B hBX hB2 hv
    · exact hKeepE B hBX hB2 hw
  have hMeet (i : Fin 8) : ∃ x ∈ ((lows H).filter (Bare G u)) \ K.anchors, Bare G x (f i) := by
    apply K.pure_witness_meets_discarded ctx hH hAlpha hP huH hu8 hAH (flipBare hAu) (hfH i) (hfA i)
      (hMiss i) (hPure _ (hfH i)).2 (hCap _ (hfU i))
    fin_cases i
    · exact Or.inr (hTargetCut B hBX hAB.symm hBz)
    · exact Or.inr (hTargetCut C hCX hAC.symm hCz)
    · exact Or.inr (hTargetCut E hEX hAE.symm hEz)
    all_goals exact Or.inl (hSel _ (by decide))
  exact K.one_pair_named_low_masks Kb Kc Ke hu8 hf hfU hMeet hSel hSelB hSelC hSelE
    (hKeepB A hAX hAB hu) (hKeepC A hAX hA2 hu) (hKeepE A hAX hA2 hu)
    (fun l hl => hCap l (fun h => hl (h.symm ▸ huH)))
    (fun l hl => hCapB l (fun h => hl (h.symm ▸ hUH hvU)))
    (fun l hl => hCapC l (fun h => hl (h.symm ▸ hUH hcU)))
    (fun l hl => hCapE l (fun h => hl (h.symm ▸ hUH heU)))
    hBv hBw (flipBare (hAttach C hCX hC1)) (flipBare (hAttach E hEX hE1)) hCc hEe

#print axioms rank_twelve_no_p_eight_one_pair_impossible
end Erdos151.Order67
