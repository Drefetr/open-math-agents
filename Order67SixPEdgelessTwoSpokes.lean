import Order67SixPEdgelessExterior
import Order67SixPIsolateTerminalLowCap
import Order67SevenPDisjointCapacityAudit

/-! The two-spoke contradiction for three twin groups. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs exclusiveLows bare_row_card)

open Classical in
theorem six_P_edgeless_two_spoke_contradiction
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H, ¬ Bare G a b)
    {u v w t : Fin 67} (hu : u ∈ eightTenHighs G H) (hv : v ∈ eightTenHighs G H)
    (hw : w ∈ eightTenHighs G H) (ht : t ∈ eightTenHighs G H)
    (hvu : v ≠ u) (hwu : w ≠ u) (hvw : v ≠ w)
    (hTwin : H.filter (Bare G w) = H.filter (Bare G v))
    (hPairs : Disjoint (H.filter (Bare G u)) (H.filter (Bare G v)))
    (T : EightTenThirteenTerminal G H t I) (huI : u ∈ I) (hvI : v ∈ I) (hwI : w ∈ I) :
    False := by
  let C := bareRow G u \ H
  let E := exclusiveLows G H u
  let P := eightTenHighs G H
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z, hza, hzb⟩⟩
  have missingRow (x : Fin 67) (hx : x ∈ P) : x ∉ bareRow G u :=
    fun h => hEdgeless u hu x hx (mem_filter.mp h).2
  obtain ⟨a, ha, hva⟩ := nonexclusive_spoke_of_disjoint_high_pairs
    hG hNo14 hH hLow hSpokes hAlpha.le hu hv hvu (missingRow v hv) hPairs
  have hPairsW : Disjoint (H.filter (Bare G u)) (H.filter (Bare G w)) := hTwin.symm ▸ hPairs
  obtain ⟨b, hb, hwb⟩ := nonexclusive_spoke_of_disjoint_high_pairs
    hG hNo14 hH hLow hSpokes hAlpha.le hu hw hwu (missingRow w hw) hPairsW
  have hab : a ≠ b := by
    intro e
    subst b
    have haC : a ∈ C := (mem_sdiff.mp ha).1
    have haH := (mem_sdiff.mp haC).2
    have hua := (mem_filter.mp (mem_sdiff.mp haC).1).2
    have haI : a ∉ I := fun h => T.independent huI h hua.1.ne hua.1
    have hCap := six_P_isolate_terminal_low_cap hG hNo14 hH hLow hSpokes hAlpha hQ
      ht (hEdgeless t ht) T haI haH
    have hSub : ({u,v,w} : Finset (Fin 67)) ⊆ I.filter (Bare G a) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨huI, hRev hua⟩
      · exact mem_filter.mpr ⟨hvI, hRev hva⟩
      · exact mem_filter.mpr ⟨hwI, hRev hwb⟩
    have hCount : ({u,v,w} : Finset (Fin 67)).card = 3 := by
      simp [Ne.symm hvu, Ne.symm hwu, hvw]
    have hLe : ({u,v,w} : Finset (Fin 67)).card ≤ bareContacts G I a := card_le_card hSub
    omega
  obtain ⟨J, TJ⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  have hDef := (isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ
    hu (hEdgeless u hu) TJ).2
  have hE : 6 ≤ E.card := by
    change 6 ≤ (exclusiveLows G H u).card
    have := TJ.exclusiveCount
    omega
  obtain ⟨_, hu8, hu10⟩ := mem_filter.mp hu
  have hC8 : C.card = 8 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hPart := card_sdiff_add_card_inter (bareRow G u) H
    have hRow := bare_row_card (G := G) u
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (bareRow G u \ H).card = 8
    omega
  have hEC : E ⊆ C := by
    intro y hy
    obtain ⟨hyL, huy, _⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, huy⟩, (mem_sdiff.mp hyL).2⟩
  have hAB : ({a,b} : Finset (Fin 67)) ⊆ C \ E := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  have hEq : ({a,b} : Finset (Fin 67)) = C \ E :=
    eq_of_subset_of_card_le hAB (by rw [card_sdiff_of_subset hEC]; simp [hab]; omega)
  have hV2 : (H.filter (Bare G v)).card = 2 := P_high_contacts_eq_two hv
  obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (H.filter (Bare G v)).card)
  have hrH := (mem_filter.mp hr).1
  have hrR := six_P_edgeless_exterior_is_R hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless hv hr
  have hrNot : r ∉ bareRow G u := fun hrU =>
    disjoint_left.mp hPairs (mem_filter.mpr ⟨hrH, (mem_filter.mp hrU).2⟩) hr
  obtain ⟨y, hy, hry⟩ := eight_ten_bare_row_dominates hG hNo14 hH hLow hSpokes hAlpha.le hu hrNot
  by_cases hyH : y ∈ H
  · obtain ⟨z, hzH, hzP, hzMiss⟩ := six_P_edgeless_exists_unused_high
      hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless
    have hzsees (x : Fin 67) (hx : x ∈ P) : ∀ y ∈ H.filter (Bare G x), Bare G z y :=
      six_P_edgeless_unused_high_sees_exterior hG hNo14 hH hLow hSpokes hAlpha hQ
        hx (hEdgeless x hx) hzH hzP hzMiss
    have hzy := hzsees u hu y (mem_filter.mpr ⟨hyH, (mem_filter.mp hy).2⟩)
    have hzr := hzsees v hv r hr
    exact hzr.2 ⟨y, hzy.1.symm, hry.symm⟩
  have hyC : y ∈ C := mem_sdiff.mpr ⟨hy, hyH⟩
  have hryBare := ten_seven_low_neighbor_bare hG hNo14 hH hLow hSpokes hAlpha.le
    hrH hrR.1 hrR.2 hyH hry
  have hrP : r ≠ u := fun e => hEdgeless v hv u hu (e ▸ (mem_filter.mp hr).2)
  have hyE : y ∉ E := fun h => hrP ((mem_filter.mp h).2.2 r hrH hryBare)
  have hyAB : y ∈ ({a,b} : Finset (Fin 67)) := hEq.symm ▸ mem_sdiff.mpr ⟨hyC, hyE⟩
  simp only [mem_insert, mem_singleton] at hyAB
  rcases hyAB with hya | hyb
  · have hvy : Bare G v y := hya.symm ▸ hva
    exact (mem_filter.mp hr).2.2 ⟨y, hvy.1.symm, hry.symm⟩
  · have hwy : Bare G w y := hyb.symm ▸ hwb
    have hrW : r ∈ H.filter (Bare G w) := hTwin.symm ▸ hr
    exact (mem_filter.mp hrW).2.2 ⟨y, hwy.1.symm, hry.symm⟩
#print axioms six_P_edgeless_two_spoke_contradiction

open Classical in
theorem six_P_edgeless_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H, ¬ Bare G a b) :
    False := by
  let P := eightTenHighs G H
  let N (x : Fin 67) := H.filter (Bare G x)
  have hN2 (x : Fin 67) (hx : x ∈ P) : (N x).card = 2 := P_high_contacts_eq_two hx
  have hPcard : P.card = 6 := hP6
  have outside (A : Finset (Fin 67)) (hA : A.card ≤ 4) : (P \ A).Nonempty := by
    apply card_pos.mp
    have hPart := card_sdiff_add_card_inter P A
    have hCap := card_le_card (inter_subset_right : P ∩ A ⊆ A)
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < P.card)
  have twin (x : Fin 67) (hx : x ∈ P) :=
    P_six_edgeless_twin_pair_structure hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless hx
  obtain ⟨q, hq, hqu, _, hDisjU⟩ := twin u hu
  obtain ⟨v, hvOut⟩ := outside {u,q} (by simp [Ne.symm hqu])
  obtain ⟨hv, hvOut⟩ := mem_sdiff.mp hvOut
  have hvu : v ≠ u := fun h => hvOut (by simp [h])
  have hvq : v ≠ q := fun h => hvOut (by simp [h])
  have hUV := hDisjU v hv hvu hvq
  obtain ⟨w, hw, hwv, hTwin, hDisjV⟩ := twin v hv
  have hwu : w ≠ u := by
    intro hwu
    have hd : Disjoint (N u) (N v) := hUV
    have he : N u = N v := by simpa [hwu] using hTwin
    rw [← he, disjoint_self] at hd
    have hN := hN2 u hu
    rw [hd] at hN
    simp at hN
  have hPairSize (a b : Fin 67) : ({a,b} : Finset (Fin 67)).card ≤ 2 := by
    exact (card_insert_le a {b}).trans (by simp)
  obtain ⟨t, htOut⟩ := outside (({u,q} : Finset (Fin 67)) ∪ {v,w}) (by
    have h := card_union_le ({u,q} : Finset (Fin 67)) {v,w}
    have h1 := hPairSize u q
    have h2 := hPairSize v w
    omega)
  obtain ⟨ht, htOut⟩ := mem_sdiff.mp htOut
  have htu : t ≠ u := fun h => htOut (by simp [h])
  have htq : t ≠ q := fun h => htOut (by simp [h])
  have htv : t ≠ v := fun h => htOut (by simp [h])
  have htw : t ≠ w := fun h => htOut (by simp [h])
  obtain ⟨I, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le ht
  obtain ⟨r, hr, _, _, hOmit, hR⟩ :=
    P_six_edgeless_terminal_partner hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless ht T
  have hMatch : N r = N t :=
    hR.symm.trans (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ
      ht (hEdgeless t ht) T).1
  have selected (x : Fin 67) (hx : x ∈ P) (hxt : x ≠ t) (hd : Disjoint (N x) (N t)) : x ∈ I := by
    by_contra hNot
    have hMem : x ∈ P \ I := mem_sdiff.mpr ⟨hx, hNot⟩
    change x ∈ eightTenHighs G H \ I at hMem
    rw [hOmit] at hMem
    have hxr : x = r := by simpa [hxt] using hMem
    subst x
    rw [hMatch, disjoint_self] at hd
    have hN := hN2 t ht
    rw [hd] at hN
    simp at hN
  have hUT : Disjoint (N u) (N t) := hDisjU t ht htu htq
  have hVT : Disjoint (N v) (N t) := hDisjV t ht htv htw
  have hWT : Disjoint (N w) (N t) := by
    change N w = N v at hTwin
    rw [hTwin]
    exact hVT
  exact six_P_edgeless_two_spoke_contradiction hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless
    hu hv hw ht hvu hwu hwv.symm hTwin hUV T
    (selected u hu htu.symm hUT) (selected v hv htv.symm hVT) (selected w hw htw.symm hWT)

#print axioms six_P_edgeless_impossible

end Erdos151.Order67.ThirteenHighThirteen