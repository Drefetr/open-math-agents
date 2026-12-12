import Order67ThirteenHighElevenRootedNineSevenProjectionLuna

/-! The checked rooted terminal, viewed as the finite crossing-row input used by
the six-mask replay. The root is an actual omitted high, not a catalogue label. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint (Endpoint)
open RankTwelveSupport
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}

theorem rooted_nine_seven_array_profile
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ (e : Endpoint G H (bareRow G p)) (o : Fin 7 ↪ Fin 67)
      (q : Fin 6 ↪ Fin 67) (i₀ : Fin 7) (rows : Fin 7 → Finset (Fin 6)),
      e.J.card = 11 ∧ G.IsIndepSet e.J ∧ OrdinaryLocal G e.J ∧ e.width = 6 ∧
      (e.J ∩ H).card = 6 ∧ (∀ y ∈ e.J ∩ H, bareDegree G y = 9) ∧
      (bareRow G p ∩ H) ⊆ e.J ∧ p ∉ e.J ∧ bareContacts G e.J p = 7 ∧
      univ.map o = H \ e.J ∧ univ.map q = e.J ∩ H ∧ o i₀ = p ∧
      bareContacts G (e.J ∩ H) p = 2 ∧
      (∀ i, rows i = univ.filter (fun j => Bare G (o i) (q j))) ∧
      rows i₀ = Finset.univ.filter (fun j => Bare G p (q j)) ∧ (rows i₀).card = 2 ∧
      (∀ i, i ≠ i₀ → (rows i).card ≤ 2) ∧
      (∀ j, 2 ≤ bareContacts G (H \ e.J) (q j) ∧
        bareContacts G (H \ e.J) (q j) ≤ 4) ∧
      (∀ i, encodeRow (fun j => decide (j ∈ rows i)) < 2^6) ∧
      (∀ (i : Fin 7) (j : Fin 6),
        (encodeRow (fun k => decide (k ∈ rows i))).testBit j = decide (j ∈ rows i)) ∧
      (∃ a b : Fin 6, a ≠ b ∧ rows i₀ = ({a, b} : Finset (Fin 6))) := by
  classical
  obtain ⟨e,o,B,m,f,hSize,hWidth,hFloor,hpNot,hRootContact,hScard,hGrades,hOld,hLowRet,
    hOther,hOm,hB,hm,hmlt,hMap,hAdj,hLeft,hRight,hOnto⟩ :=
      rooted_nine_seven_crossing_projection (G := G) (H := H) (p := p)
        ctx hH hAlpha hGrade hSpokes hpH hp9 hp7
  let S := e.J ∩ H
  let O := H \ e.J
  have hrootHigh : bareContacts G H p = 2 := by
    rcases bare_row_cut (G := G) (H := H) p with ⟨hcut,hcard⟩
    change (bareRow G p ∩ H).card + spokes G H p = bareDegree G p at hcut
    change (bareRow G p ∩ H).card = bareContacts G H p at hcard
    omega
  have hRootSet : S.filter (Bare G p) = H.filter (Bare G p) := by
    ext x
    constructor
    · intro hx
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
    · intro hx
      have hxRow : x ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      have hxOld : x ∈ e.J := hOld (mem_inter.mpr ⟨hxRow, (mem_filter.mp hx).1⟩)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxOld, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
  have hRootS : bareContacts G S p = 2 := by
    change (S.filter (Bare G p)).card = 2
    rw [hRootSet]
    simpa [bareContacts] using hrootHigh
  have hpO : p ∈ O := mem_sdiff.mpr ⟨hpH,hpNot⟩
  have hOm' : univ.map o = O := by simpa [O] using hOm
  have hpMap : p ∈ univ.map o := hOm'.symm ▸ hpO
  obtain ⟨i₀,_,hi₀⟩ := mem_map.mp hpMap
  have hScard : S.card = 6 := by simpa [S, LocalEndpoint.Endpoint.width] using hWidth
  have hw : 7 + 6 = 13 := by omega
  let q : Fin 6 ↪ Fin 67 := {
    toFun := fun j => f (insideLabel (r := 7) (w := 6) hw j)
    inj' := by
      intro i j hij
      have hEq : insideLabel (r := 7) (w := 6) hw i = insideLabel (r := 7) (w := 6) hw j := f.injective hij
      have hsum : (Sum.inr i : Fin 7 ⊕ Fin 6) = Sum.inr j := by
        apply (cutIndex (r := 7) (w := 6) hw).injective
        simpa [insideLabel] using hEq
      exact Sum.inr.inj hsum }
  have hq : univ.map q = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hjq⟩ := mem_map.mp hx
      rw [←hjq]
      exact hRight j
    · intro hx
      obtain ⟨j,hj⟩ := hOnto x (by simpa [S] using hx)
      refine mem_map.mpr ⟨j,mem_univ _,?_⟩
      change f (insideLabel (r := 7) (w := 6) hw j) = x
      exact hj
  let rows (i : Fin 7) : Finset (Fin 6) := univ.filter (fun j => Bare G (o i) (q j))
  have hRowMap (i : Fin 7) : (rows i).map q = S.filter (Bare G (o i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hjq⟩ := mem_map.mp hx
      rw [←hjq]
      refine mem_filter.mpr ⟨?_,(mem_filter.mp hj).2⟩
      have : q j ∈ univ.map q := mem_map.mpr ⟨j,mem_univ _,rfl⟩
      simpa [hq] using this
    · intro hx
      have hxS : x ∈ univ.map q := hq ▸ (mem_filter.mp hx).1
      obtain ⟨j,hj,hjq⟩ := mem_map.mp hxS
      refine mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hjq⟩
      simpa [hjq] using (mem_filter.mp hx).2
  have hRowCard (i : Fin 7) : (rows i).card = bareContacts G S (o i) := by
    calc
      (rows i).card = ((rows i).map q).card := by rw [card_map]
      _ = (S.filter (Bare G (o i))).card := congrArg Finset.card (hRowMap i)
      _ = bareContacts G S (o i) := rfl
  have hRootRows : (rows i₀).card = 2 := by
    rw [hRowCard, hi₀]
    exact hRootS
  have hOtherRows : ∀ i, i ≠ i₀ → (rows i).card ≤ 2 := by
    intro i hi
    rw [hRowCard]
    have hoi : o i ∈ O := by
      rw [← hOm']
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    apply hOther (o i)
    · simpa [O] using hoi
    · intro hEq
      exact hi (o.injective (hEq.trans hi₀.symm))
  have hSelectedLow : ∀ x ∈ S, 2 ≤ bareContacts G O x := by
    intro x hx
    have hxH : x ∈ H := (mem_inter.mp hx).2
    have hxJ : x ∈ e.J := (mem_inter.mp hx).1
    have hcut := bare_row_cut (G := G) (H := H) x
    have hcut1 := hcut.1
    have hcut2 := hcut.2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hcut1
    change (bareRow G x ∩ H).card = bareContacts G H x at hcut2
    have hHigh : 2 ≤ bareContacts G H x := by
      have hGradeX := hGrades x hx
      have hSpokeX := hSpokes x hxH
      omega
    have hsub : H.filter (Bare G x) ⊆ O.filter (Bare G x) := by
      intro z hz
      have hzH := (mem_filter.mp hz).1
      have hzx := (mem_filter.mp hz).2
      by_cases hzJ : z ∈ e.J
      · exact False.elim (e.independent hxJ hzJ hzx.1.ne hzx.1)
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH,hzJ⟩,hzx⟩
    have hc := card_le_card hsub
    change bareContacts G H x ≤ bareContacts G O x at hc
    exact hHigh.trans hc
  have hRowsTotal : (∑ i : Fin 7, (rows i).card) ≤ 14 := by
    have hterm : ∀ i ∈ (univ : Finset (Fin 7)), (rows i).card ≤ 2 := by
      intro i hi
      by_cases hEq : i = i₀
      · simpa [hEq] using (show (rows i₀).card ≤ 2 by omega)
      · exact hOtherRows i hEq
    have hsum := sum_le_sum hterm
    simpa using hsum
  have hRowsReindex : (∑ i : Fin 7, (rows i).card) = ∑ z ∈ O, bareContacts G S z := by
    calc
      (∑ i : Fin 7, (rows i).card) = ∑ i ∈ (univ : Finset (Fin 7)), bareContacts G S (o i) := by
        simp_rw [hRowCard]
      _ = ∑ z ∈ O, bareContacts G S z := by rw [←hOm', sum_map]
  have hCrossUpper : (∑ x ∈ S, bareContacts G O x) ≤ 14 := by
    rw [sum_bareContacts_comm]
    exact hRowsReindex ▸ hRowsTotal
  have hSelectedUpper : ∀ j, bareContacts G O (q j) ≤ 4 := by
    intro j
    have hqS : q j ∈ S := by
      have : q j ∈ univ.map q := mem_map.mpr ⟨j,mem_univ _,rfl⟩
      simpa [hq] using this
    have hcardErase : (S.erase (q j)).card = 5 := by
      rw [card_erase_of_mem hqS, hScard]
    have hRest : 10 ≤ ∑ x ∈ S.erase (q j), bareContacts G O x := by
      have hterm : ∀ x ∈ S.erase (q j), 2 ≤ bareContacts G O x :=
        fun x hx => hSelectedLow x (mem_erase.mp hx).2
      have hs := sum_le_sum hterm
      simpa [hcardErase, sum_const, smul_eq_mul] using hs
    have hcross := hCrossUpper
    rw [← sum_erase_add S (bareContacts G O) hqS] at hcross
    omega
  have hSelectedColumn : ∀ j, 2 ≤ bareContacts G O (q j) ∧ bareContacts G O (q j) ≤ 4 :=
    fun j => ⟨hSelectedLow (q j) (by
      have hqj : q j ∈ univ.map q := mem_map.mpr ⟨j,mem_univ _,rfl⟩
      simpa [hq] using hqj), hSelectedUpper j⟩
  have hMaskBound (i : Fin 7) : encodeRow (fun j => decide (j ∈ rows i)) < 2^6 := encodeRow_lt _
  have hMaskBit (i : Fin 7) (j : Fin 6) :
      (encodeRow (fun k => decide (k ∈ rows i))).testBit j = decide (j ∈ rows i) :=
    encodeRow_test _ _
  have hPair : ∃ a b : Fin 6, a ≠ b ∧ rows i₀ = {a,b} := by
    exact card_eq_two.mp hRootRows
  have hRowsEq : ∀ i, rows i = univ.filter (fun j => Bare G (o i) (q j)) := fun i => rfl
  have hRootRowEq : rows i₀ = Finset.univ.filter (fun j => Bare G p (q j)) := by
    ext j
    simp [rows, hi₀]
  refine ⟨e,o,q,i₀,rows,hSize,e.independent,e.isLocal,hWidth,hScard,hGrades,hOld,hpNot,
    hRootContact,by simpa [O] using hOm,hq,hi₀,hRootS,hRowsEq,hRootRowEq,hRootRows,hOtherRows,hSelectedColumn,
    hMaskBound,hMaskBit,hPair⟩

#print axioms rooted_nine_seven_array_profile
end Erdos151.Order67
