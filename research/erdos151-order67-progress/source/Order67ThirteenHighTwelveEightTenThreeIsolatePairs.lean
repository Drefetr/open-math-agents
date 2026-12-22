import Order67ThirteenHighTwelveEightTenIsolatePairs

/-! Three isolated hubs with pairs in five exterior highs split into a double and a singleton. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_isolate_pairs_eq_or_disjoint
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H) (hw : w ∈ eightTenHighs G H)
    (hIsoV : bareContacts G (eightTenHighs G H) v = 0) (hIsoW : bareContacts G (eightTenHighs G H) w = 0) :
    let X := H \ eightTenHighs G H
    X.filter (Bare G v) = X.filter (Bare G w) ∨ Disjoint (X.filter (Bare G v)) (X.filter (Bare G w)) := by
  obtain ⟨J,hJ,_,hJ6,_,hRow,hRet,_,hGrade,hSp,_,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hv hIsoV
  have hCol := rank_twelve_eight_ten_isolate_columns hH hv hIsoV hJ hJ6 hRow hRet hGrade hSp hOff
  have hPair := rank_twelve_eight_ten_isolate_pairs hv hw hIsoV hIsoW hJ hRow hCol
  by_cases hwJ : w ∈ J
  · exact Or.inr (hPair.1 hwJ)
  · exact Or.inl (hPair.2 hwJ)

open Classical in
theorem rank_twelve_eight_ten_three_isolate_pairs
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) (hA : A.card = 3)
    (hAP : A ⊆ eightTenHighs G H) (hIso : ∀ v ∈ A, bareContacts G (eightTenHighs G H) v = 0)
    (hCap : ∀ y ∈ H \ eightTenHighs G H, bareContacts G (eightTenHighs G H) y ≤ 2) :
    let R (v : Fin 67) := (H \ eightTenHighs G H).filter (Bare G v)
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, p ≠ q ∧ q ≠ r ∧ r ≠ p ∧ R p = R q ∧ Disjoint (R p) (R r) := by
  intro R
  let P := eightTenHighs G H
  let X := H \ P
  have hP : P ⊆ H := filter_subset _ _
  have hX5 : X.card = 5 := by
    change (H \ P).card = _
    rw [card_sdiff_of_subset hP,hH,h8]
  have hCards (v : Fin 67) (hv : v ∈ A) : (R v).card = 2 :=
    rank_twelve_eight_ten_isolate_neighbor_pair_card (hAP hv) (hIso v hv)
  have hRS (v : Fin 67) : R v ⊆ X := filter_subset _ _
  have hEqualOrDisjoint (v w : Fin 67) (hv : v ∈ A) (hw : w ∈ A) : R v = R w ∨ Disjoint (R v) (R w) :=
    rank_twelve_eight_ten_isolate_pairs_eq_or_disjoint ctx hH hAlpha (hAP hv) (hAP hw) (hIso v hv) (hIso w hw)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have hA' : (A.erase a).card = 2 := by rw [card_erase_of_mem ha,hA]
  obtain ⟨b,c,hbc,hABC⟩ := card_eq_two.mp hA'
  have hb' : b ∈ A.erase a := by rw [hABC]; exact mem_insert_self _ _
  have hc' : c ∈ A.erase a := by rw [hABC]; simp
  have hb := mem_of_mem_erase hb'
  have hc := mem_of_mem_erase hc'
  have hba := ne_of_mem_erase hb'
  have hca := ne_of_mem_erase hc'
  have hTriple (p q r : Fin 67) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
      (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) (he1 : R p = R q) (he2 : R p = R r) : False := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (R p).card by rw [hCards p hp]; decide)
    have hyQ : y ∈ R q := he1 ▸ hy
    have hyR : y ∈ R r := he2 ▸ hy
    have hSub : ({p,q,r} : Finset (Fin 67)) ⊆ P.filter (Bare G y) := insert_subset
      (mem_filter.mpr ⟨hAP hp,flipBare (mem_filter.mp hy).2⟩) (insert_subset
      (mem_filter.mpr ⟨hAP hq,flipBare (mem_filter.mp hyQ).2⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hAP hr,flipBare (mem_filter.mp hyR).2⟩)))
    have hPr : p ∉ ({q,r} : Finset (Fin 67)) := by simp [hpq,hrp.symm]
    have hQr : q ∉ ({r} : Finset (Fin 67)) := fun h => hqr (mem_singleton.mp h)
    have h := card_le_card hSub
    rw [card_insert_of_notMem hPr,card_insert_of_notMem hQr,card_singleton] at h
    change 3 ≤ bareContacts G P y at h
    have hUp : bareContacts G P y ≤ 2 := hCap y (hRS p hy)
    omega
  rcases hEqualOrDisjoint a b ha hb with hab | hab
  · rcases hEqualOrDisjoint a c ha hc with hac | hac
    · exact (hTriple a b c ha hb hc hba.symm hbc hca hab hac).elim
    · exact ⟨a,ha,b,hb,c,hc,hba.symm,hbc,hca,hab,hac⟩
  · rcases hEqualOrDisjoint a c ha hc with hac | hac
    · exact ⟨a,ha,c,hc,b,hb,hca.symm,hbc.symm,hba,hac,hab⟩
    · rcases hEqualOrDisjoint b c hb hc with hbc' | hbc'
      · exact ⟨b,hb,c,hc,a,ha,hbc,hca,hba.symm,hbc',hab.symm⟩
      · have hDisj : Disjoint (R a) (R b ∪ R c) := disjoint_union_right.mpr ⟨hab,hac⟩
        have hSub : R a ∪ (R b ∪ R c) ⊆ X := union_subset (hRS a) (union_subset (hRS b) (hRS c))
        have h := card_le_card hSub
        rw [card_union_of_disjoint hDisj,card_union_of_disjoint hbc',
          hCards a ha,hCards b hb,hCards c hc,hX5] at h
        omega

#print axioms rank_twelve_eight_ten_three_isolate_pairs

open Classical in
theorem rank_twelve_eight_ten_isolate_selected_of_disjoint
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v w : Fin 67}
    (hv : v ∈ eightTenHighs G H) (hw : w ∈ eightTenHighs G H)
    (hvIso : bareContacts G (eightTenHighs G H) v = 0) (hwIso : bareContacts G (eightTenHighs G H) w = 0)
    (hJ : G.IsIndepSet J)
    (hRow : (J ∩ H) \ eightTenHighs G H = (H \ eightTenHighs G H).filter (Bare G v))
    (hColumns : ∀ x ∈ H \ J, bareContacts G (J ∩ H) x = 2)
    (hDisj : Disjoint ((H \ eightTenHighs G H).filter (Bare G v)) ((H \ eightTenHighs G H).filter (Bare G w))) :
    w ∈ J := by
  by_contra hn
  have hEq := (rank_twelve_eight_ten_isolate_pairs hv hw hvIso hwIso hJ hRow hColumns).2 hn
  have hCount := rank_twelve_eight_ten_isolate_neighbor_pair_card hv hvIso
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((H \ eightTenHighs G H).filter (Bare G v)).card by omega)
  exact Finset.disjoint_left.mp hDisj hx (hEq ▸ hx)

end Erdos151.Order67
