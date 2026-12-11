import Order67ThirteenHighTwelveEightTenIsolatePairs
import Order67ThirteenHighTwelveEightTenIsolateSides

/-! Exact isolate probes when the family has six hubs. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def isolateExterior (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u : Fin 67) : Finset (Fin 67) := (H \ eightTenHighs G H).filter (Bare G u)

open Classical in
structure SixIsolateProbe (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) where
  anchors : Finset (Fin 67)
  indep : G.IsIndepSet anchors
  omits : u ∉ anchors
  family_four : (anchors ∩ eightTenHighs G H).card = 4
  row : (anchors ∩ H) \ eightTenHighs G H = isolateExterior G H u
  columns : ∀ x ∈ H \ anchors, bareContacts G (anchors ∩ H) x = 2
  six_exclusive : 6 ≤ (exclusiveLows G H u).card

namespace SixIsolateProbe

theorem exists_probe (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) (hU : bareContacts G (eightTenHighs G H) u = 0) :
    Nonempty (SixIsolateProbe G H u) := by
  obtain ⟨J,hJ,_,hSix,hFour,hRow,hRet,_,hGrade,hSp,hEx,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hu hU
  have hCols := rank_twelve_eight_ten_isolate_columns hH hu hU hJ hSix hRow hRet hGrade hSp hOff
  have huOmit := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  exact ⟨⟨J,hJ,huOmit,hFour,hRow,hCols,hEx⟩⟩

variable {u : Fin 67} (f : SixIsolateProbe G H u)

theorem complement_card (hP6 : (eightTenHighs G H).card = 6) :
    (eightTenHighs G H \ f.anchors).card = 2 := by
  have h := card_sdiff_add_card_inter (eightTenHighs G H) f.anchors
  rw [inter_comm,f.family_four,hP6] at h
  omega

open Classical in
theorem pair_outside (x : Fin 67) : isolateExterior G H x ⊆ H \ eightTenHighs G H :=
  filter_subset _ _

theorem pair_selected : isolateExterior G H u ⊆ f.anchors := by
  intro x hx
  exact (mem_inter.mp (mem_sdiff.mp (f.row.symm ▸ hx)).1).1

theorem pair_cases {v : Fin 67}
    (hu : u ∈ eightTenHighs G H) (hv : v ∈ eightTenHighs G H)
    (hu0 : bareContacts G (eightTenHighs G H) u = 0) (hv0 : bareContacts G (eightTenHighs G H) v = 0) :
    (v ∈ f.anchors → Disjoint (isolateExterior G H u) (isolateExterior G H v)) ∧
      (v ∉ f.anchors → isolateExterior G H u = isolateExterior G H v) :=
  rank_twelve_eight_ten_isolate_pairs hu hv hu0 hv0 f.indep f.row f.columns

theorem selected_iff_pair_different {v : Fin 67}
    (hu : u ∈ eightTenHighs G H) (hv : v ∈ eightTenHighs G H)
    (hu0 : bareContacts G (eightTenHighs G H) u = 0) (hv0 : bareContacts G (eightTenHighs G H) v = 0) :
    v ∈ f.anchors ↔ isolateExterior G H u ≠ isolateExterior G H v := by
  obtain ⟨hDisj,hEq⟩ := f.pair_cases hu hv hu0 hv0
  constructor
  · intro hSel hSame
    have hTwo : (isolateExterior G H u).card = 2 :=
      rank_twelve_eight_ten_isolate_neighbor_pair_card hu hu0
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (isolateExterior G H u).card)
    exact Finset.disjoint_left.mp (hDisj hSel) hx (hSame ▸ hx)
  · intro hDiff
    by_contra h
    exact hDiff (hEq h)

end SixIsolateProbe

open Classical in
theorem four_isolates_with_omitted_nonisolates_impossible {I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6) (hI4 : I.card = 4)
    (hIP : I ⊆ eightTenHighs G H) (hI : ∀ x ∈ I, bareContacts G (eightTenHighs G H) x = 0)
    (hOther : ∀ u ∈ I, ∀ f : SixIsolateProbe G H u,
      ∃ w ∈ eightTenHighs G H \ I, w ∉ f.anchors) : False := by
  let P := eightTenHighs G H
  let X := H \ P
  let R := isolateExterior G H
  have hPairCard (u : Fin 67) (hu : u ∈ I) : (R u).card = 2 :=
    rank_twelve_eight_ten_isolate_neighbor_pair_card (hIP hu) (hI u hu)
  have hPair : (I : Set (Fin 67)).PairwiseDisjoint R := by
    intro u hu v hv huv
    obtain ⟨f⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha (hIP hu) (hI u hu)
    obtain ⟨w,hw,hwJ⟩ := hOther u hu f
    have hvJ : v ∈ f.anchors := by
      by_contra hvJ
      let W := P \ f.anchors
      have hUV : ({u,v} : Finset (Fin 67)).card = 2 := by
        rw [card_insert_of_notMem (fun h => huv (mem_singleton.mp h)),card_singleton]
      have hwUV : w ∉ ({u,v} : Finset (Fin 67)) := by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨fun h => (mem_sdiff.mp hw).2 (h.symm ▸ hu),fun h => (mem_sdiff.mp hw).2 (h.symm ▸ hv)⟩
      have hSub : insert w {u,v} ⊆ W :=
        insert_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,hwJ⟩)
          (insert_subset (mem_sdiff.mpr ⟨hIP hu,f.omits⟩)
            (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hIP hv,hvJ⟩)))
      have h := card_le_card hSub
      rw [card_insert_of_notMem hwUV,hUV] at h
      exact (by decide : ¬ 3 ≤ 2) (h.trans (f.complement_card hP6).le)
    exact (f.pair_cases (hIP hu) (hIP hv) (hI u hu) (hI v hv)).1 hvJ
  have hSub : I.biUnion R ⊆ X := fun _ hx => by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    exact (filter_subset _ _) hu
  have hX : X.card = 7 := by
    change (H \ P).card = 7
    rw [card_sdiff_of_subset (show P ⊆ H from filter_subset _ _),hH,hP6]
  have hCap := card_le_card hSub
  have hSum : (∑ u ∈ I, (R u).card) = 8 := by
    rw [sum_congr rfl hPairCard,sum_const,smul_eq_mul,hI4]
  rw [card_biUnion hPair,hSum,hX] at hCap
  omega

#print axioms four_isolates_with_omitted_nonisolates_impossible

end Erdos151.Order67.RankTwelveCrossing
