import Order67ThirteenHighThirteenPSevenSupport
import Order67ThirteenHighEightTenDomination

/-! A local pair-sharing consequence in the edgeless six-P branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes)
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical

/-- In the edgeless six-P branch, if a terminal at `u` omits another P-high
`q`, then its exterior pair is exactly the high bare-neighbor pair of `q`. -/
theorem P_six_edgeless_terminal_pair_shared
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H,
      ¬ Bare G a b)
    {u q : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hqP : q ∈ eightTenHighs G H) (hqu : q ≠ u)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hqNotI : q ∉ Iu) :
    (Iu ∩ H) \ eightTenHighs G H = H.filter (Bare G q) := by
  classical
  let P := eightTenHighs G H
  let R := (Iu ∩ H) \ P
  let S := Iu ∩ P
  have hIsoU : ∀ v ∈ P, ¬ Bare G u v := fun v hv => hEdgeless u huP v hv
  have hExterior := isolated_terminal_exterior
    hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T
  have hRcard : R.card = 2 := hExterior.2.1
  have hRsubsetH : R ⊆ H := by
    intro x hx
    exact (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hRsubT : R ⊆ Iu ∩ H := fun x hx => (mem_sdiff.mp hx).1
  have hSsubT : S ⊆ Iu ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hUnion : S ∪ R = Iu ∩ H := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxS | hxR
      · exact mem_inter.mpr ⟨(mem_inter.mp hxS).1,
          (mem_filter.mp (mem_inter.mp hxS).2).1⟩
      · exact (mem_sdiff.mp hxR).1
    · intro hx
      by_cases hxP : x ∈ P
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxP⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxP⟩)
  have hDisj : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxR
    exact (mem_sdiff.mp hxR).2 (mem_inter.mp hxS).2
  have hQout : q ∈ (H \ Iu).erase u := by
    apply mem_erase.mpr
    exact ⟨hqu, mem_sdiff.mpr ⟨(mem_filter.mp hqP).1, hqNotI⟩⟩
  have hTwo := isolated_terminal_other_contacts_two
    hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T q hQout
  have hSzero : bareContacts G S q = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxS, hqx⟩ := mem_filter.mp hx
    exact hEdgeless q hqP x (mem_inter.mp hxS).2 hqx
  have hContactSplit : bareContacts G (Iu ∩ H) q =
      bareContacts G S q + bareContacts G R q := by
    rw [← bareContacts_union_disjoint (G := G) hDisj q, hUnion]
  have hRcontacts : bareContacts G R q = 2 := by
    rw [hContactSplit, hSzero] at hTwo
    simpa using hTwo
  have hRfilter : R ⊆ H.filter (Bare G q) := by
    intro x hx
    have hxH := hRsubsetH hx
    have hRfiltercard : (R.filter (Bare G q)).card = 2 := by
      change bareContacts G R q = 2
      exact hRcontacts
    have hRall : R.filter (Bare G q) = R := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [hRfiltercard, hRcard]
    have : x ∈ R.filter (Bare G q) := by rw [hRall]; exact hx
    exact mem_filter.mpr ⟨hxH, (mem_filter.mp this).2⟩
  have hHighCard : (H.filter (Bare G q)).card = 2 := by
    change bareContacts G H q = 2
    exact P_high_contacts_eq_two hqP
  have hEq : R = H.filter (Bare G q) :=
    eq_of_subset_of_card_le hRfilter (by rw [hHighCard, hRcard])
  simpa [R] using hEq

/-- Every terminal at a P-hub in the edgeless six-P branch omits exactly one
additional P-hub, and that omitted hub has the same exterior pair. -/
theorem P_six_edgeless_terminal_partner
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H,
      ¬ Bare G a b)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    ∃ q ∈ eightTenHighs G H, q ≠ u ∧ q ∉ Iu ∧
      eightTenHighs G H \ Iu = {u, q} ∧
      (Iu ∩ H) \ eightTenHighs G H = H.filter (Bare G q) := by
  classical
  let P := eightTenHighs G H
  have hExterior := isolated_terminal_exterior hG hNo14 hH hLow hSpokes
    hAlpha hQ huP (fun v hv => hEdgeless u huP v hv) T
  have hPselected : (Iu ∩ P).card = 4 := by simpa [P] using hExterior.2.2
  have huNotI : u ∉ Iu := eightTen_hub_not_mem T
  have huMiss : u ∈ P \ Iu := mem_sdiff.mpr ⟨huP, huNotI⟩
  have hMissCard : (P \ Iu).card = 2 := by
    have hcard := card_sdiff_add_card_inter P Iu
    have hcomm : P ∩ Iu = Iu ∩ P := inter_comm P Iu
    rw [hcomm, hP6, hPselected] at hcard
    omega
  obtain ⟨a, b, hab, hPair⟩ := Finset.card_eq_two.mp hMissCard
  have huPair : u = a ∨ u = b := by
    rw [hPair] at huMiss
    simpa using huMiss
  have haMiss : a ∈ P \ Iu := by rw [hPair]; simp
  have hbMiss : b ∈ P \ Iu := by rw [hPair]; simp
  have haP : a ∈ P := (mem_sdiff.mp haMiss).1
  have hbP : b ∈ P := (mem_sdiff.mp hbMiss).1
  have haNotI : a ∉ Iu := (mem_sdiff.mp haMiss).2
  have hbNotI : b ∉ Iu := (mem_sdiff.mp hbMiss).2
  rcases huPair with hua | hub
  · have hbNeU : b ≠ u := by rw [hua]; exact hab.symm
    refine ⟨b, hbP, ?_, hbNotI, ?_, ?_⟩
    · exact hbNeU
    · simpa [hua] using hPair
    · exact P_six_edgeless_terminal_pair_shared hG hNo14 hH hLow hSpokes
        hAlpha hQ hEdgeless huP hbP hbNeU T hbNotI
  · have haNeU : a ≠ u := by rw [hub]; exact hab
    refine ⟨a, haP, ?_, haNotI, ?_, ?_⟩
    · exact haNeU
    · simpa [hub, Finset.pair_comm] using hPair
    · exact P_six_edgeless_terminal_pair_shared hG hNo14 hH hLow hSpokes
        hAlpha hQ hEdgeless huP haP haNeU T haNotI

/-- Relative to a terminal at `u`, the shared-neighbor hub `q` is the only
other P-high with that same exterior pair. -/
theorem P_six_edgeless_pair_has_only_two_P_hubs
    {u q : Fin 67} (huP : u ∈ eightTenHighs G H)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hMiss : eightTenHighs G H \ Iu = {u, q})
    (hPair : (Iu ∩ H) \ eightTenHighs G H = H.filter (Bare G u))
    {r : Fin 67} (hrP : r ∈ eightTenHighs G H) (hrNeU : r ≠ u)
    (hSame : H.filter (Bare G r) = H.filter (Bare G u)) : r = q := by
  classical
  by_contra hrq
  have hNcard : (H.filter (Bare G u)).card = 2 := by
    change bareContacts G H u = 2
    exact P_high_contacts_eq_two huP
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter (Bare G u)).card)
  have hzR : z ∈ (Iu ∩ H) \ eightTenHighs G H := by rw [hPair]; exact hz
  have hzI : z ∈ Iu := (mem_inter.mp (mem_sdiff.mp hzR).1).1
  have hrI : r ∈ Iu := by
    by_contra hrNotI
    have hrMissing : r ∈ eightTenHighs G H \ Iu := mem_sdiff.mpr ⟨hrP, hrNotI⟩
    rw [hMiss] at hrMissing
    rcases mem_insert.mp hrMissing with hru | hrq'
    · exact hrNeU hru
    · exact hrq (mem_singleton.mp hrq')
  have hzBare : Bare G r z := by
    have hzR' : z ∈ H.filter (Bare G r) := by rw [hSame]; exact hz
    exact (mem_filter.mp hzR').2
  have hne : r ≠ z := by
    intro hEq
    subst z
    exact hzBare.1.ne rfl
  exact T.independent hrI hzI hne hzBare.1

/-- Any P-hub outside the twin pair at `u` has a high-neighbor pair disjoint
from the pair at `u`. -/
theorem P_six_edgeless_other_pair_disjoint
    {u q r : Fin 67}
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hMiss : eightTenHighs G H \ Iu = {u, q})
    (hPairU : (Iu ∩ H) \ eightTenHighs G H = H.filter (Bare G u))
    (hrP : r ∈ eightTenHighs G H) (hrNeU : r ≠ u) (hrNeQ : r ≠ q) :
    Disjoint (H.filter (Bare G u)) (H.filter (Bare G r)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzU hzR
  have hzH : z ∈ H := (mem_filter.mp hzU).1
  have hzInTerminal : z ∈ Iu := by
    have hzPair : z ∈ (Iu ∩ H) \ eightTenHighs G H := by rw [hPairU]; exact hzU
    exact (mem_inter.mp (mem_sdiff.mp hzPair).1).1
  have hrInTerminal : r ∈ Iu := by
    by_contra hrNotI
    have hrMiss : r ∈ eightTenHighs G H \ Iu := mem_sdiff.mpr ⟨hrP, hrNotI⟩
    rw [hMiss] at hrMiss
    rcases mem_insert.mp hrMiss with hru | hrq'
    · exact hrNeU hru
    · exact hrNeQ (mem_singleton.mp hrq')
  have hrz : Bare G r z := (mem_filter.mp hzR).2
  have hne : r ≠ z := by
    intro hEq
    subst z
    exact hrz.1.ne rfl
  exact T.independent hrInTerminal hzInTerminal hne hrz.1

/-- The P-hubs sharing the high bare-neighbor pair of `u` are exactly a twin
pair. Thus the partner witnesses partition the six P-hubs into three pairs. -/
theorem P_six_edgeless_neighbor_class_is_pair
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H,
      ¬ Bare G a b)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H) :
    ∃ q ∈ eightTenHighs G H, q ≠ u ∧
      (eightTenHighs G H).filter (fun r => H.filter (Bare G r) = H.filter (Bare G u)) =
        ({u, q} : Finset (Fin 67)) := by
  classical
  obtain ⟨Iu, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
  obtain ⟨q, hqP, hqu, hqNotI, hMiss, hPair⟩ :=
    P_six_edgeless_terminal_partner hG hNo14 hH hLow hSpokes hAlpha hQ hP6
      hEdgeless huP T
  have hExterior := isolated_terminal_exterior hG hNo14 hH hLow hSpokes
    hAlpha hQ huP (fun v hv => hEdgeless u huP v hv) T
  have hUnique (r : Fin 67) (hrP : r ∈ eightTenHighs G H) (hrNeU : r ≠ u)
      (hSame : H.filter (Bare G r) = H.filter (Bare G u)) : r = q :=
    P_six_edgeless_pair_has_only_two_P_hubs huP T hMiss
      hExterior.1 hrP hrNeU hSame
  have hqSame : H.filter (Bare G q) = H.filter (Bare G u) :=
    hPair.symm.trans hExterior.1
  refine ⟨q, hqP, hqu, ?_⟩
  ext r
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hrP, hSame⟩
    by_cases hru : r = u
    · exact Or.inl hru
    · exact Or.inr (hUnique r hrP hru hSame)
  · rintro (rfl | rfl)
    · exact ⟨huP, rfl⟩
    · exact ⟨hqP, hqSame⟩

/-- A terminal at each edgeless six-P hub induces three twin classes with
pairwise disjoint exterior high pairs. -/
theorem P_six_edgeless_twin_pair_structure
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H,
      ¬ Bare G a b)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H) :
    ∃ q ∈ eightTenHighs G H, q ≠ u ∧
      H.filter (Bare G q) = H.filter (Bare G u) ∧
      ∀ r ∈ eightTenHighs G H, r ≠ u → r ≠ q →
        Disjoint (H.filter (Bare G u)) (H.filter (Bare G r)) := by
  classical
  obtain ⟨Iu, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
  obtain ⟨q, hqP, hqu, hqNotI, hMiss, hPairQ⟩ :=
    P_six_edgeless_terminal_partner hG hNo14 hH hLow hSpokes hAlpha hQ hP6
      hEdgeless huP T
  have hPairU := (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ
    huP (fun v hv => hEdgeless u huP v hv) T).1
  have hTwin : H.filter (Bare G q) = H.filter (Bare G u) := hPairQ.symm.trans hPairU
  refine ⟨q, hqP, hqu, hTwin, ?_⟩
  intro r hrP hrNeU hrNeQ
  exact P_six_edgeless_other_pair_disjoint T hMiss hPairU hrP hrNeU hrNeQ

/-- In the edgeless six-P case, three independent highs cannot all miss the
eight low bare spokes of any P-high. -/
theorem P_six_independent_high_triple_meets_spokes
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    {T : Finset (Fin 67)} (hT : G.IsIndepSet T) (hTH : T ⊆ H)
    (hT3 : T.card = 3) :
    ∃ x ∈ T, ∃ y ∈ bareRow G u \ H, G.Adj x y := by
  have huH : u ∈ H := (mem_filter.mp huP).1
  have hu8 : spokes G H u = 8 := (mem_filter.mp huP).2.1
  exact eight_spokes_meet_independent_high_triple
    hG hNo14 hH hLow hSpokes hAlpha.le huH hu8 hT hTH hT3

/-- An independent high triple cannot avoid the entire low spoke set `C_u`. -/
theorem P_six_no_independent_high_triple_misses_spokes
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    {T : Finset (Fin 67)} (hT : G.IsIndepSet T) (hTH : T ⊆ H)
    (hT3 : T.card = 3)
    (hMiss : ∀ x ∈ T, ∀ y ∈ bareRow G u \ H, ¬ G.Adj x y) : False := by
  obtain ⟨x, hxT, y, hyC, hxy⟩ :=
    P_six_independent_high_triple_meets_spokes hG hNo14 hH hLow hSpokes
      hAlpha huP hT hTH hT3
  exact hMiss x hxT y hyC hxy

#print axioms P_six_edgeless_terminal_pair_shared
#print axioms P_six_edgeless_terminal_partner
#print axioms P_six_edgeless_pair_has_only_two_P_hubs
#print axioms P_six_edgeless_other_pair_disjoint
#print axioms P_six_edgeless_neighbor_class_is_pair
#print axioms P_six_edgeless_twin_pair_structure
#print axioms P_six_independent_high_triple_meets_spokes
#print axioms P_six_no_independent_high_triple_misses_spokes

end Erdos151.Order67.ThirteenHighThirteen
