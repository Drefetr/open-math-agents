import Order67TwelveHighElevenSevenConeMate
import Order67TwelveHighTwelveNoEightMixedWeights
import Order67TwelveHighUpperIsolation

/-! Private fibers and pure highs around a grade-eight seven-spoke center. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def Pure (G : SimpleGraph (Fin 67)) (w : Fin 67) : Prop := ∀ x, G.Adj w x → Bare G w x

open Classical in
noncomputable def pureHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter (Pure G)

open Classical in
structure ConeGeometry (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (v p : Fin 67) where
  mate_mem : p ∈ H
  mate_bare : Bare G v p
  row : bareRow G v = insert p ((lows H).filter (Bare G v))
  unique_mate : ∀ w ∈ H, Bare G v w → w = p
  dominates : ∀ x ∉ bareRow G v, ∃ a ∈ bareRow G v, G.Adj x a
  mixed_adjacent : ∀ a ∈ bareRow G v, ∀ x y, OrdinaryPrivateAt G (bareRow G v) a x →
    OrdinaryPrivateAt G (bareRow G v) a y → x ∉ H → x ≠ y → G.Adj x y
  no_triple : ∀ a ∈ bareRow G v, ∀ T : Finset (Fin 67), T.card = 3 →
    (∀ x ∈ T, OrdinaryPrivateAt G (bareRow G v) a x) → ¬ G.IsIndepSet T
  incidence : 33 ≤ G.degree p + (oneContact G (bareRow G v) (univ \ bareRow G v)).card

open Classical in
theorem SevenContext.grade_eight_seven_cone (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) :
    ∃ p, Nonempty (ConeGeometry G H v p) := by
  obtain ⟨p, hp, hvp, hRow, hOnly⟩ := c.eight_seven_bare_row hv8 hv7
  let C := (lows H).filter (Bare G v)
  let A := bareRow G v
  have hRowA : A = insert p C := hRow
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hA8 : A.card = 8 := hv8
  have hC7 : C.card = 7 := hv7
  have hpA : p ∈ A := hRowA.symm ▸ mem_insert_self p C
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := (mem_filter.mp hx).2
  have hCSub : C ⊆ A := hRowA.symm ▸ subset_insert _ _
  have hNotH (x : Fin 67) (hx : x ∈ C) : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hKeep {D J : Finset (Fin 67)} (hDC : D ⊆ C) (hDJ : D ⊆ J) : D.card ≤ bareContacts G (J \ H) v :=
    card_le_card (show D ⊆ (J \ H).filter (Bare G v) from fun x hx =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hDJ hx, hNotH x (hDC hx)⟩, hOld x (hCSub (hDC hx))⟩)
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hMiss
    have hJ9 : J.card = 9 := by rw [show J = insert x A from rfl, card_insert_of_notMem hx, hA8]
    have hCount := hKeep (D := C) (J := J) Subset.rfl (fun _ h => mem_insert_of_mem (hCSub h))
    exact c.no_nine_retaining_seven hv hJ hJ9 (by omega)
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxH : x ∉ H) (hNe : x ≠ y) : G.Adj x y := by
    by_contra he
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hNe he
    have hJ9 : J.card = 9 := hSize.trans (by omega)
    have hRetain : C.erase a ⊆ J := fun _ hw => mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨ne_of_mem_erase hw, hCSub (mem_of_mem_erase hw)⟩))
    have hCount := hKeep (erase_subset a C) hRetain
    have hErase := pred_card_le_card_erase (s := C) (a := a)
    by_cases hap : a = p
    · have hSub : C ⊆ J := fun w hw => hRetain (mem_erase.mpr ⟨fun hwP =>
        hNotH w hw ((hwP.trans hap).symm ▸ hp), hw⟩)
      have hLow := hKeep (D := C) Subset.rfl hSub
      have hKeep7 : 7 ≤ bareContacts G (J \ H) v := by
        have := hLow
        omega
      exact c.no_nine_retaining_seven hv hJ hJ9 hKeep7
    have hpJ : p ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hap, hpA⟩))
    have hWidth : (J ∩ H).card ≤ 2 := by
      apply (card_le_card (t := {y, p}) ?_).trans card_le_two
      intro w hw
      obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact (hxH hwH).elim
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton.mpr (hOnly w hwH (hOld w (mem_of_mem_erase hwJ))))
    have hOne : 1 ≤ bareContacts G (J ∩ H) v := card_pos.mpr ⟨p,
      mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hp⟩, hvp⟩⟩
    have hSplit := bareContacts_partition (G := G) (I := J) (H := H) v
    have hKeep6 : 6 ≤ bareContacts G (J \ H) v := by
      omega
    have hTotal7 : 7 ≤ bareContacts G J v := by omega
    obtain ⟨I, ⟨hPro⟩⟩ := c.mixed_cone_ten hv hp hJ hJ9 hWidth hpJ hKeep6 hTotal7
    exact c.mixed_cone_mate_impossible hv hp hvp hv8 hv7 hOnly hPro
  have hNoTriple (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67)) (hT3 : T.card = 3)
      (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G A a x) : ¬ G.IsIndepSet T := by
    intro hT
    let J := A.erase a ∪ T
    have hDis : Disjoint (A.erase a) T := disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
    have hJ : G.IsIndepSet J := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hxA | hxT <;> rcases mem_union.mp hy with hyA | hyT
      · exact hA (mem_of_mem_erase hxA) (mem_of_mem_erase hyA) hne
      · exact fun h => (hPriv y hyT).2.2 x (mem_of_mem_erase hxA) (ne_of_mem_erase hxA) h.symm
      · exact (hPriv x hxT).2.2 y (mem_of_mem_erase hyA) (ne_of_mem_erase hyA)
      · exact hT hxT hyT hne
    have hJ10 : J.card = 10 := by
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
    have hCount := hKeep (erase_subset a C) (fun x hx => mem_union_left T
      (mem_erase.mpr ⟨ne_of_mem_erase hx, hCSub (mem_of_mem_erase hx)⟩) : C.erase a ⊆ J)
    have hErase := pred_card_le_card_erase (s := C) (a := a)
    have hKeep6 : 6 ≤ bareContacts G (J \ H) v := by
      change 6 ≤ bareContacts G ((A.erase a ∪ T) \ H) v
      omega
    exact c.no_ten_retaining_six hv hJ hJ10 hKeep6
  have hvA : v ∉ A := fun h => G.irrefl (hOld v h).1
  have hContact : (A.filter (G.Adj v)) = A := filter_eq_self.mpr (fun x hx => (hOld x hx).1)
  have hExtra := single_le_sum (s := univ \ A) (f := fun w => (A.filter (G.Adj w)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hvA⟩)
  rw [hContact, hA8] at hExtra
  have hDegree := sum_le_sum (s := C) (fun w _ => (c.toContext.seven_upper c.spokesCap).degree_le_thirteen w)
  rw [sum_const, smul_eq_mul, hC7] at hDegree
  have hDegSplit : (∑ w ∈ A, G.degree w) = G.degree p + ∑ w ∈ C, G.degree w := by
    rw [hRowA, sum_insert (fun hw => hNotH p hw hp)]
  have hInc := ordinary_private_card_add_degree_sum hA hDom
  change (∑ w ∈ A, G.degree w) + (oneContact G A (univ \ A)).card =
    2 * (67 - A.card) + (∑ w ∈ univ \ A, ((A.filter (G.Adj w)).card - 2)) at hInc
  have hIncidence : 33 ≤ G.degree p + (oneContact G A (univ \ A)).card := by
    have := hExtra
    have := hDegree
    have := hInc
    have := hDegSplit
    omega
  exact ⟨p, ⟨⟨hp, hvp, hRow, hOnly, hDom, hMixed, hNoTriple, hIncidence⟩⟩⟩

open Classical in
theorem SevenContext.grade_eight_seven_cone_pure_cap (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) :
    11 ≤ G.degree p ∧ p ∉ pureHighs G H ∧ (pureHighs G H).card ≤ 4 ∧
      (G.degree p ≤ 12 → (pureHighs G H).card ≤ 2) ∧
      (G.degree p = 11 → pureHighs G H = {v}) := by
  let A := bareRow G v
  have hA8 : A.card = 8 := hv8
  have hpA : p ∈ A := by
    change p ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_self _ _
  have hvP : v ∈ pureHighs G H := mem_filter.mpr ⟨hv, c.grade_eight_seven_pure hv hv8 hv7⟩
  have hInc := hCone.incidence
  change 33 ≤ G.degree p + (oneContact G A (univ \ A)).card at hInc
  have hBound {P : Finset (Fin 67)} (hPH : P ⊆ H) (hP : P ⊆ pureHighs G H) :=
    TwelveHighUpper.private_nonpure_weight_total c.fourFree hPH
      (fun x hx => (mem_filter.mp (hP hx)).2) hCone.mixed_adjacent hCone.no_triple
  have hExcluded {P : Finset (Fin 67)} (hvP : v ∈ P) (hPH : P ⊆ H) :
      (oneContact G A ((univ \ A) ∩ (H \ P))).card ≤ ((H \ P).erase p).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxO, hxHP⟩ := mem_inter.mp (mem_filter.mp hx).1
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hxO).2 (he.symm ▸ hpA), hxHP⟩
  have hV : ({v} : Finset (Fin 67)) ⊆ pureHighs G H := singleton_subset_iff.mpr hvP
  have hFirst := hBound (P := {v}) (singleton_subset_iff.mpr hv) hV
  have hOne := hExcluded (P := {v}) (mem_singleton_self v) (singleton_subset_iff.mpr hv)
  have hpDiff : p ∈ H \ {v} := mem_sdiff.mpr ⟨hCone.mate_mem, fun h => hCone.mate_bare.1.ne (mem_singleton.mp h).symm⟩
  rw [card_erase_of_mem hpDiff, card_sdiff_of_subset (singleton_subset_iff.mpr hv), card_singleton, c.twelve] at hOne
  change 5 * (oneContact G A (univ \ A)).card ≤ 10 * A.card +
    3 * (oneContact G A ((univ \ A) ∩ (H \ {v}))).card at hFirst
  have hD11 : 11 ≤ G.degree p := by omega
  have hpNot : p ∉ pureHighs G H := fun h => by
    have hEq := pure_vertex_degree_eq_bare_degree (mem_filter.mp h).2
    have hTop := c.highGrade p hCone.mate_mem
    omega
  let P := pureHighs G H
  have hPH : P ⊆ H := filter_subset _ _
  have hWeight := hBound hPH (show P ⊆ pureHighs G H from Subset.rfl)
  have hCount := hExcluded hvP hPH
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hCone.mate_mem, hpNot⟩), card_sdiff_of_subset hPH, c.twelve] at hCount
  change _ ≤ 12 - P.card - 1 at hCount
  change 5 * (oneContact G A (univ \ A)).card ≤ 10 * A.card +
    3 * (oneContact G A ((univ \ A) ∩ (H \ P))).card at hWeight
  have hD13 := (c.toContext.seven_upper c.spokesCap).degree_le_thirteen p
  have hPA : P = pureHighs G H := rfl
  rw [hPA] at hCount hWeight
  have hPCap : P.card ≤ 4 := by
    change (pureHighs G H).card ≤ 4
    omega
  refine ⟨hD11, hpNot, hPCap, ?_, ?_⟩
  · intro hD
    change (pureHighs G H).card ≤ 2
    omega
  · intro hD
    have hPC1 : P.card = 1 := by
      have hPos : 0 < (pureHighs G H).card := card_pos.mpr ⟨v, hvP⟩
      change (pureHighs G H).card = 1
      omega
    exact (eq_of_subset_of_card_le hV (show P.card ≤ ({v} : Finset (Fin 67)).card by simp [hPC1])).symm

#print axioms SevenContext.grade_eight_seven_cone_pure_cap

end Erdos151.Order67.TwelveHighEleven
