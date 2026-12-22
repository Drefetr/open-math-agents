import Order67TwelveHighElevenSevenConeProfile
import Order67TwelveHighElevenSevenNoEightGrade

/-! Crossing restrictions for the exceptional high in a mixed-pair cone profile. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts retained_center_contact)
open ManyHigh (bareRow bare_row_cut markedShortage)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_cone_symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

open Classical in
private theorem bare_contacts_insert {q w : Fin 67} {Q : Finset (Fin 67)} (hqQ : q ∉ Q) :
    bareContacts G (insert q Q) w = bareContacts G Q w + (if Bare G w q then 1 else 0) := by
  unfold bareContacts
  by_cases h : Bare G w q <;> simp [filter_insert, h, hqQ]

open Classical in
theorem SevenContext.mixed_cone_exceptional_high_spokes (c : SevenContext G H)
    {v p : Fin 67} {I : Finset (Fin 67)} (hv : v ∈ H)
    (hOnly : ∀ w ∈ H, Bare G v w → w = p) (h : MixedConeTen G H v p I) :
    let q := h.exceptional
    let S := bareRow G q ∩ H
    let A := (I ∩ H).erase q
    (∀ w ∈ S.erase v, bareContacts G A w = 1 ∧ spokes G H w ≤ 6) ∧
    (∀ w ∈ (H \ insert q S) \ I, w ≠ v → bareContacts G A w = 2) ∧
    OrdinaryLocal G (bareRow G q) := by
  dsimp only
  let q := h.exceptional
  let B := bareRow G q
  let S := B ∩ H
  let A := (I ∩ H).erase q
  have hqI : q ∈ I ∩ H := h.exceptional_mem
  have hqH := (mem_inter.mp hqI).2
  have hqB : q ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ q
  have hB10 : B.card = 10 := h.exceptional_grade
  have hq4 := h.exceptional_spokes
  have hA : insert q A = I ∩ H := insert_erase hqI
  have hqA : q ∉ A := notMem_erase _ _
  have hS6 : S.card = 6 := by
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hCut
    have hq10 : bareDegree G q = 10 := h.exceptional_grade
    change spokes G H q = 4 at hq4
    omega
  have hOld (w : Fin 67) (hw : w ∈ B) : Bare G q w := (mem_filter.mp hw).2
  have hOut (w : Fin 67) (hw : w ∈ S) : w ∉ I := fun hwI =>
    h.indep (mem_inter.mp hqI).1 hwI (hOld w (mem_inter.mp hw).1).1.ne (hOld w (mem_inter.mp hw).1).1
  have hSAt (w : Fin 67) (hw : w ∈ S.erase v) : bareContacts G A w = 1 ∧ spokes G H w ≤ 6 := by
    have hwS := mem_of_mem_erase hw
    have hwH := (mem_inter.mp hwS).2
    have hEdge := bare_cone_symm (hOld w (mem_inter.mp hwS).1)
    have hCross := h.contacts w (mem_sdiff.mpr ⟨hwH, hOut w hwS⟩) (ne_of_mem_erase hw)
    rw [← hA, bare_contacts_insert hqA, if_pos hEdge] at hCross
    have hMono : bareContacts G (I ∩ H) w ≤ bareContacts G H w :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    rw [← hA, bare_contacts_insert hqA, if_pos hEdge] at hMono
    have hTop := c.spokesCap w hwH
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    by_cases hw7 : spokes G H w = 7
    · have := c.sevenGrade w hwH hw7
      omega
    · omega
  have hWAt (w : Fin 67) (hw : w ∈ (H \ insert q S) \ I) (hwv : w ≠ v) : bareContacts G A w = 2 := by
    obtain ⟨hwW, hwI⟩ := mem_sdiff.mp hw
    obtain ⟨hwH, hwQ⟩ := mem_sdiff.mp hwW
    have hwq : ¬ Bare G w q := fun he => hwQ (mem_insert_of_mem
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, bare_cone_symm he⟩, hwH⟩))
    have hCross := h.contacts w (mem_sdiff.mpr ⟨hwH, hwI⟩) hwv
    rw [← hA, bare_contacts_insert hqA, if_neg hwq, add_zero] at hCross
    exact hCross
  refine ⟨hSAt, hWAt, ?_⟩
  change OrdinaryLocal G B
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
  have hJ11 : J.card = 11 := by have := hStep.size; omega
  have hJLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hqJ := (retained_center_contact hOld hJ hChain (by omega)).1
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := q)
  change spokes G H q ≤ bareContacts G (B \ H) q at hKeep
  change spokes G H q = 4 at hq4
  have hKeepJ := low_bare_contacts_after_enlargement (H := H) q hStep
  have hMarked := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hJ
    (mem_sdiff.mpr ⟨hqH, hqJ⟩)
  let D := S.erase v
  have hD5 : 5 ≤ D.card := by
    change 5 ≤ (S.erase v).card
    have := pred_card_le_card_erase (s := S) (a := v)
    omega
  have hRetain := enlargement_chain_retains_lows hChain (empty_subset B)
    ((erase_subset v S).trans inter_subset_left) (by simp)
  simp only [empty_sdiff, card_empty, Nat.sub_zero] at hRetain
  change D.card - 1 ≤ (D ∩ J).card at hRetain
  have hSub : D ∩ J ⊆ (J ∩ H) \ sevenHighs G H := by
    intro w hw
    obtain ⟨hwD, hwJ⟩ := mem_inter.mp hw
    have hwH := (mem_inter.mp (mem_of_mem_erase hwD)).2
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hwJ, hwH⟩, fun hwT => by
      have := (mem_filter.mp hwT).2
      have := (hSAt w hwD).2
      omega⟩
  have hLoss := (card_le_card hSub).trans (c.nonseven_high_count_le_loss J)
  omega

open Classical in
theorem SevenContext.mixed_cone_exceptional_is_mate (c : SevenContext G H)
    {v p : Fin 67} {I : Finset (Fin 67)} (hv : v ∈ H) (hp : p ∈ H)
    (hvp : Bare G v p) (hOnly : ∀ w ∈ H, Bare G v w → w = p)
    (h : MixedConeTen G H v p I) : h.exceptional = p := by
  by_contra hNe
  let q := h.exceptional
  let B := bareRow G q
  let S := B ∩ H
  have hqH : q ∈ H := (mem_inter.mp h.exceptional_mem).2
  have hqI : q ∈ I := (mem_inter.mp h.exceptional_mem).1
  have hvq : v ≠ q := fun he => h.omitted (he.symm ▸ hqI)
  have hq4 : spokes G H q = 4 := h.exceptional_spokes
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ q
  have hB10 : B.card = 10 := h.exceptional_grade
  have hqB : q ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hS6 : S.card = 6 := by
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = B.card at hCut
    omega
  obtain ⟨hSAt, _, hLocal⟩ := c.mixed_cone_exceptional_high_spokes hv hOnly h
  have hvB : v ∉ B := fun hvB => hNe (hOnly q hqH (bare_cone_symm (mem_filter.mp hvB).2))
  have hpB : p ∉ B := fun hpB => h.indep hqI h.mate hNe (mem_filter.mp hpB).2.1
  have hNo : bareContacts G S v = 0 := by
    change (S.filter (Bare G v)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwS, he⟩ := mem_filter.mp hw
    obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
    exact hpB ((hOnly w hwH he) ▸ hwB)
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hMark := c.toContext.seven_marked_budget_with_shortage c.spokesCap hB (mem_sdiff.mpr ⟨hqH, hqB⟩)
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := q)
  change spokes G H q ≤ bareContacts G (B \ H) q at hKeep
  have hDef (w : Fin 67) (hw : w ∈ S) : 1 ≤ 7 - spokes G H w := by
    have hwE : w ∈ S.erase v := mem_erase.mpr ⟨fun he => hvB (he ▸ (mem_inter.mp hw).1), hw⟩
    have := (hSAt w hwE).2
    omega
  have hLoss := sum_le_sum hDef
  change (∑ _w ∈ S, (1 : Nat)) ≤ sevenSpokeLoss G H B at hLoss
  simp [hS6] at hLoss
  have hShort := single_le_sum (s := (H \ B).erase q) (f := fun x => 2 - bareContacts G S x)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hvq, mem_sdiff.mpr ⟨hv, hvB⟩⟩)
  change 2 - bareContacts G S v ≤ markedShortage G H B q at hShort
  omega

#print axioms SevenContext.mixed_cone_exceptional_is_mate

end Erdos151.Order67.TwelveHighEleven
