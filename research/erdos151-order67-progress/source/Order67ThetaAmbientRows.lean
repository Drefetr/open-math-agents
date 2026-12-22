import Order67GraphTerminalOverlap
import Order67ThetaLeafRows

/-! Ambient high-row projection and exact receiver overlaps for theta. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Pull an ambient row back to the fourteen theta labels. -/
noncomputable def labelledThetaRow {n : Nat} (e : Fin 14 ↪ Fin n)
    (R : Finset (Fin n)) : Finset (Fin 14) := by
  classical
  exact univ.filter fun j => e j ∈ R

open Classical in
/-- Label intersections count exactly the ambient high intersection. -/
theorem labelled_theta_row_inter_card {n : Nat} (e : Fin 14 ↪ Fin n)
    (K R : Finset (Fin n)) :
    (labelledThetaRow e K ∩ labelledThetaRow e R).card =
      ((K ∩ R) ∩ univ.map e).card := by
  have hImage : (labelledThetaRow e K ∩ labelledThetaRow e R).image e =
      (K ∩ R) ∩ univ.map e := by
    ext x
    simp only [mem_image, mem_inter, labelledThetaRow, mem_filter, mem_univ, true_and,
      mem_map]
    constructor
    · rintro ⟨j, ⟨hjK, hjR⟩, rfl⟩
      exact ⟨⟨hjK, hjR⟩, j, rfl⟩
    · rintro ⟨⟨hxK, hxR⟩, j, rfl⟩
      exact ⟨j, ⟨hxK, hxR⟩, rfl⟩
  rw [← hImage, card_image_of_injective _ e.injective]

open Classical in
/-- Three distinct chosen high bare neighbors give one high excess unit. -/
theorem theta_three_chosen_bare_contacts {n : Nat} {G : SimpleGraph (Fin n)}
    {R H : Finset (Fin n)} {y a b c : Fin n}
    (ha : a ∈ R ∩ H) (hb : b ∈ R ∩ H) (hc : c ∈ R ∩ H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hya : Bare G y a) (hyb : Bare G y b) (hyc : Bare G y c) :
    3 ≤ bareContacts G (R ∩ H) y := by
  have hSub : ({a,b,c} : Finset (Fin n)) ⊆ (R ∩ H).filter (Bare G y) := by
    simp [insert_subset_iff, ha, hb, hc, hya, hyb, hyc]
  simpa [bareContacts, hab, hac, hbc] using card_le_card hSub

open Classical in
/-- A theta receiver with one off-center high excess and at least eight
center contacts has zero low excess. Directed overlap then bounds all
shared high labels by the number of source swaps. -/
theorem theta_ambient_exact_directed_overlap {n : Nat} {G : SimpleGraph (Fin n)}
    {I K H R : Finset (Fin n)} {m : Nat} {source receiver witness : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G source l)
    (hInd : G.IsIndepSet R) (hSourceIn : source ∈ R) (hSourceOut : source ∉ K)
    (hGood : ∀ x ∈ H, ∀ l ∉ H, G.Adj x l → Bare G x l)
    (hReceiverHigh : receiver ∈ H) (hReceiverOut : receiver ∉ R)
    (hFloor : 84 ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2)
    (hRaw : (∑ x ∈ R, bareDegree G x) ≤ 91)
    (hCenter : 8 ≤ bareContacts G R receiver)
    (hWitnessHigh : witness ∈ H) (hWitnessOut : witness ∉ R)
    (hWitnessNe : witness ≠ receiver)
    (hWitnessContacts : 3 ≤ bareContacts G (R ∩ H) witness) :
    ((K ∩ R) ∩ H).card ≤ m := by
  let shared := (K ∩ R) ∩ H
  have hBad : witness ∈ (H \ R).erase receiver := by
    exact mem_erase.mpr ⟨hWitnessNe, mem_sdiff.mpr ⟨hWitnessHigh, hWitnessOut⟩⟩
  have hOne : 1 ≤ ∑ x ∈ (H \ R).erase receiver, (bareContacts G (R ∩ H) x - 2) := by
    have hh := single_le_sum (f := fun x => bareContacts G (R ∩ H) x - 2)
      (fun _ _ => Nat.zero_le _) hBad
    omega
  have hh := ordinary_terminal_directed_raw_bound (shared := shared)
    (floor := 84) (gradeCost := 0) (rawCap := 91) hChain hGain hOld hInd hSourceIn
    hSourceOut (fun _ hx => (mem_inter.mp (mem_inter.mp hx).1).1)
    (fun _ hx => (mem_inter.mp (mem_inter.mp hx).1).2)
    (fun x hx => hGood x (mem_inter.mp hx).2)
    hReceiverHigh hReceiverOut hFloor (by simpa using hRaw)
  change shared.card ≤ m
  omega

open Classical in
/-- The ambient overlap bound expressed directly on theta labels. -/
theorem theta_labelled_exact_directed_overlap {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) {I K R : Finset (Fin n)} {m : Nat}
    {source receiver witness : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G source l)
    (hInd : G.IsIndepSet R) (hSourceIn : source ∈ R) (hSourceOut : source ∉ K)
    (hGood : ∀ x ∈ univ.map e, ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (hReceiverHigh : receiver ∈ univ.map e) (hReceiverOut : receiver ∉ R)
    (hFloor : 84 ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2)
    (hRaw : (∑ x ∈ R, bareDegree G x) ≤ 91)
    (hCenter : 8 ≤ bareContacts G R receiver)
    (hWitnessHigh : witness ∈ univ.map e) (hWitnessOut : witness ∉ R)
    (hWitnessNe : witness ≠ receiver)
    (hWitnessContacts : 3 ≤ bareContacts G (R ∩ univ.map e) witness) :
    (labelledThetaRow e K ∩ labelledThetaRow e R).card ≤ m := by
  rw [labelled_theta_row_inter_card]
  exact theta_ambient_exact_directed_overlap hChain hGain hOld hInd hSourceIn hSourceOut
    hGood hReceiverHigh hReceiverOut hFloor hRaw hCenter hWitnessHigh hWitnessOut
    hWitnessNe hWitnessContacts

@[simp] theorem mem_labelledThetaRow {n : Nat} (e : Fin 14 ↪ Fin n)
    (R : Finset (Fin n)) (j : Fin 14) : j ∈ labelledThetaRow e R ↔ e j ∈ R := by
  classical
  simp [labelledThetaRow]

/-- Ambient information for one of the two theta endpoint receivers.
`keep` is the old-high-retention conclusion of its saturated chain. The raw
and packing fields are the graph-to-packing bridge's actual receiver bounds. -/
structure ThetaAmbientReceiver {n : Nat} (G : SimpleGraph (Fin n))
    (e : Fin 14 ↪ Fin n) (center : Fin 14) (R : Finset (Fin n)) : Prop where
  independent : G.IsIndepSet R
  center_out : e center ∉ R
  floor : 84 ≤ ∑ x ∈ univ \ R, min (bareContacts G R x) 2
  raw : (∑ x ∈ R, bareDegree G x) ≤ 91
  center_contacts : 8 ≤ bareContacts G R (e center)
  keep : ∀ j, ThetaHighAdjacent center j → e j ∈ R
  high_size : (labelledThetaRow e R).card = 7
  leaf_size : (labelledThetaRow e R ∩ thetaLeafMarks).card = 4

open Classical in
/-- Full-high-gain retention gives the endpoint's labelled old-high
retention field directly from its ambient enlargement chain. -/
theorem theta_receiver_keep_of_full_gain {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) {I R : Finset (Fin n)} {center : Fin 14} {m : Nat}
    (hEdges : ∀ i j, ThetaHighAdjacent i j ↔ Bare G (e i) (e j))
    (hChain : OrdinaryEnlargementChain G I R m)
    (hGain : (R ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * m)
    (hOld : ∀ z, Bare G (e center) z → z ∈ I) :
    ∀ j, ThetaHighAdjacent center j → e j ∈ R := by
  have hKeep := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
  intro j hj
  apply hKeep
  exact mem_inter.mpr ⟨hOld (e j) ((hEdges center j).mp hj),
    mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩

open Classical in
/-- An ordinary independent ambient row projects to a theta-independent
labelled row when the labelled bare edges realize the theta relation. -/
theorem theta_labelled_row_independent {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (R : Finset (Fin n))
    (hEdges : ∀ i j, ThetaHighAdjacent i j → Bare G (e i) (e j))
    (hInd : G.IsIndepSet R) : ThetaHighIndependent (labelledThetaRow e R) := by
  intro i hi j hj hij
  have hBare := hEdges i j hij
  exact hInd ((mem_labelledThetaRow e R i).mp hi) ((mem_labelledThetaRow e R j).mp hj)
    hBare.1.ne hBare.1

open Classical in
/-- The actual ambient source chain and two endpoint receivers cannot
realize the theta high graph. The source rank premise is the already-proved
XI/XII leaf-rank classification projected to labels. -/
theorem theta_ambient_source_receiver_contradiction {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (I K R12 R13 : Finset (Fin n)) (m : Nat)
    (hEdges : ∀ i j, ThetaHighAdjacent i j ↔ Bare G (e i) (e j))
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ univ.map e).card = (I ∩ univ.map e).card + 2 * m)
    (hOld : ∀ l ∈ I, Bare G (e 0) l)
    (hKInd : G.IsIndepSet K) (hOldMate : e 6 ∈ I)
    (hRank : (m = 2 ∧ (labelledThetaRow e K).card = 5 ∧
        (labelledThetaRow e K \ thetaLeafMarks).card = 4) ∨
      (m = 3 ∧ (labelledThetaRow e K).card = 7))
    (hGood : ∀ x ∈ univ.map e, ∀ l ∉ univ.map e, G.Adj x l → Bare G x l)
    (h12 : ThetaAmbientReceiver G e 12 R12) (h13 : ThetaAmbientReceiver G e 13 R13) : False := by
  let H := univ.map e
  have hHigh (j : Fin 14) : e j ∈ H := mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hSixIn : e 6 ∈ K :=
    (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
      (mem_inter.mpr ⟨hOldMate, hHigh 6⟩)
  have hZeroOut : e 0 ∉ K := by
    intro hZeroIn
    have hBare := (hEdges 0 6).mp (by decide)
    exact hKInd hZeroIn hSixIn hBare.1.ne hBare.1
  have hInd (R : Finset (Fin n)) (hR : G.IsIndepSet R) :
      ThetaHighIndependent (labelledThetaRow e R) :=
    theta_labelled_row_independent e R (fun i j => (hEdges i j).mp) hR
  have hLeft : labelledThetaRow e R12 = thetaLeftSupport :=
    theta_left_high_row_eq _ (hInd R12 h12.independent)
      (fun j hj => (mem_labelledThetaRow e R12 j).mpr (h12.keep j hj))
      h12.high_size h12.leaf_size
  have hRight : labelledThetaRow e R13 = thetaRightSupport :=
    theta_right_high_row_eq _ (hInd R13 h13.independent)
      (fun j hj => (mem_labelledThetaRow e R13 j).mpr (h13.keep j hj))
      h13.high_size h13.leaf_size
  have hLmem {j : Fin 14} (hj : j ∈ thetaLeftSupport) : e j ∈ R12 ∩ H :=
    mem_inter.mpr ⟨(mem_labelledThetaRow e R12 j).mp (hLeft.symm ▸ hj), hHigh j⟩
  have hRmem {j : Fin 14} (hj : j ∈ thetaRightSupport) : e j ∈ R13 ∩ H :=
    mem_inter.mpr ⟨(mem_labelledThetaRow e R13 j).mp (hRight.symm ▸ hj), hHigh j⟩
  have hLbad : 3 ≤ bareContacts G (R12 ∩ H) (e 11) := by
    apply theta_three_chosen_bare_contacts (hLmem (by decide : (5 : Fin 14) ∈ thetaLeftSupport))
      (hLmem (by decide : (10 : Fin 14) ∈ thetaLeftSupport))
      (hLmem (by decide : (13 : Fin 14) ∈ thetaLeftSupport))
    · exact fun h => (by decide : (5 : Fin 14) ≠ 10) (e.injective h)
    · exact fun h => (by decide : (5 : Fin 14) ≠ 13) (e.injective h)
    · exact fun h => (by decide : (10 : Fin 14) ≠ 13) (e.injective h)
    · exact (hEdges 11 5).mp (by decide)
    · exact (hEdges 11 10).mp (by decide)
    · exact (hEdges 11 13).mp (by decide)
  have hRbad : 3 ≤ bareContacts G (R13 ∩ H) (e 10) := by
    apply theta_three_chosen_bare_contacts (hRmem (by decide : (4 : Fin 14) ∈ thetaRightSupport))
      (hRmem (by decide : (11 : Fin 14) ∈ thetaRightSupport))
      (hRmem (by decide : (12 : Fin 14) ∈ thetaRightSupport))
    · exact fun h => (by decide : (4 : Fin 14) ≠ 11) (e.injective h)
    · exact fun h => (by decide : (4 : Fin 14) ≠ 12) (e.injective h)
    · exact fun h => (by decide : (11 : Fin 14) ≠ 12) (e.injective h)
    · exact (hEdges 10 4).mp (by decide)
    · exact (hEdges 10 11).mp (by decide)
    · exact (hEdges 10 12).mp (by decide)
  have hLeftOverlap : (labelledThetaRow e K ∩ thetaLeftSupport).card ≤ m := by
    rw [← hLeft]
    apply theta_labelled_exact_directed_overlap e hChain hGain hOld h12.independent
      ((mem_inter.mp (hLmem (by decide : (0 : Fin 14) ∈ thetaLeftSupport))).1) hZeroOut
      hGood (hHigh 12) h12.center_out h12.floor h12.raw h12.center_contacts (hHigh 11)
    · intro h
      have hh : (11 : Fin 14) ∈ thetaLeftSupport := hLeft ▸ (mem_labelledThetaRow e R12 11).mpr h
      exact (by decide : (11 : Fin 14) ∉ thetaLeftSupport) hh
    · exact fun h => (by decide : (11 : Fin 14) ≠ 12) (e.injective h)
    · exact hLbad
  have hRightOverlap : (labelledThetaRow e K ∩ thetaRightSupport).card ≤ m := by
    rw [← hRight]
    apply theta_labelled_exact_directed_overlap e hChain hGain hOld h13.independent
      ((mem_inter.mp (hRmem (by decide : (0 : Fin 14) ∈ thetaRightSupport))).1) hZeroOut
      hGood (hHigh 13) h13.center_out h13.floor h13.raw h13.center_contacts (hHigh 10)
    · intro h
      have hh : (10 : Fin 14) ∈ thetaRightSupport := hRight ▸ (mem_labelledThetaRow e R13 10).mpr h
      exact (by decide : (10 : Fin 14) ∉ thetaRightSupport) hh
    · exact fun h => (by decide : (10 : Fin 14) ≠ 13) (e.injective h)
    · exact hRbad
  exact theta_leaf_high_row_contradiction _ m (hInd K hKInd)
    ((mem_labelledThetaRow e K 0).not.mpr hZeroOut)
    ((mem_labelledThetaRow e K 6).mpr hSixIn) hRank hLeftOverlap hRightOverlap

end Erdos151.Order67
