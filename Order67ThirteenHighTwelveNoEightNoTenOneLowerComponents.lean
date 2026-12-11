import Order67ThirteenHighTwelveNoEightNoTenOneLowerRegular

/-! Saturated supports are bipartitions of the two-regular high graph, and remain balanced on closed components. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem regular_support_edge_crosses
    {G : SimpleGraph (Fin 67)} {P S : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) (hS : S.card = 6)
    {x y : Fin 67} (hx : x ∈ P) (hy : y ∈ P) (hxy : Bare G x y) :
    x ∈ S ↔ y ∉ S := by
  constructor
  · intro hxS hyS
    exact hInd hxS hyS hxy.1.ne hxy.1
  · intro hyS
    have hCol := (rank_twelve_regular_high_support_cap hP hDeg hSP hInd).2 hS y
      (mem_sdiff.mpr ⟨hy, hyS⟩)
    exact neighbor_mem_of_full_contacts hSP (by rw [hDeg y hy, hCol]) hx (flipBare hxy)

open Classical in
theorem regular_closed_support_balance
    {G : SimpleGraph (Fin 67)} {P S C : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) (hS : S.card = 6)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C) :
    (C ∩ S).card = (C \ S).card := by
  have hIn (v : Fin 67) (hv : v ∈ C) : bareContacts G C v = 2 := by
    have he : C.filter (Bare G v) = P.filter (Bare G v) := by
      apply Subset.antisymm (filter_subset_filter _ hCP)
      intro w hw
      obtain ⟨hwP, hvw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hClosed v hv w hwP hvw, hvw⟩
    change (C.filter (Bare G v)).card = 2
    rw [he]
    exact hDeg v (hCP hv)
  have hOut (v : Fin 67) (hv : v ∈ C \ S) : bareContacts G (C ∩ S) v = 2 := by
    obtain ⟨hvC, hvS⟩ := mem_sdiff.mp hv
    have he : (C ∩ S).filter (Bare G v) = C.filter (Bare G v) := by
      apply Subset.antisymm (filter_subset_filter _ inter_subset_left)
      intro w hw
      obtain ⟨hwC, hvw⟩ := mem_filter.mp hw
      have hwS : w ∈ S := (regular_support_edge_crosses hP hDeg hSP hInd hS
        (hCP hwC) (hCP hvC) (flipBare hvw)).mpr hvS
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hwC, hwS⟩, hvw⟩
    change ((C ∩ S).filter (Bare G v)).card = 2
    rw [he]
    exact hIn v hvC
  have h := sum_outside_contacts (H := C) (X := C ∩ S) (hInd.mono (coe_subset.mpr inter_subset_right))
  have hId : C \ (C ∩ S) = C \ S := sdiff_inter_self_left C S
  rw [hId] at h
  have hInSum : (∑ v ∈ C ∩ S, bareContacts G C v) = 2 * (C ∩ S).card := by
    rw [show (∑ v ∈ C ∩ S, bareContacts G C v) = ∑ _v ∈ C ∩ S, (2 : ℕ) from
      sum_congr rfl (fun v hv => hIn v (mem_inter.mp hv).1)]
    simp [Nat.mul_comm]
  have hOutSum : (∑ v ∈ C \ S, bareContacts G (C ∩ S) v) = 2 * (C \ S).card := by
    rw [show (∑ v ∈ C \ S, bareContacts G (C ∩ S) v) = ∑ _v ∈ C \ S, (2 : ℕ) from
      sum_congr rfl hOut]
    simp [Nat.mul_comm]
  omega

def bareGraphOn (G : SimpleGraph (Fin 67)) (P : Finset (Fin 67)) :
    SimpleGraph {v : Fin 67 // v ∈ P} where
  Adj v w := Bare G v.val w.val
  symm := ⟨fun _ _ h => flipBare h⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
theorem regular_support_agreement_along_walks
    {G : SimpleGraph (Fin 67)} {P S T : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hTP : T ⊆ P) (hS : S.card = 6) (hT : T.card = 6)
    (hSInd : G.IsIndepSet S) (hTInd : G.IsIndepSet T)
    {x y : {v : Fin 67 // v ∈ P}} (hxy : (bareGraphOn G P).Reachable x y) :
    (x.val ∈ S ↔ x.val ∈ T) ↔ (y.val ∈ S ↔ y.val ∈ T) := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => rfl
  | @cons v w z hEdge _ ih =>
      have hSFlip := regular_support_edge_crosses hP hDeg hSP hSInd hS v.property w.property hEdge
      have hTFlip := regular_support_edge_crosses hP hDeg hTP hTInd hT v.property w.property hEdge
      tauto

open Classical in
theorem regular_closed_support_side_ge_two
    {G : SimpleGraph (Fin 67)} {P S C : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) (hS : S.card = 6)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C)
    (hC : C.Nonempty) : 2 ≤ (C ∩ S).card ∧ 2 ≤ (C \ S).card := by
  obtain ⟨v, hvC⟩ := hC
  have hData := regular_closed_support_balance hP hDeg hSP hInd hS hCP hClosed
  have hvP := hCP hvC
  have hV2 : (P.filter (Bare G v)).card = 2 := hDeg v hvP
  by_cases hvS : v ∈ S
  · have hSub : P.filter (Bare G v) ⊆ C \ S := by
      intro w hw
      obtain ⟨hwP, hvw⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨hClosed v hvC w hwP hvw,
        (regular_support_edge_crosses hP hDeg hSP hInd hS hvP hwP hvw).mp hvS⟩
    have h := card_le_card hSub
    omega
  · have hSub : P.filter (Bare G v) ⊆ C ∩ S := by
      intro w hw
      obtain ⟨hwP, hvw⟩ := mem_filter.mp hw
      exact mem_inter.mpr ⟨hClosed v hvC w hwP hvw,
        (regular_support_edge_crosses hP hDeg hSP hInd hS hwP hvP (flipBare hvw)).mpr hvS⟩
    have h := card_le_card hSub
    omega

#print axioms regular_support_edge_crosses
#print axioms regular_closed_support_balance
#print axioms regular_support_agreement_along_walks
#print axioms regular_closed_support_side_ge_two

open Classical in
noncomputable def bareComponent
    (G : SimpleGraph (Fin 67)) (P : Finset (Fin 67)) (a : {v : Fin 67 // v ∈ P}) :
    Finset (Fin 67) :=
  P.filter (fun v => ∃ hv : v ∈ P, (bareGraphOn G P).Reachable a ⟨v, hv⟩)

open Classical in
theorem bareComponent_closed
    {G : SimpleGraph (Fin 67)} {P : Finset (Fin 67)} {a : {v : Fin 67 // v ∈ P}}
    {v w : Fin 67} (hv : v ∈ bareComponent G P a) (hw : w ∈ P) (hvw : Bare G v w) :
    w ∈ bareComponent G P a := by
  obtain ⟨_, hvP, hPath⟩ := mem_filter.mp hv
  have he : (bareGraphOn G P).Adj ⟨v, hvP⟩ ⟨w, hw⟩ := hvw
  exact mem_filter.mpr ⟨hw, hw, hPath.trans he.reachable⟩

open Classical in
theorem regular_support_component_sides
    {G : SimpleGraph (Fin 67)} {P S T : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hTP : T ⊆ P) (hS : S.card = 6) (hT : T.card = 6)
    (hSInd : G.IsIndepSet S) (hTInd : G.IsIndepSet T) (a : {v : Fin 67 // v ∈ P}) :
    let C := bareComponent G P a
    C ∩ S = C ∩ T ∨ C ∩ S = C \ T := by
  intro C
  have hAgree (v : Fin 67) (hv : v ∈ C) : (a.val ∈ S ↔ a.val ∈ T) ↔ (v ∈ S ↔ v ∈ T) := by
    obtain ⟨_, hvP, hPath⟩ := mem_filter.mp hv
    exact regular_support_agreement_along_walks hP hDeg hSP hTP hS hT hSInd hTInd hPath
  by_cases h : a.val ∈ S ↔ a.val ∈ T
  · left
    ext v
    simp only [mem_inter]
    exact ⟨fun ⟨hvC, hvS⟩ => ⟨hvC, ((hAgree v hvC).mp h).mp hvS⟩,
      fun ⟨hvC, hvT⟩ => ⟨hvC, ((hAgree v hvC).mp h).mpr hvT⟩⟩
  · right
    ext v
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨hvC, hvS⟩ => ⟨hvC, by have hn := fun hv => h ((hAgree v hvC).mpr hv); tauto⟩,
      fun ⟨hvC, hvT⟩ => ⟨hvC, by have hn := fun hv => h ((hAgree v hvC).mpr hv); tauto⟩⟩

#print axioms regular_support_component_sides

open Classical in
theorem bareComponents_partition
    {G : SimpleGraph (Fin 67)} {P : Finset (Fin 67)} :
    let F := P.attach.image (bareComponent G P)
    F.biUnion id = P ∧ (F : Set (Finset (Fin 67))).PairwiseDisjoint id := by
  intro F
  constructor
  · ext v
    constructor
    · intro h
      obtain ⟨C, hC, hv⟩ := mem_biUnion.mp h
      obtain ⟨a, _, ha⟩ := mem_image.mp hC
      change v ∈ C at hv
      rw [← ha] at hv
      exact (mem_filter.mp hv).1
    · intro hv
      let x : {v : Fin 67 // v ∈ P} := ⟨v, hv⟩
      have hF : bareComponent G P x ∈ F := mem_image.mpr ⟨x, mem_attach _ _, rfl⟩
      exact mem_biUnion.mpr ⟨bareComponent G P x, hF,
        mem_filter.mpr ⟨hv, hv, SimpleGraph.Reachable.refl _⟩⟩
  · intro A hA B hB hne
    change Disjoint A B
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := mem_image.mp hB
    obtain ⟨_, hvP, hva⟩ := mem_filter.mp hvA
    obtain ⟨_, hvP', hvb⟩ := mem_filter.mp hvB
    have hab : (bareGraphOn G P).Reachable a b := hva.trans hvb.symm
    apply hne
    ext w
    simp only [bareComponent, mem_filter]
    exact ⟨fun ⟨hw, hwP, haw⟩ => ⟨hw, hwP, hab.symm.trans haw⟩,
      fun ⟨hw, hwP, hbw⟩ => ⟨hw, hwP, hab.trans hbw⟩⟩

open Classical in
theorem regular_support_component_count
    {G : SimpleGraph (Fin 67)} {P S : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) (hS : S.card = 6) :
    let F := P.attach.image (bareComponent G P)
    F.card ≤ 3 ∧ ∑ C ∈ F, (C ∩ S).card = 6 ∧
      ∀ C ∈ F, 2 ≤ (C ∩ S).card ∧ C.card = 2 * (C ∩ S).card := by
  intro F
  obtain ⟨hCover, hUnique⟩ := bareComponents_partition (G := G) (P := P)
  have hSides (C : Finset (Fin 67)) (hC : C ∈ F) :
      2 ≤ (C ∩ S).card ∧ C.card = 2 * (C ∩ S).card := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    have hCP : bareComponent G P x ⊆ P := filter_subset _ _
    have hClosed : ∀ v ∈ bareComponent G P x, ∀ w ∈ P, Bare G v w → w ∈ bareComponent G P x :=
      fun _ hv _ hw h => bareComponent_closed hv hw h
    have hxC : x.val ∈ bareComponent G P x :=
      mem_filter.mpr ⟨x.property, x.property, SimpleGraph.Reachable.refl _⟩
    have hs := regular_closed_support_side_ge_two hP hDeg hSP hInd hS hCP hClosed ⟨_, hxC⟩
    have hBalance := regular_closed_support_balance hP hDeg hSP hInd hS hCP hClosed
    have hPart := card_sdiff_add_card_inter (bareComponent G P x) S
    omega
  have hTotal : (∑ C ∈ F, C.card) = 12 := by
    have h := card_biUnion hUnique
    change (F.biUnion id).card = ∑ C ∈ F, C.card at h
    rw [hCover, hP] at h
    exact h.symm
  have hLower : 4 * F.card ≤ ∑ C ∈ F, C.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := F) (f := fun _ => (4 : ℕ)) (g := fun C => C.card) (fun C hC => by
        obtain ⟨h, he⟩ := hSides C hC
        omega))
  have hSum : (∑ C ∈ F, C.card) = 2 * ∑ C ∈ F, (C ∩ S).card := by
    rw [mul_sum]
    exact sum_congr rfl (fun C hC => (hSides C hC).2)
  exact ⟨by omega, by omega, hSides⟩

#print axioms bareComponents_partition
#print axioms regular_support_component_count

open Classical in
theorem regular_closed_bare_independent_cap
    {G : SimpleGraph (Fin 67)} {P C M : Finset (Fin 67)}
    (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C)
    (hM : ∀ v ∈ M, ∀ w ∈ M, ¬ Bare G v w) :
    2 * (C ∩ M).card ≤ C.card := by
  let D := C ∩ M
  have hDC : D ⊆ C := inter_subset_left
  have hRow (v : Fin 67) (hv : v ∈ D) : (C \ D).filter (Bare G v) = P.filter (Bare G v) := by
    refine Subset.antisymm (filter_subset_filter _ (sdiff_subset.trans hCP)) ?_
    intro w hw
    obtain ⟨hwP, hvw⟩ := mem_filter.mp hw
    have hwC := hClosed v (hDC hv) w hwP hvw
    have hwD : w ∉ D := fun h => hM v (mem_inter.mp hv).2 w (mem_inter.mp h).2 hvw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwC, hwD⟩, hvw⟩
  have hSum : (∑ v ∈ D, bareContacts G (C \ D) v) = 2 * D.card := by
    rw [show (∑ v ∈ D, bareContacts G (C \ D) v) = ∑ _v ∈ D, (2 : ℕ) from
      sum_congr rfl (by
        intro v hv
        change ((C \ D).filter (Bare G v)).card = 2
        rw [hRow v hv]
        exact hDeg v (hCP (hDC hv)))]
    simp [Nat.mul_comm]
  have hUpper : (∑ v ∈ C \ D, bareContacts G D v) ≤ 2 * (C \ D).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := C \ D) (f := bareContacts G D) (g := fun _ => (2 : ℕ)) (fun v hv =>
        (card_le_card (filter_subset_filter (Bare G v) (hDC.trans hCP))).trans
          (hDeg v (hCP (mem_sdiff.mp hv).1)).le))
  rw [sum_bareContacts_comm] at hSum
  have hCard := card_sdiff_of_subset hDC
  change 2 * D.card ≤ C.card
  omega

#print axioms regular_closed_bare_independent_cap
end Erdos151.Order67.RankTwelveCrossing
