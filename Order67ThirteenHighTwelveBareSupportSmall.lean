import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponents

/-! Small degree-one-or-two graphs force a vertex into every five-vertex bipartition side. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem bare_independent_size_of_degree_one_or_two
    {G : SimpleGraph (Fin 67)} {P X : Finset (Fin 67)}
    (hDeg : ∀ v ∈ P, 1 ≤ bareContacts G P v ∧ bareContacts G P v ≤ 2)
    (hSub : X ⊆ P) (hInd : ∀ v ∈ X, ∀ w ∈ X, ¬ Bare G v w) : 3 * X.card ≤ 2 * P.card := by
  have hRow (v : Fin 67) (hv : v ∈ X) : bareContacts G P v = bareContacts G (P \ X) v := by
    have he : P.filter (Bare G v) = (P \ X).filter (Bare G v) := by
      ext w
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun ⟨hw, hvw⟩ => ⟨⟨hw, fun hx => hInd v hv w hx hvw⟩, hvw⟩, fun h => ⟨h.1.1, h.2⟩⟩
    exact congrArg Finset.card he
  have hLo : X.card ≤ ∑ v ∈ X, bareContacts G (P \ X) v := by
    simpa using sum_le_sum (s := X) (f := fun _ => (1 : ℕ)) (g := bareContacts G (P \ X))
      (fun v hv => hRow v hv ▸ (hDeg v (hSub hv)).1)
  rw [sum_bareContacts_comm X (P \ X)] at hLo
  have hUp := sum_le_sum (s := P \ X) (f := bareContacts G X) (g := fun _ => (2 : ℕ)) (fun v hv =>
    (card_le_card (filter_subset_filter (Bare G v) hSub)).trans (hDeg v (mem_sdiff.mp hv).1).2)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset hSub] at hUp
  have hc := card_le_card hSub
  omega

open Classical in
theorem bipartition_on_bare_component
    {G : SimpleGraph (Fin 67)} {P S T : Finset (Fin 67)}
    (hS : ∀ x ∈ P, ∀ y ∈ P, Bare G x y → (x ∈ S ↔ y ∉ S))
    (hT : ∀ x ∈ P, ∀ y ∈ P, Bare G x y → (x ∈ T ↔ y ∉ T))
    (a : {v : Fin 67 // v ∈ P}) :
    let C := bareComponent G P a
    C ∩ S = C ∩ T ∨ C ∩ S = C \ T := by
  intro C
  have hWalk {x y : {v : Fin 67 // v ∈ P}} (h : (bareGraphOn G P).Reachable x y) :
      (x.val ∈ S ↔ x.val ∈ T) ↔ (y.val ∈ S ↔ y.val ∈ T) := by
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | @cons v w z hEdge _ ih =>
      have hs := hS v.val v.property w.val w.property hEdge
      have ht := hT v.val v.property w.val w.property hEdge
      tauto
  have hAgree (v : Fin 67) (hv : v ∈ C) : (a.val ∈ S ↔ a.val ∈ T) ↔ (v ∈ S ↔ v ∈ T) := by
    obtain ⟨_, hvP, hPath⟩ := mem_filter.mp hv
    exact hWalk hPath
  by_cases h : a.val ∈ S ↔ a.val ∈ T
  · left
    ext v
    simp only [mem_inter]
    exact ⟨fun ⟨hvC, hvS⟩ => ⟨hvC, ((hAgree v hvC).mp h).mp hvS⟩,
      fun ⟨hvC, hvT⟩ => ⟨hvC, ((hAgree v hvC).mp h).mpr hvT⟩⟩
  · right
    ext v
    simp only [mem_inter, mem_sdiff]
    constructor <;> rintro ⟨hvC, hv⟩ <;> refine ⟨hvC, ?_⟩ <;>
      have hn := fun he => h ((hAgree v hvC).mpr he) <;> tauto

open Classical in
theorem bare_small_five_bipartition_required_vertex
    {G : SimpleGraph (Fin 67)} {P S : Finset (Fin 67)}
    (hP : P.card ≤ 8) (hDeg : ∀ v ∈ P, 1 ≤ bareContacts G P v ∧ bareContacts G P v ≤ 2)
    (hSP : S ⊆ P) (hS5 : S.card = 5)
    (hS : ∀ x ∈ P, ∀ y ∈ P, Bare G x y → (x ∈ S ↔ y ∉ S)) :
    ∃ x ∈ P, ∀ (T : Finset (Fin 67)), T ⊆ P → T.card = 5 →
      (∀ x ∈ P, ∀ y ∈ P, Bare G x y → (x ∈ T ↔ y ∉ T)) → x ∈ T := by
  let F := P.attach.image (bareComponent G P)
  obtain ⟨hCover, hSep⟩ := bareComponents_partition (G := G) (P := P)
  change F.biUnion id = P at hCover
  change (F : Set (Finset (Fin 67))).PairwiseDisjoint id at hSep
  have hTotal := card_biUnion hSep
  change (F.biUnion id).card = ∑ C ∈ F, C.card at hTotal
  rw [hCover] at hTotal
  have hCardS := card_biUnion (show (F : Set (Finset (Fin 67))).PairwiseDisjoint (fun C => C ∩ S) from
    fun C hC D hD hCD => (hSep hC hD hCD).mono inter_subset_left inter_subset_left)
  have he : F.biUnion (fun C => C ∩ S) = S := by
    ext x
    constructor
    · intro h
      obtain ⟨_, _, hx⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hx).2
    · intro hx
      have hc : x ∈ F.biUnion id := hCover.symm ▸ hSP hx
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨C, hC, mem_inter.mpr ⟨hxC, hx⟩⟩
  rw [he, hS5] at hCardS
  obtain ⟨C, hC, hBig⟩ : ∃ C ∈ F, C.card < 2 * (C ∩ S).card := by
    by_contra! h
    have hu := sum_le_sum h
    rw [← mul_sum, ← hCardS, ← hTotal] at hu
    omega
  obtain ⟨a, _, rfl⟩ := mem_image.mp hC
  let C := bareComponent G P a
  change C.card < 2 * (C ∩ S).card at hBig
  have hCP : C ⊆ P := filter_subset _ _
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ S).card from by omega)
  exact ⟨x, hCP (mem_inter.mp hx).1, fun T hTP hT5 hT => by
    by_contra hxT
    have hEq : C ∩ S = C \ T := (bipartition_on_bare_component hS hT a).resolve_left (fun e => hxT (mem_inter.mp (e ▸ hx)).2)
    let Y := (C ∩ S) ∪ (T \ C)
    have hd : Disjoint (C ∩ S) (T \ C) := disjoint_left.mpr fun v hv hvt => (mem_sdiff.mp hvt).2 (mem_inter.mp hv).1
    have hYP : Y ⊆ P := union_subset (inter_subset_left.trans hCP) (sdiff_subset.trans hTP)
    have hYInd (v : Fin 67) (hv : v ∈ Y) (w : Fin 67) (hw : w ∈ Y) (hvw : Bare G v w) : False := by
      have hvP := hYP hv
      have hwP := hYP hw
      rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
      · exact (hS v hvP w hwP hvw).mp (mem_inter.mp hv).2 (mem_inter.mp hw).2
      · exact (mem_sdiff.mp hw).2 (bareComponent_closed (mem_inter.mp hv).1 hwP hvw)
      · exact (mem_sdiff.mp hv).2 (bareComponent_closed (mem_inter.mp hw).1 hvP (flipBare hvw))
      · exact (hT v hvP w hwP hvw).mp (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1
    have hCap := bare_independent_size_of_degree_one_or_two hDeg hYP hYInd
    change 3 * ((C ∩ S) ∪ (T \ C)).card ≤ 2 * P.card at hCap
    rw [card_union_of_disjoint hd] at hCap
    have hs := card_sdiff_add_card_inter C T
    have ht := card_sdiff_add_card_inter T C
    rw [hT5, inter_comm T C] at ht
    rw [← hEq] at hs
    omega⟩

#print axioms bare_small_five_bipartition_required_vertex
end Erdos151.Order67.RankTwelveCrossing
