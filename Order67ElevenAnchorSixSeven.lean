import Order67ElevenAnchorSupportCount
import Order67ElevenAnchorWitnessReplacement

/-! The seven-edge six-vertex residue has two forced triangles and a bridge. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenSevenGraph : SimpleGraph (Fin 6) :=
  (atlasGraphOfRows (n := 6) (atlasLevel6Rows[24]?.getD #[]))ᶜ

instance : DecidableRel elevenSevenGraph.Adj := by
  unfold elevenSevenGraph
  infer_instance

def elevenSevenEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 4), (0, 5), (4, 5), (1, 2), (1, 3), (2, 3)}

def elevenSevenCovers (S : Finset (Fin 6)) (e : Fin 6 × Fin 6) : Prop :=
  e.1 ∈ S ∧ e.2 ∈ S

instance (S : Finset (Fin 6)) : DecidablePred (elevenSevenCovers S) := by
  intro e
  unfold elevenSevenCovers
  infer_instance

def elevenSevenTriangleFree (S : Finset (Fin 6)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ¬ (elevenSevenGraph.Adj x y ∧ elevenSevenGraph.Adj x z ∧ elevenSevenGraph.Adj y z)

instance (S : Finset (Fin 6)) : Decidable (elevenSevenTriangleFree S) := by
  unfold elevenSevenTriangleFree
  infer_instance

set_option maxHeartbeats 0 in
/-- A triangle-free support meets at most one edge in each triangle, and a
support of size at most two meets at most one of the six edges. -/
theorem eleven_seven_support_finite :
    (∀ S : Finset (Fin 6), elevenSevenTriangleFree S →
      (elevenSevenEdges.filter (elevenSevenCovers S)).card ≤ 2) ∧
    (∀ S : Finset (Fin 6), S.card ≤ 2 →
      (elevenSevenEdges.filter (elevenSevenCovers S)).card ≤ 1) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The triangle edges all have a common neighbor and common nonneighbor. -/
theorem eleven_seven_edge_finite :
    ∀ e ∈ elevenSevenEdges, elevenSevenGraph.Adj e.1 e.2 ∧
      (∃ w : Fin 6, elevenSevenGraph.Adj w e.1 ∧ elevenSevenGraph.Adj w e.2) ∧
      ∃ w : Fin 6, ¬ elevenSevenGraph.Adj e.1 w ∧ ¬ elevenSevenGraph.Adj e.2 w := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The complement atlas has one admissible six-vertex, seven-edge shape. -/
theorem eleven_seven_atlas_unique :
    ∀ i : Fin 38, i.val ∈ elevenResidueAtlasGood6 →
      ((atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 7 →
      i.val = 24 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- In the two rainbow triangles joined by one edge, three vertices seeing
anchor zero form a triangle-free triple whose edges have different colors. -/
theorem eleven_seven_rainbow_triple :
    ∀ color : Fin 6 → Fin 3,
      color 0 ≠ color 4 → color 0 ≠ color 5 → color 4 ≠ color 5 →
      color 1 ≠ color 2 → color 1 ≠ color 3 → color 2 ≠ color 3 →
      ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        color x ≠ 0 ∧ color y ≠ 0 ∧ color z ≠ 0 ∧
        ¬ (elevenSevenGraph.Adj x y ∧ elevenSevenGraph.Adj x z ∧ elevenSevenGraph.Adj y z) ∧
        (elevenSevenGraph.Adj x y → color x ≠ color y) ∧
        (elevenSevenGraph.Adj x z → color x ≠ color z) ∧
        (elevenSevenGraph.Adj y z → color y ≠ color z) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Three triangle-free supports covering all edges of a triangle are the
three complements of its singleton vertices. -/
theorem eleven_three_support_triangle_colors :
    ∀ S : Fin 3 → Finset (Fin 3),
      (∀ i, (S i).card ≤ 2) →
      (∀ x y, x ≠ y → ∃ i, x ∈ S i ∧ y ∈ S i) →
      ∃ color : Fin 3 → Fin 3,
        Function.Injective color ∧ ∀ x i, x ∈ S i ↔ color x ≠ i := by
  decide +kernel

def elevenSevenLeft : Fin 3 → Fin 6 := ![0, 4, 5]
def elevenSevenRight : Fin 3 → Fin 6 := ![1, 2, 3]

set_option maxHeartbeats 0 in
theorem eleven_seven_local_triangle_finite :
    (∀ S : Finset (Fin 6), elevenSevenTriangleFree S →
      ((univ : Finset (Fin 3)).filter fun j => elevenSevenLeft j ∈ S).card ≤ 2 ∧
      ((univ : Finset (Fin 3)).filter fun j => elevenSevenRight j ∈ S).card ≤ 2) ∧
    (∀ x y : Fin 3, x ≠ y →
      ((elevenSevenLeft x, elevenSevenLeft y) ∈ elevenSevenEdges ∨
       (elevenSevenLeft y, elevenSevenLeft x) ∈ elevenSevenEdges) ∧
      ((elevenSevenRight x, elevenSevenRight y) ∈ elevenSevenEdges ∨
       (elevenSevenRight y, elevenSevenRight x) ∈ elevenSevenEdges)) := by
  decide +kernel

theorem eleven_seven_color_block : ∀ u v j : Fin 3,
    u ≠ 0 → v ≠ 0 → u ≠ v → j ≠ 0 → u = j ∨ v = j := by
  decide +kernel

open Classical in
/-- The physical six-residue with seven edges carries the labeled shape 24. -/
theorem eleven_seven_residue_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 7) :
    ∃ e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)),
      ∀ x y, G.Adj (e x).val (e y).val ↔ elevenSevenGraph.Adj x y := by
  let R := residue (G := G) I
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 7 at hE
  have hc : Fintype.card (R : Set (Fin 67)) = 6 := by simpa [R] using hR
  let f : Fin 6 ≃ (R : Set (Fin 67)) := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨i, hi, e, hAdj⟩ := eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f
    (show (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 10 by omega)
    atlasLevel6Rows residualAtlasGood6 elevenResidueAtlasGood6 residual_atlas_cover_6
    eleven_residue_atlas_filter6
  let j : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let A := (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ
  have hIso : G.comap j ≃g A := ⟨Equiv.refl _, by
    intro x y
    exact (hAdj x y).symm⟩
  have hCard : A.edgeFinset.card = 7 := by
    rw [← hIso.card_edgeFinset_eq, eleven_anchor_labeled_residue_edges e]
    exact hE
  have hi24 : i.val = 24 := eleven_seven_atlas_unique i hi hCard
  refine ⟨e, ?_⟩
  intro x y
  simpa [elevenSevenGraph, hi24] using hAdj x y

open Classical in
noncomputable def elevenSevenSupport (G : SimpleGraph (Fin 67))
    {R : Finset (Fin 67)} (e : Fin 6 ≃ (R : Set (Fin 67))) (a : Fin 67) : Finset (Fin 6) :=
  univ.filter fun i => G.Adj a (e i).val

open Classical in
theorem eleven_seven_support_triangle_free
    {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (e : Fin 6 ≃ (R : Set (Fin 67))) (hAdj : ∀ i j,
      G.Adj (e i).val (e j).val ↔ elevenSevenGraph.Adj i j) (a : Fin 67) :
    elevenSevenTriangleFree (elevenSevenSupport G e a) := by
  intro x hx y hy z hz hTri
  have hTriangle : G.IsNClique 3 ({(e x).val, (e y).val, (e z).val} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨(e x).val, (e y).val, (e z).val,
      (hAdj x y).mpr hTri.1, (hAdj x z).mpr hTri.2.1, (hAdj y z).mpr hTri.2.2, rfl⟩
  apply hG _
  apply hTriangle.insert (a := a)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact (mem_filter.mp hx).2
  · exact (mem_filter.mp hy).2
  · exact (mem_filter.mp hz).2

open Classical in
theorem eleven_seven_support_card_le_link
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 67) :
    (elevenSevenSupport G e a).card ≤ (tenAnchorLink (G := G) I a).card := by
  apply card_le_card_of_injOn (fun i => (e i).val)
  · intro i hi
    exact mem_filter.mpr ⟨(e i).property, (mem_filter.mp hi).2⟩
  · intro i hi j hj hij
    exact e.injective (Subtype.ext hij)

open Classical in
theorem eleven_seven_physical_forced_edge
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenSevenGraph.Adj i j)
    {p : Fin 6 × Fin 6} (hp : p ∈ elevenSevenEdges) :
    ElevenAnchorForcedEdge G (residue (G := G) I) (e p.1).val (e p.2).val := by
  obtain ⟨hxy, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩ := eleven_seven_edge_finite p hp
  refine ⟨(hAdj p.1 p.2).mpr hxy,
    ⟨(e z).val, (e z).property, (hAdj z p.1).mpr hzx, (hAdj z p.2).mpr hzy⟩,
    {(e w).val}, ?_, by simp, by simp, ?_⟩
  · simpa using (e w).property
  · intro v hv
    have hv' : v = (e w).val := mem_singleton.mp hv
    subst v
    exact ⟨fun h => hwx ((hAdj p.1 w).mp h), fun h => hwy ((hAdj p.2 w).mp h)⟩

open Classical in
/-- The six forced edges require two units of support apiece. -/
theorem eleven_seven_physical_support_inequality
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenSevenGraph.Adj i j) :
    let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
    let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
    12 ≤ 4 * small.card + medium.card := by
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  let S := elevenSevenSupport G e
  let covers := fun p a => elevenSevenCovers (S a) p
  have hClass (a : Fin 67) (ha : a ∈ I) (i : Fin 6) (hai : G.Adj a (e i).val) :
      a ∈ small ∨ a ∈ medium := by
    have hp := eleven_anchor_private_size_le_three hNo14 hI hSize ha
    by_cases hs : (privateGroup (G := G) I a).card ≤ 1
    · exact Or.inl (mem_filter.mpr ⟨ha, hs⟩)
    by_cases hm : (privateGroup (G := G) I a).card = 2
    · exact Or.inr (mem_filter.mpr ⟨ha, hm⟩)
    have hp3 : (privateGroup (G := G) I a).card = 3 := by omega
    have hEmpty := card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.2 hp3)
    have hiLink : (e i).val ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨(e i).property, hai⟩
    rw [hEmpty] at hiLink
    simp at hiLink
  have hCover : ∀ p ∈ elevenSevenEdges, (∃ a ∈ small, covers p a) ∨
      ∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers p a ∧ covers p b := by
    intro p hp
    have hf := eleven_seven_physical_forced_edge e hAdj hp
    obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize
      (e p.1).property (e p.2).property hf
    have haCover : covers p a := ⟨mem_filter.mpr ⟨mem_univ _, hax⟩, mem_filter.mpr ⟨mem_univ _, hay⟩⟩
    rcases hClass a ha p.1 hax with hs | hm
    · exact Or.inl ⟨a, hs, haCover⟩
    · have hp2 : (privateGroup (G := G) I a).card = 2 := (mem_filter.mp hm).2
      have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
        (mem_filter.mpr ⟨(e p.1).property, hax⟩)
      have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
        (mem_filter.mpr ⟨(e p.2).property, hay⟩)
      obtain ⟨b, hb, hxb, hyb⟩ :=
        (local_anchor_near_saturated_untouched_pair hNo14 hI ha (by omega) hxT hyT hf.1.ne).resolve_left
          (fun h => h.2 ⟨a, hax, hay⟩)
      have hbI : b ∈ I := mem_of_mem_erase hb
      have hbCover : covers p b := ⟨mem_filter.mpr ⟨mem_univ _, hxb.symm⟩,
        mem_filter.mpr ⟨mem_univ _, hyb.symm⟩⟩
      rcases hClass b hbI p.1 hxb.symm with hs | hmB
      · exact Or.inl ⟨b, hs, hbCover⟩
      · exact Or.inr ⟨a, hm, b, hmB, (mem_erase.mp hb).1.symm, haCover, hbCover⟩
  have hSmall : ∀ a ∈ small, (elevenSevenEdges.filter (fun p => covers p a)).card ≤ 2 := by
    intro a ha
    exact eleven_seven_support_finite.1 (S a) (eleven_seven_support_triangle_free hG e hAdj a)
  have hMedium : ∀ a ∈ medium, (elevenSevenEdges.filter (fun p => covers p a)).card ≤ 1 := by
    intro a ha
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hc := ((eleven_anchor_link_caps hG hNo14 hI hSize haI).2.2.1 haP)
    have hSizeS : (S a).card ≤ 2 := (eleven_seven_support_card_le_link e a).trans hc
    exact eleven_seven_support_finite.2 (S a) hSizeS
  have h := forced_edge_support_count elevenSevenEdges small medium covers hCover hSmall hMedium
  change 12 ≤ 4 * small.card + medium.card
  norm_num [elevenSevenEdges] at h
  exact h

open Classical in
/-- The support inequality leaves only three one-private and eight
three-private anchors in the seven-edge catalogue. -/
theorem eleven_seven_private_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 7) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8 := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  obtain ⟨e, hAdj⟩ := eleven_seven_residue_labels hG hNo14 hI hSize hR hE
  have hCount := eleven_seven_physical_support_inequality hG hNo14 hI hSize e hAdj
  change 12 ≤ 4 * small.card + medium.card at hCount
  have hwSmall := eleven_anchor_sum_private_weights hNo14 hI hSize
    (fun p => if p ≤ 1 then 1 else 0)
  norm_num at hwSmall
  have hSmall : small.card = c 0 + c 1 := by
    change (I.filter fun a => (privateGroup (G := G) I a).card ≤ 1).card = c 0 + c 1
    exact hwSmall
  have hwMedium := eleven_anchor_sum_private_weights hNo14 hI hSize
    (fun p => if p = 2 then 1 else 0)
  norm_num at hwMedium
  have hMedium : medium.card = c 2 := by
    change (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = c 2
    exact hwMedium
  rw [hSmall, hMedium] at hCount
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  dsimp only at hProfile
  rw [hR, hE] at hProfile
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 7, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  change c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8
  rcases hProfile with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

open Classical in
/-- In the surviving profile, every anchor touching the residue has exactly
one private vertex. -/
theorem eleven_seven_link_anchor_one_private
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hZero : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 = 0)
    (hTwo : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 2 = 0)
    {a x : Fin 67} (ha : a ∈ I) (hx : x ∈ residue (G := G) I) (hax : G.Adj a x) :
    (privateGroup (G := G) I a).card = 1 := by
  have hp := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hs := eleven_anchor_private_size_eq hNo14 hI hSize ha
  have hp0 : (privateGroup (G := G) I a).card ≠ 0 := by
    intro h
    have ha0 : elevenAnchorPrivateSize G I a = 0 := Fin.ext (by rw [hs, h]; rfl)
    have hm : a ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 0) := mem_filter.mpr ⟨ha, ha0⟩
    have hc := card_pos.mpr ⟨a, hm⟩
    change 0 < elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 at hc
    omega
  have hp2 : (privateGroup (G := G) I a).card ≠ 2 := by
    intro h
    have ha2 : elevenAnchorPrivateSize G I a = 2 := Fin.ext (by rw [hs, h]; rfl)
    have hm : a ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 2) := mem_filter.mpr ⟨ha, ha2⟩
    have hc := card_pos.mpr ⟨a, hm⟩
    change 0 < elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 2 at hc
    omega
  have hp3 : (privateGroup (G := G) I a).card ≠ 3 := by
    intro h
    have hEmpty := card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.2 h)
    have hxLink : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hx, hax⟩
    rw [hEmpty] at hxLink
    simp at hxLink
  omega

open Classical in
/-- The three one-private anchors can be labeled so that every residue
contact is one of them and every forced triangle edge is covered. -/
theorem eleven_seven_three_anchor_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 7)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenSevenGraph.Adj i j) :
    ∃ a : Fin 3 ↪ Fin 67,
      (∀ i, a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1) ∧
      (∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ i, b = a i) ∧
      (∀ p ∈ elevenSevenEdges, ∃ i, G.Adj (a i) (e p.1).val ∧ G.Adj (a i) (e p.2).val) := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let A := I.filter fun a => elevenAnchorPrivateSize G I a = 1
  have hProf := eleven_seven_private_profile hG hNo14 hI hLocal hSize hCut hR hE
  change c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8 at hProf
  have hACard : A.card = 3 := hProf.2.1
  have hAType : Fintype.card (A : Set (Fin 67)) = 3 := by simpa using hACard
  let f : Fin 3 ≃ (A : Set (Fin 67)) := (Fintype.equivFinOfCardEq hAType).symm
  let a : Fin 3 ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hInA (b : Fin 67) (hb : b ∈ I) (x : Fin 67) (hx : x ∈ residue (G := G) I)
      (hbx : G.Adj b x) : b ∈ A := by
    have hp := eleven_seven_link_anchor_one_private hG hNo14 hI hSize hProf.1 hProf.2.2.1 hb hx hbx
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hb
    have hOne : elevenAnchorPrivateSize G I b = 1 := Fin.ext (by rw [hVal, hp]; rfl)
    exact mem_filter.mpr ⟨hb, hOne⟩
  have hAi (i : Fin 3) : a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1 := by
    have hm := (f i).property
    obtain ⟨hi, hp⟩ := mem_filter.mp hm
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hi
    refine ⟨hi, ?_⟩
    change (privateGroup (G := G) I (f i).val).card = 1
    rw [← hVal, hp]
    rfl
  have hImage (b : Fin 67) (hb : b ∈ A) : ∃ i, b = a i := by
    refine ⟨f.symm ⟨b, hb⟩, ?_⟩
    simp [a]
  refine ⟨a, hAi, ?_, ?_⟩
  · intro b hb x hx hbx
    exact hImage b (hInA b hb x hx hbx)
  · intro p hp
    have hf := eleven_seven_physical_forced_edge e hAdj hp
    obtain ⟨b, hb, hbx, hby⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize
      (e p.1).property (e p.2).property hf
    obtain ⟨i, rfl⟩ := hImage b (hInA b hb _ (e p.1).property hbx)
    exact ⟨i, hbx, hby⟩

open Classical in
/-- The actual three anchor links induce rainbow missing-anchor colors on
both forced triangles. -/
theorem eleven_seven_anchor_coloring
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenSevenGraph.Adj i j)
    (a : Fin 3 ↪ Fin 67)
    (hEdges : ∀ p ∈ elevenSevenEdges,
      ∃ i, G.Adj (a i) (e p.1).val ∧ G.Adj (a i) (e p.2).val) :
    ∃ color : Fin 6 → Fin 3,
      (∀ v i, G.Adj (a i) (e v).val ↔ color v ≠ i) ∧
      color 0 ≠ color 4 ∧ color 0 ≠ color 5 ∧ color 4 ≠ color 5 ∧
      color 1 ≠ color 2 ∧ color 1 ≠ color 3 ∧ color 2 ≠ color 3 := by
  let S := fun i : Fin 3 => elevenSevenSupport G e (a i)
  let L := fun i : Fin 3 => (univ : Finset (Fin 3)).filter fun x => elevenSevenLeft x ∈ S i
  let R := fun i : Fin 3 => (univ : Finset (Fin 3)).filter fun x => elevenSevenRight x ∈ S i
  have hLsize (i : Fin 3) : (L i).card ≤ 2 :=
    (eleven_seven_local_triangle_finite.1 (S i)
      (eleven_seven_support_triangle_free hG e hAdj (a i))).1
  have hRsize (i : Fin 3) : (R i).card ≤ 2 :=
    (eleven_seven_local_triangle_finite.1 (S i)
      (eleven_seven_support_triangle_free hG e hAdj (a i))).2
  have hLcover (x y : Fin 3) (hne : x ≠ y) : ∃ i, x ∈ L i ∧ y ∈ L i := by
    rcases (eleven_seven_local_triangle_finite.2 x y hne).1 with hp | hp
    · obtain ⟨i, hx, hy⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
    · obtain ⟨i, hy, hx⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
  have hRcover (x y : Fin 3) (hne : x ≠ y) : ∃ i, x ∈ R i ∧ y ∈ R i := by
    rcases (eleven_seven_local_triangle_finite.2 x y hne).2 with hp | hp
    · obtain ⟨i, hx, hy⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
    · obtain ⟨i, hy, hx⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
  obtain ⟨cl, hcl, hclRel⟩ := eleven_three_support_triangle_colors L hLsize hLcover
  obtain ⟨cr, hcr, hcrRel⟩ := eleven_three_support_triangle_colors R hRsize hRcover
  have hLeft (x i : Fin 3) : G.Adj (a i) (e (elevenSevenLeft x)).val ↔ cl x ≠ i := by
    simpa [L, S, elevenSevenSupport] using hclRel x i
  have hRight (x i : Fin 3) : G.Adj (a i) (e (elevenSevenRight x)).val ↔ cr x ≠ i := by
    simpa [R, S, elevenSevenSupport] using hcrRel x i
  let color : Fin 6 → Fin 3 := ![cl 0, cr 0, cr 1, cr 2, cl 1, cl 2]
  have hRel (v : Fin 6) (i : Fin 3) : G.Adj (a i) (e v).val ↔ color v ≠ i := by
    fin_cases v
    · simpa [color, elevenSevenLeft] using hLeft 0 i
    · simpa [color, elevenSevenRight] using hRight 0 i
    · simpa [color, elevenSevenRight] using hRight 1 i
    · simpa [color, elevenSevenRight] using hRight 2 i
    · simpa [color, elevenSevenLeft] using hLeft 1 i
    · simpa [color, elevenSevenLeft] using hLeft 2 i
  refine ⟨color, hRel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cl 0 ≠ cl 1; exact fun h => (by decide : (0 : Fin 3) ≠ 1) (hcl h)
  · change cl 0 ≠ cl 2; exact fun h => (by decide : (0 : Fin 3) ≠ 2) (hcl h)
  · change cl 1 ≠ cl 2; exact fun h => (by decide : (1 : Fin 3) ≠ 2) (hcl h)
  · change cr 0 ≠ cr 1; exact fun h => (by decide : (0 : Fin 3) ≠ 1) (hcr h)
  · change cr 0 ≠ cr 2; exact fun h => (by decide : (0 : Fin 3) ≠ 2) (hcr h)
  · change cr 1 ≠ cr 2; exact fun h => (by decide : (1 : Fin 3) ≠ 2) (hcr h)

open Classical in
/-- A rainbow coloring of the two forced triangles gives the safe local
replacement promised by the one-bridge geometry. -/
theorem eleven_seven_colored_replacement
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenSevenGraph.Adj i j)
    (a : Fin 3 ↪ Fin 67)
    (hA : ∀ i, a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ i, b = a i)
    (color : Fin 6 → Fin 3)
    (hRel : ∀ v i, G.Adj (a i) (e v).val ↔ color v ≠ i)
    (h04 : color 0 ≠ color 4) (h05 : color 0 ≠ color 5) (h45 : color 4 ≠ color 5)
    (h12 : color 1 ≠ color 2) (h13 : color 1 ≠ color 3) (h23 : color 2 ≠ color 3) : False := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hx0, hy0, hz0, hTri, hXY, hXZ, hYZ⟩ :=
    eleven_seven_rainbow_triple color h04 h05 h45 h12 h13 h23
  let T : Finset (Fin 6) := {x, y, z}
  let J : Finset (Fin 67) := {(e x).val, (e y).val, (e z).val}
  let P := privateGroup (G := G) I (a 0)
  have hXYne : (e x).val ≠ (e y).val := fun h => hxy (e.injective (Subtype.ext h))
  have hXZne : (e x).val ≠ (e z).val := fun h => hxz (e.injective (Subtype.ext h))
  have hYZne : (e y).val ≠ (e z).val := fun h => hyz (e.injective (Subtype.ext h))
  have hJcard : J.card = 3 := by simp [J, hXYne, hXZne, hYZne]
  have hJsub : J ⊆ residue (G := G) I := by
    intro v hv
    simp only [J, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact (e _).property
  have hLabels (v : Fin 67) (hv : v ∈ J) : ∃ i ∈ T, v = (e i).val := by
    simp only [J, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨x, by simp [T], rfl⟩
    · exact ⟨y, by simp [T], rfl⟩
    · exact ⟨z, by simp [T], rfl⟩
  have hColor0 (v : Fin 6) (hv : v ∈ T) : color v ≠ 0 := by
    simp only [T, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hColorEdge (u v : Fin 6) (hu : u ∈ T) (hv : v ∈ T)
      (huv : elevenSevenGraph.Adj u v) : color u ≠ color v := by
    simp only [T, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (elevenSevenGraph.irrefl huv).elim
    · exact hXY huv
    · exact hXZ huv
    · exact fun h => hXY huv.symm h.symm
    · exact (elevenSevenGraph.irrefl huv).elim
    · exact hYZ huv
    · exact fun h => hXZ huv.symm h.symm
    · exact fun h => hYZ huv.symm h.symm
    · exact (elevenSevenGraph.irrefl huv).elim
  have hTriFree : G.CliqueFreeOn (J : Set (Fin 67)) 3 := by
    intro K hK hClique
    have hSub : K ⊆ J := fun v hv => hK hv
    have hEq : K = J := eq_of_subset_of_card_le hSub (by rw [hJcard, hClique.2])
    have hXK : (e x).val ∈ K := by rw [hEq]; simp [J]
    have hYK : (e y).val ∈ K := by rw [hEq]; simp [J]
    have hZK : (e z).val ∈ K := by rw [hEq]; simp [J]
    exact hTri ⟨(hAdj x y).mp (hClique.1 hXK hYK hXYne),
      (hAdj x z).mp (hClique.1 hXK hZK hXZne),
      (hAdj y z).mp (hClique.1 hYK hZK hYZne)⟩
  have hSees (v : Fin 67) (hv : v ∈ J) : G.Adj (a 0) v := by
    obtain ⟨i, hi, rfl⟩ := hLabels v hv
    exact (hRel i 0).mpr (hColor0 i hi)
  have hMiss : ∀ v ∈ J, ∀ p ∈ P, ¬ G.Adj v p := by
    intro v hv p hp hvp
    exact (privateGroup_bare hp).2 ⟨v, (hSees v hv).symm, hvp⟩
  have hWitness : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v → ∃ w, G.Adj w u ∧ G.Adj w v := by
    intro u hu v hv _
    exact ⟨a 0, hSees u hu, hSees v hv⟩
  have hBlocked : ∀ b ∈ I.erase (a 0), ∀ u ∈ J, ∀ v ∈ J,
      G.Adj u v → ¬ (G.Adj b u ∧ G.Adj b v) := by
    intro b hb u hu v hv huv hBoth
    obtain ⟨i, hi, rfl⟩ := hLabels u hu
    obtain ⟨j, hj, rfl⟩ := hLabels v hv
    obtain ⟨k, hk⟩ := hAll b (mem_of_mem_erase hb) (e i).val (e i).property hBoth.1
    have hk0 : k ≠ 0 := by
      intro heq
      apply (mem_erase.mp hb).1
      simpa [heq] using hk
    have hIColor : color i ≠ k := (hRel i k).mp (hk ▸ hBoth.1)
    have hJColor : color j ≠ k := (hRel j k).mp (hk ▸ hBoth.2)
    have hDifferent := hColorEdge i j hi hj ((hAdj i j).mp huv)
    rcases eleven_seven_color_block (color i) (color j) k (hColor0 i hi) (hColor0 j hj)
        hDifferent hk0 with h | h
    · exact hIColor h
    · exact hJColor h
  have hPcard : P.card = 1 := (hA 0).2
  have hBudget := eleven_anchor_witness_replacement_budget hNo14 hI hSize (hA 0).1
    hJsub (show P ⊆ privateGroup (G := G) I (a 0) from Subset.rfl)
    hTriFree hWitness hMiss hBlocked
  omega

open Classical in
/-- The seven-edge, six-vertex residue is impossible below the effective
eleven-anchor contact floor. -/
theorem eleven_anchor_six_seven_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 7) : False := by
  obtain ⟨e, hAdj⟩ := eleven_seven_residue_labels hG hNo14 hI hSize hR hE
  obtain ⟨a, hA, hAll, hEdges⟩ :=
    eleven_seven_three_anchor_labels hG hNo14 hI hLocal hSize hCut hR hE e hAdj
  obtain ⟨color, hRel, h04, h05, h45, h12, h13, h23⟩ :=
    eleven_seven_anchor_coloring hG e hAdj a hEdges
  exact eleven_seven_colored_replacement hNo14 hI hSize e hAdj a hA hAll color hRel
    h04 h05 h45 h12 h13 h23

end Erdos151.Order67
