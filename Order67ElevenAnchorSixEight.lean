import Order67ElevenAnchorSixSeven
import Order67ElevenAnchorReplayDegree
import Order67ElevenAnchorSixEightDiamondFinite

/-! The six-vertex, eight-edge residues with two disjoint forced triangles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenEightGraph (k : Fin 2) : SimpleGraph (Fin 6) :=
  (atlasGraphOfRows (n := 6) (atlasLevel6Rows[(if k = 0 then 23 else 31)]?.getD #[]))ᶜ

instance (k : Fin 2) : DecidableRel (elevenEightGraph k).Adj := by
  unfold elevenEightGraph
  infer_instance

def elevenEightEdges (k : Fin 2) : Finset (Fin 6 × Fin 6) :=
  if k = 0 then {(0, 4), (0, 5), (4, 5), (1, 2), (1, 3), (2, 3)}
  else {(0, 2), (0, 5), (2, 5), (1, 3), (1, 4), (3, 4)}

def elevenEightTriangleFree (k : Fin 2) (S : Finset (Fin 6)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ¬ ((elevenEightGraph k).Adj x y ∧ (elevenEightGraph k).Adj x z ∧ (elevenEightGraph k).Adj y z)

instance (k : Fin 2) (S : Finset (Fin 6)) : Decidable (elevenEightTriangleFree k S) := by
  unfold elevenEightTriangleFree
  infer_instance

def elevenEightForced (k : Fin 2) (x y : Fin 6) : Prop :=
  (elevenEightGraph k).Adj x y ∧
    (∃ z, (elevenEightGraph k).Adj z x ∧ (elevenEightGraph k).Adj z y) ∧
    ∃ w, ¬ (elevenEightGraph k).Adj x w ∧ ¬ (elevenEightGraph k).Adj y w

instance (k : Fin 2) (x y : Fin 6) : Decidable (elevenEightForced k x y) := by
  unfold elevenEightForced
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_eight_disjoint_support_finite :
    (∀ k : Fin 2, ∀ S : Finset (Fin 6), elevenEightTriangleFree k S →
      ((elevenEightEdges k).filter (elevenSevenCovers S)).card ≤ 2) ∧
    (∀ k : Fin 2, ∀ S : Finset (Fin 6), S.card ≤ 2 →
      ((elevenEightEdges k).filter (elevenSevenCovers S)).card ≤ 1) ∧
    (∀ k : Fin 2, ∀ p ∈ elevenEightEdges k, elevenEightForced k p.1 p.2) ∧
    (∀ k : Fin 2, ∀ x : Fin 6, ∃ y z : Fin 6,
      elevenEightForced k x y ∧ elevenEightForced k x z ∧ (elevenEightGraph k).Adj y z) := by
  decide +kernel

def elevenEightLeft (k : Fin 2) : Fin 3 → Fin 6 :=
  if k = 0 then ![0, 4, 5] else ![0, 2, 5]

def elevenEightRight (k : Fin 2) : Fin 3 → Fin 6 :=
  if k = 0 then ![1, 2, 3] else ![1, 3, 4]

set_option maxHeartbeats 0 in
theorem eleven_eight_local_triangle_finite :
    (∀ k : Fin 2, ∀ S : Finset (Fin 6), elevenEightTriangleFree k S →
      ((univ : Finset (Fin 3)).filter fun j => elevenEightLeft k j ∈ S).card ≤ 2 ∧
      ((univ : Finset (Fin 3)).filter fun j => elevenEightRight k j ∈ S).card ≤ 2) ∧
    (∀ k : Fin 2, ∀ x y : Fin 3, x ≠ y →
      ((elevenEightLeft k x, elevenEightLeft k y) ∈ elevenEightEdges k ∨
       (elevenEightLeft k y, elevenEightLeft k x) ∈ elevenEightEdges k) ∧
      ((elevenEightRight k x, elevenEightRight k y) ∈ elevenEightEdges k ∨
       (elevenEightRight k y, elevenEightRight k x) ∈ elevenEightEdges k)) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- With only two cross edges, a suitable omitted color gives a safe
rainbow triple in shape 31. -/
theorem eleven_eight_31_rainbow_triple :
    ∀ color : Fin 6 → Fin 3,
      color 0 ≠ color 2 → color 0 ≠ color 5 → color 2 ≠ color 5 →
      color 1 ≠ color 3 → color 1 ≠ color 4 → color 3 ≠ color 4 →
      ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        color x ≠ color 0 ∧ color y ≠ color 0 ∧ color z ≠ color 0 ∧
        ¬ ((elevenEightGraph 1).Adj x y ∧ (elevenEightGraph 1).Adj x z ∧
          (elevenEightGraph 1).Adj y z) ∧
        ((elevenEightGraph 1).Adj x y → color x ≠ color y) ∧
        ((elevenEightGraph 1).Adj x z → color x ≠ color z) ∧
        ((elevenEightGraph 1).Adj y z → color y ≠ color z) := by
  decide +kernel

theorem eleven_eight_color_block : ∀ u v j t : Fin 3,
    u ≠ t → v ≠ t → u ≠ v → j ≠ t → u = j ∨ v = j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem eleven_eight_atlas_shapes :
    ∀ i : Fin 38, i.val ∈ elevenResidueAtlasGood6 →
      ((atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 8 →
      i.val = 23 ∨ i.val = 31 ∨ i.val = 32 := by
  decide +kernel

open Classical in
/-- Every physical eight-edge six-residue receives one of the three atlas labels. -/
theorem eleven_eight_residue_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8) :
    ∃ i : Fin 38, (i.val = 23 ∨ i.val = 31 ∨ i.val = 32) ∧
      ∃ e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)),
        ∀ x y, G.Adj (e x).val (e y).val ↔
          ((atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ).Adj x y := by
  let R := residue (G := G) I
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 8 at hE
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
  have hCard : A.edgeFinset.card = 8 := by
    rw [← hIso.card_edgeFinset_eq, eleven_anchor_labeled_residue_edges e]
    exact hE
  exact ⟨i, eleven_eight_atlas_shapes i hi hCard, e, hAdj⟩

def elevenEightDiamond : SimpleGraph (Fin 6) :=
  (atlasGraphOfRows (n := 6) (atlasLevel6Rows[32]?.getD #[]))ᶜ

instance : DecidableRel elevenEightDiamond.Adj := by
  unfold elevenEightDiamond
  infer_instance

def elevenDiamondEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

def elevenDiamondTriangleFree (S : Finset (Fin 6)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ¬ (elevenEightDiamond.Adj x y ∧ elevenEightDiamond.Adj x z ∧ elevenEightDiamond.Adj y z)

instance (S : Finset (Fin 6)) : Decidable (elevenDiamondTriangleFree S) := by
  unfold elevenDiamondTriangleFree
  infer_instance

def elevenDiamondForced (x y : Fin 6) : Prop :=
  elevenEightDiamond.Adj x y ∧
    (∃ z, elevenEightDiamond.Adj z x ∧ elevenEightDiamond.Adj z y) ∧
    ∃ w, ¬ elevenEightDiamond.Adj x w ∧ ¬ elevenEightDiamond.Adj y w

instance (x y : Fin 6) : Decidable (elevenDiamondForced x y) := by
  unfold elevenDiamondForced
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_eight_diamond_support_finite :
    (∀ S : Finset (Fin 6), elevenDiamondTriangleFree S →
      (elevenDiamondEdges.filter (elevenSevenCovers S)).card ≤ 2) ∧
    (∀ S : Finset (Fin 6), S.card ≤ 2 →
      (elevenDiamondEdges.filter (elevenSevenCovers S)).card ≤ 1) ∧
    (∀ p ∈ elevenDiamondEdges, elevenDiamondForced p.1 p.2) := by
  decide +kernel

def elevenDiamondInclusion : Fin 4 ↪ Fin 6 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by intro i j h; exact Fin.ext (congrArg (fun v : Fin 6 => v.val) h)

def elevenDiamondRestrict (S : Finset (Fin 6)) : Finset (Fin 4) :=
  univ.filter fun i => elevenDiamondInclusion i ∈ S

set_option maxHeartbeats 0 in
theorem eleven_diamond_four_projection_finite :
    (∀ S : Finset (Fin 6), elevenDiamondTriangleFree S →
      elevenDiamondFourTriangleFree (elevenDiamondRestrict S)) ∧
    (∀ p ∈ elevenDiamondFourEdges,
      (elevenDiamondInclusion p.1, elevenDiamondInclusion p.2) ∈ elevenDiamondEdges) ∧
    ¬ elevenEightDiamond.Adj 0 1 ∧ elevenEightDiamond.Adj 0 2 ∧ elevenEightDiamond.Adj 1 2 := by
  decide +kernel

open Classical in
theorem eleven_eight_physical_forced
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} (k : Fin 2)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph k).Adj i j)
    {x y : Fin 6} (h : elevenEightForced k x y) :
    ElevenAnchorForcedEdge G (residue (G := G) I) (e x).val (e y).val := by
  obtain ⟨hxy, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩ := h
  refine ⟨(hAdj x y).mpr hxy,
    ⟨(e z).val, (e z).property, (hAdj z x).mpr hzx, (hAdj z y).mpr hzy⟩,
    {(e w).val}, ?_, by simp, by simp, ?_⟩
  · simpa using (e w).property
  · intro v hv
    have hv' : v = (e w).val := mem_singleton.mp hv
    subst v
    exact ⟨fun h => hwx ((hAdj x w).mp h), fun h => hwy ((hAdj y w).mp h)⟩

open Classical in
theorem eleven_eight_support_triangle_free
    {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} (hG : G.CliqueFree 4) (k : Fin 2)
    (e : Fin 6 ≃ (R : Set (Fin 67))) (hAdj : ∀ i j,
      G.Adj (e i).val (e j).val ↔ (elevenEightGraph k).Adj i j) (a : Fin 67) :
    elevenEightTriangleFree k (elevenSevenSupport G e a) := by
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
theorem eleven_eight_ordinary_degree_ge_two
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (k : Fin 2)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph k).Adj i j) :
    ∀ x ∈ residue (G := G) I, 2 ≤ (ordinaryNeighbors (G := G) I x).card := by
  intro x hx
  let i := e.symm ⟨x, hx⟩
  obtain ⟨j, l, hij, hil, hjl⟩ := eleven_eight_disjoint_support_finite.2.2.2 k i
  have hEq : (e i).val = x := by simp [i]
  have h := eleven_forced_triangle_two_anchors hG hNo14 hI hSize
    (e i).property (e j).property (e l).property
    (eleven_eight_physical_forced k e hAdj hij)
    (eleven_eight_physical_forced k e hAdj hil) ((hAdj j l).mpr hjl)
  simpa [hEq] using h


open Classical in
/-- The six forced edges require two units of support apiece. -/
theorem eleven_eight_physical_support_inequality
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph k).Adj i j) :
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
  have hCover : ∀ p ∈ (elevenEightEdges k), (∃ a ∈ small, covers p a) ∨
      ∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers p a ∧ covers p b := by
    intro p hp
    have hf := eleven_eight_physical_forced k e hAdj (eleven_eight_disjoint_support_finite.2.2.1 k p hp)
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
  have hSmall : ∀ a ∈ small, ((elevenEightEdges k).filter (fun p => covers p a)).card ≤ 2 := by
    intro a ha
    exact eleven_eight_disjoint_support_finite.1 k (S a) (eleven_eight_support_triangle_free hG k e hAdj a)
  have hMedium : ∀ a ∈ medium, ((elevenEightEdges k).filter (fun p => covers p a)).card ≤ 1 := by
    intro a ha
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hc := ((eleven_anchor_link_caps hG hNo14 hI hSize haI).2.2.1 haP)
    have hSizeS : (S a).card ≤ 2 := (eleven_seven_support_card_le_link e a).trans hc
    exact eleven_eight_disjoint_support_finite.2.1 k (S a) hSizeS
  have h := forced_edge_support_count (elevenEightEdges k) small medium covers hCover hSmall hMedium
  change 12 ≤ 4 * small.card + medium.card
  fin_cases k <;> norm_num [elevenEightEdges] at h <;> exact h


open Classical in
/-- The support inequality leaves only three one-private and eight
three-private anchors in the eight-edge catalogue. -/
theorem eleven_eight_disjoint_private_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph k).Adj i j) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8 := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  have hCount := eleven_eight_physical_support_inequality hG hNo14 hI hSize k e hAdj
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
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 8, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  change c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8
  rcases hProfile with h | h | h | h | h | h | h | h | h <;> omega

set_option maxHeartbeats 0 in
theorem eleven_eight_23_vertex_zero_degree :
    ((univ : Finset (Fin 6)).filter ((elevenEightGraph 0).Adj 0)).card = 4 := by
  decide +kernel

open Classical in
/-- Atlas shape 23 has a degree-four residue vertex; the eight saturated
groups and its two ordinary anchor contacts exceed the ambient degree cap. -/
theorem eleven_eight_23_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph 0).Adj i j) : False := by
  let R := residue (G := G) I
  let x := (e 0).val
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hProfile := eleven_eight_disjoint_private_profile hG hNo14 hI hLocal hSize hCut hR hE 0 e hAdj
  change c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8 at hProfile
  have hw := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p = 3 then 1 else 0)
  norm_num at hw
  have hSat : (I.filter fun a => (privateGroup (G := G) I a).card = 3).card = 8 := by
    change (I.filter fun a => (privateGroup (G := G) I a).card = 3).card = c 3 at hw
    omega
  have hSatDegree := eleven_anchor_saturated_private_degree hNo14 hI hSize (e 0).property
  have hOrd := eleven_eight_ordinary_degree_ge_two hG hNo14 hI hSize 0 e hAdj x (e 0).property
  have hCap := eleven_anchor_residue_pointwise_cap (I := I) hG hNo14 x
  have hInternal : (R.filter (G.Adj x)).card = 4 := by
    rw [← eleven_anchor_residue_filter_card e (G.Adj x)]
    have hEq : ((univ : Finset (Fin 6)).filter fun i => G.Adj x (e i).val) =
        (univ : Finset (Fin 6)).filter ((elevenEightGraph 0).Adj 0) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact hAdj 0 i
    rw [hEq]
    exact eleven_eight_23_vertex_zero_degree
  change (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
    (∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj x)).card) ≤ 13 at hCap
  change (I.filter fun a => (privateGroup (G := G) I a).card = 3).card ≤
    ∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj x)).card at hSatDegree
  omega


open Classical in
/-- The three one-private anchors can be labeled so that every residue
contact is one of them and every forced triangle edge is covered. -/
theorem eleven_eight_three_anchor_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph k).Adj i j) :
    ∃ a : Fin 3 ↪ Fin 67,
      (∀ i, a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1) ∧
      (∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ i, b = a i) ∧
      (∀ p ∈ (elevenEightEdges k), ∃ i, G.Adj (a i) (e p.1).val ∧ G.Adj (a i) (e p.2).val) := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let A := I.filter fun a => elevenAnchorPrivateSize G I a = 1
  have hProf := eleven_eight_disjoint_private_profile hG hNo14 hI hLocal hSize hCut hR hE k e hAdj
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
    have hf := eleven_eight_physical_forced k e hAdj (eleven_eight_disjoint_support_finite.2.2.1 k p hp)
    obtain ⟨b, hb, hbx, hby⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize
      (e p.1).property (e p.2).property hf
    obtain ⟨i, rfl⟩ := hImage b (hInA b hb _ (e p.1).property hbx)
    exact ⟨i, hbx, hby⟩


open Classical in
/-- The actual three anchor links induce rainbow missing-anchor colors on
both forced triangles. -/
theorem eleven_eight_31_anchor_coloring
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph 1).Adj i j)
    (a : Fin 3 ↪ Fin 67)
    (hEdges : ∀ p ∈ (elevenEightEdges 1),
      ∃ i, G.Adj (a i) (e p.1).val ∧ G.Adj (a i) (e p.2).val) :
    ∃ color : Fin 6 → Fin 3,
      (∀ v i, G.Adj (a i) (e v).val ↔ color v ≠ i) ∧
      color 0 ≠ color 2 ∧ color 0 ≠ color 5 ∧ color 2 ≠ color 5 ∧
      color 1 ≠ color 3 ∧ color 1 ≠ color 4 ∧ color 3 ≠ color 4 := by
  let S := fun i : Fin 3 => elevenSevenSupport G e (a i)
  let L := fun i : Fin 3 => (univ : Finset (Fin 3)).filter fun x => elevenEightLeft 1 x ∈ S i
  let R := fun i : Fin 3 => (univ : Finset (Fin 3)).filter fun x => elevenEightRight 1 x ∈ S i
  have hLsize (i : Fin 3) : (L i).card ≤ 2 :=
    (eleven_eight_local_triangle_finite.1 1 (S i)
      (eleven_eight_support_triangle_free hG 1 e hAdj (a i))).1
  have hRsize (i : Fin 3) : (R i).card ≤ 2 :=
    (eleven_eight_local_triangle_finite.1 1 (S i)
      (eleven_eight_support_triangle_free hG 1 e hAdj (a i))).2
  have hLcover (x y : Fin 3) (hne : x ≠ y) : ∃ i, x ∈ L i ∧ y ∈ L i := by
    rcases (eleven_eight_local_triangle_finite.2 1 x y hne).1 with hp | hp
    · obtain ⟨i, hx, hy⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
    · obtain ⟨i, hy, hx⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
  have hRcover (x y : Fin 3) (hne : x ≠ y) : ∃ i, x ∈ R i ∧ y ∈ R i := by
    rcases (eleven_eight_local_triangle_finite.2 1 x y hne).2 with hp | hp
    · obtain ⟨i, hx, hy⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
    · obtain ⟨i, hy, hx⟩ := hEdges _ hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
  obtain ⟨cl, hcl, hclRel⟩ := eleven_three_support_triangle_colors L hLsize hLcover
  obtain ⟨cr, hcr, hcrRel⟩ := eleven_three_support_triangle_colors R hRsize hRcover
  have hLeft (x i : Fin 3) : G.Adj (a i) (e (elevenEightLeft 1 x)).val ↔ cl x ≠ i := by
    simpa [L, S, elevenSevenSupport] using hclRel x i
  have hRight (x i : Fin 3) : G.Adj (a i) (e (elevenEightRight 1 x)).val ↔ cr x ≠ i := by
    simpa [R, S, elevenSevenSupport] using hcrRel x i
  let color : Fin 6 → Fin 3 := ![cl 0, cr 0, cl 1, cr 1, cr 2, cl 2]
  have hRel (v : Fin 6) (i : Fin 3) : G.Adj (a i) (e v).val ↔ color v ≠ i := by
    fin_cases v
    · simpa [color, elevenEightLeft] using hLeft 0 i
    · simpa [color, elevenEightRight] using hRight 0 i
    · simpa [color, elevenEightLeft] using hLeft 1 i
    · simpa [color, elevenEightRight] using hRight 1 i
    · simpa [color, elevenEightRight] using hRight 2 i
    · simpa [color, elevenEightLeft] using hLeft 2 i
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
theorem eleven_eight_31_colored_replacement
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph 1).Adj i j)
    (a : Fin 3 ↪ Fin 67)
    (hA : ∀ i, a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ i, b = a i)
    (color : Fin 6 → Fin 3)
    (hRel : ∀ v i, G.Adj (a i) (e v).val ↔ color v ≠ i)
    (h02 : color 0 ≠ color 2) (h05 : color 0 ≠ color 5) (h25 : color 2 ≠ color 5)
    (h13 : color 1 ≠ color 3) (h14 : color 1 ≠ color 4) (h34 : color 3 ≠ color 4) : False := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hx0, hy0, hz0, hTri, hXY, hXZ, hYZ⟩ :=
    eleven_eight_31_rainbow_triple color h02 h05 h25 h13 h14 h34
  let t := color 0
  let T : Finset (Fin 6) := {x, y, z}
  let J : Finset (Fin 67) := {(e x).val, (e y).val, (e z).val}
  let P := privateGroup (G := G) I (a t)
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
  have hColor0 (v : Fin 6) (hv : v ∈ T) : color v ≠ t := by
    simp only [T, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hColorEdge (u v : Fin 6) (hu : u ∈ T) (hv : v ∈ T)
      (huv : (elevenEightGraph 1).Adj u v) : color u ≠ color v := by
    simp only [T, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact ((elevenEightGraph 1).irrefl huv).elim
    · exact hXY huv
    · exact hXZ huv
    · exact fun h => hXY huv.symm h.symm
    · exact ((elevenEightGraph 1).irrefl huv).elim
    · exact hYZ huv
    · exact fun h => hXZ huv.symm h.symm
    · exact fun h => hYZ huv.symm h.symm
    · exact ((elevenEightGraph 1).irrefl huv).elim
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
  have hSees (v : Fin 67) (hv : v ∈ J) : G.Adj (a t) v := by
    obtain ⟨i, hi, rfl⟩ := hLabels v hv
    exact (hRel i t).mpr (hColor0 i hi)
  have hMiss : ∀ v ∈ J, ∀ p ∈ P, ¬ G.Adj v p := by
    intro v hv p hp hvp
    exact (privateGroup_bare hp).2 ⟨v, (hSees v hv).symm, hvp⟩
  have hWitness : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v → ∃ w, G.Adj w u ∧ G.Adj w v := by
    intro u hu v hv _
    exact ⟨a t, hSees u hu, hSees v hv⟩
  have hBlocked : ∀ b ∈ I.erase (a t), ∀ u ∈ J, ∀ v ∈ J,
      G.Adj u v → ¬ (G.Adj b u ∧ G.Adj b v) := by
    intro b hb u hu v hv huv hBoth
    obtain ⟨i, hi, rfl⟩ := hLabels u hu
    obtain ⟨j, hj, rfl⟩ := hLabels v hv
    obtain ⟨k, hk⟩ := hAll b (mem_of_mem_erase hb) (e i).val (e i).property hBoth.1
    have hk0 : k ≠ t := by
      intro heq
      apply (mem_erase.mp hb).1
      simpa [heq] using hk
    have hIColor : color i ≠ k := (hRel i k).mp (hk ▸ hBoth.1)
    have hJColor : color j ≠ k := (hRel j k).mp (hk ▸ hBoth.2)
    have hDifferent := hColorEdge i j hi hj ((hAdj i j).mp huv)
    rcases eleven_eight_color_block (color i) (color j) k t (hColor0 i hi) (hColor0 j hj)
        hDifferent hk0 with h | h
    · exact hIColor h
    · exact hJColor h
  have hPcard : P.card = 1 := (hA t).2
  have hBudget := eleven_anchor_witness_replacement_budget hNo14 hI hSize (hA t).1
    hJsub (show P ⊆ privateGroup (G := G) I (a t) from Subset.rfl)
    hTriFree hWitness hMiss hBlocked
  omega

open Classical in
/-- In shape 31, selecting the removed anchor after finding a nonadjacent
same-color pair avoids the two-anchor replacement case. -/
theorem eleven_eight_31_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenEightGraph 1).Adj i j) : False := by
  obtain ⟨a, hA, hAll, hEdges⟩ :=
    eleven_eight_three_anchor_labels hG hNo14 hI hLocal hSize hCut hR hE 1 e hAdj
  obtain ⟨color, hRel, h02, h05, h25, h13, h14, h34⟩ :=
    eleven_eight_31_anchor_coloring hG e hAdj a hEdges
  exact eleven_eight_31_colored_replacement hNo14 hI hSize e hAdj a hA hAll color hRel
    h02 h05 h25 h13 h14 h34


open Classical in
theorem eleven_diamond_physical_forced
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j)
    {x y : Fin 6} (h : elevenDiamondForced x y) :
    ElevenAnchorForcedEdge G (residue (G := G) I) (e x).val (e y).val := by
  obtain ⟨hxy, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩ := h
  refine ⟨(hAdj x y).mpr hxy,
    ⟨(e z).val, (e z).property, (hAdj z x).mpr hzx, (hAdj z y).mpr hzy⟩,
    {(e w).val}, ?_, by simp, by simp, ?_⟩
  · simpa using (e w).property
  · intro v hv
    have hv' : v = (e w).val := mem_singleton.mp hv
    subst v
    exact ⟨fun h => hwx ((hAdj x w).mp h), fun h => hwy ((hAdj y w).mp h)⟩

open Classical in
theorem eleven_diamond_support_triangle_free
    {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} (hG : G.CliqueFree 4) (e : Fin 6 ≃ (R : Set (Fin 67))) (hAdj : ∀ i j,
      G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j) (a : Fin 67) :
    elevenDiamondTriangleFree (elevenSevenSupport G e a) := by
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
/-- The six forced edges require two units of support apiece. -/
theorem eleven_diamond_physical_support_inequality
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j) :
    let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
    let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
    10 ≤ 4 * small.card + medium.card := by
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
  have hCover : ∀ p ∈ elevenDiamondEdges, (∃ a ∈ small, covers p a) ∨
      ∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers p a ∧ covers p b := by
    intro p hp
    have hf := eleven_diamond_physical_forced e hAdj (eleven_eight_diamond_support_finite.2.2 p hp)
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
  have hSmall : ∀ a ∈ small, (elevenDiamondEdges.filter (fun p => covers p a)).card ≤ 2 := by
    intro a ha
    exact eleven_eight_diamond_support_finite.1 (S a) (eleven_diamond_support_triangle_free hG e hAdj a)
  have hMedium : ∀ a ∈ medium, (elevenDiamondEdges.filter (fun p => covers p a)).card ≤ 1 := by
    intro a ha
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hc := ((eleven_anchor_link_caps hG hNo14 hI hSize haI).2.2.1 haP)
    have hSizeS : (S a).card ≤ 2 := (eleven_seven_support_card_le_link e a).trans hc
    exact eleven_eight_diamond_support_finite.2.1 (S a) hSizeS
  have h := forced_edge_support_count elevenDiamondEdges small medium covers hCover hSmall hMedium
  change 10 ≤ 4 * small.card + medium.card
  norm_num [elevenDiamondEdges] at h
  exact h



open Classical in
/-- The diamond support inequality leaves only the two stated private
profiles in the eight-edge catalogue. -/
theorem eleven_diamond_private_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    c 0 = 0 ∧ ((c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8) ∨
      (c 1 = 2 ∧ c 2 = 2 ∧ c 3 = 7)) := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  have hCount := eleven_diamond_physical_support_inequality hG hNo14 hI hSize e hAdj
  change 10 ≤ 4 * small.card + medium.card at hCount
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
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 8, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  change c 0 = 0 ∧ ((c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8) ∨
    (c 1 = 2 ∧ c 2 = 2 ∧ c 3 = 7))
  rcases hProfile with h | h | h | h | h | h | h | h | h <;> omega

open Classical in
/-- An unblocked one-private wing of the diamond yields the forbidden safe
replacement of the anchor by its private vertex and the wing. -/
theorem eleven_diamond_wing_replacement
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j)
    (ha : a ∈ I) (hP : (privateGroup (G := G) I a).card = 1)
    (h0 : G.Adj a (e 0).val) (h1 : G.Adj a (e 1).val) (h2 : G.Adj a (e 2).val)
    (hBlocked : ∀ b ∈ I.erase a,
      ¬ (G.Adj b (e 0).val ∧ G.Adj b (e 2).val) ∧
      ¬ (G.Adj b (e 1).val ∧ G.Adj b (e 2).val)) : False := by
  let X := (e 0).val
  let Y := (e 1).val
  let Z := (e 2).val
  let J : Finset (Fin 67) := {X, Y, Z}
  let P := privateGroup (G := G) I a
  have hXY : X ≠ Y := fun h => (by decide : (0 : Fin 6) ≠ 1) (e.injective (Subtype.ext h))
  have hXZ : X ≠ Z := fun h => (by decide : (0 : Fin 6) ≠ 2) (e.injective (Subtype.ext h))
  have hYZ : Y ≠ Z := fun h => (by decide : (1 : Fin 6) ≠ 2) (e.injective (Subtype.ext h))
  have hJcard : J.card = 3 := by simp [J, hXY, hXZ, hYZ]
  have hJsub : J ⊆ residue (G := G) I := by
    intro x hx
    simp only [J, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (e _).property
  have hNoXY : ¬ G.Adj X Y := fun h => eleven_diamond_four_projection_finite.2.2.1 ((hAdj 0 1).mp h)
  have hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3 := by
    intro K hK hClique
    have hSub : K ⊆ J := fun v hv => hK hv
    have hEq : K = J := eq_of_subset_of_card_le hSub (by rw [hJcard, hClique.2])
    have hXK : X ∈ K := by rw [hEq]; simp [J]
    have hYK : Y ∈ K := by rw [hEq]; simp [J]
    exact hNoXY (hClique.1 hXK hYK hXY)
  have hSees (x : Fin 67) (hx : x ∈ J) : G.Adj a x := by
    simp only [J, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hMiss : ∀ x ∈ J, ∀ p ∈ P, ¬ G.Adj x p := by
    intro x hx p hp hxp
    exact (privateGroup_bare hp).2 ⟨x, (hSees x hx).symm, hxp⟩
  have hWitness : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y → ∃ w, G.Adj w x ∧ G.Adj w y := by
    intro x hx y hy _
    exact ⟨a, hSees x hx, hSees y hy⟩
  have hNoBlock : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y) := by
    intro b hb x hx y hy hxy hBoth
    obtain ⟨hb02, hb12⟩ := hBlocked b hb
    simp only [J, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact G.irrefl hxy
    · exact hNoXY hxy
    · exact hb02 hBoth
    · exact hNoXY hxy.symm
    · exact G.irrefl hxy
    · exact hb12 hBoth
    · exact hb02 ⟨hBoth.2, hBoth.1⟩
    · exact hb12 ⟨hBoth.2, hBoth.1⟩
    · exact G.irrefl hxy
  have hBudget := eleven_anchor_witness_replacement_budget hNo14 hI hSize ha hJsub
    (show P ⊆ privateGroup (G := G) I a from Subset.rfl) hTri hWitness hMiss hNoBlock
  change P.card = 1 at hP
  omega

open Classical in
noncomputable def elevenDiamondPhysicalSupport (G : SimpleGraph (Fin 67))
    {R : Finset (Fin 67)} (e : Fin 6 ≃ (R : Set (Fin 67))) (a : Fin 67) : Finset (Fin 4) :=
  elevenDiamondRestrict (elevenSevenSupport G e a)

open Classical in
theorem eleven_diamond_restricted_triangle_free
    {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (e : Fin 6 ≃ (R : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j) (a : Fin 67) :
    elevenDiamondFourTriangleFree (elevenDiamondPhysicalSupport G e a) :=
  eleven_diamond_four_projection_finite.1 (elevenSevenSupport G e a)
    (eleven_diamond_support_triangle_free hG e hAdj a)

open Classical in
theorem eleven_diamond_restricted_card_le_link
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 67) :
    (elevenDiamondPhysicalSupport G e a).card ≤ (tenAnchorLink (G := G) I a).card := by
  apply (card_le_card_of_injOn elevenDiamondInclusion ?_ ?_).trans
    (eleven_seven_support_card_le_link e a)
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro x _ y _ h
    exact elevenDiamondInclusion.injective h

open Classical in
theorem eleven_diamond_restricted_edge_forced
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j)
    {p : Fin 4 × Fin 4} (hp : p ∈ elevenDiamondFourEdges) :
    ElevenAnchorForcedEdge G (residue (G := G) I)
      (e (elevenDiamondInclusion p.1)).val (e (elevenDiamondInclusion p.2)).val :=
  eleven_diamond_physical_forced e hAdj
    (eleven_eight_diamond_support_finite.2.2 _
      (eleven_diamond_four_projection_finite.2.1 p hp))

open Classical in
theorem eleven_diamond_restricted_edge_cover
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j)
    {p : Fin 4 × Fin 4} (hp : p ∈ elevenDiamondFourEdges) :
    let X := (e (elevenDiamondInclusion p.1)).val
    let Y := (e (elevenDiamondInclusion p.2)).val
    (∃ a ∈ I, (privateGroup (G := G) I a).card ≤ 1 ∧ G.Adj a X ∧ G.Adj a Y) ∨
      ∃ a ∈ I, ∃ b ∈ I, (privateGroup (G := G) I a).card = 2 ∧
        (privateGroup (G := G) I b).card = 2 ∧ a ≠ b ∧
        G.Adj a X ∧ G.Adj a Y ∧ G.Adj b X ∧ G.Adj b Y := by
  let X := (e (elevenDiamondInclusion p.1)).val
  let Y := (e (elevenDiamondInclusion p.2)).val
  have hxR : X ∈ residue (G := G) I := (e _).property
  have hyR : Y ∈ residue (G := G) I := (e _).property
  have hf := eleven_diamond_restricted_edge_forced e hAdj hp
  obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hxR hyR hf
  have hClass (b : Fin 67) (hb : b ∈ I) (hbx : G.Adj b X) :
      (privateGroup (G := G) I b).card ≤ 1 ∨ (privateGroup (G := G) I b).card = 2 := by
    have hp3 := eleven_anchor_private_size_le_three hNo14 hI hSize hb
    by_cases hSmall : (privateGroup (G := G) I b).card ≤ 1
    · exact Or.inl hSmall
    by_cases hMedium : (privateGroup (G := G) I b).card = 2
    · exact Or.inr hMedium
    have hThree : (privateGroup (G := G) I b).card = 3 := by omega
    have hEmpty := card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize hb).2.2.2 hThree)
    have hLink : X ∈ tenAnchorLink (G := G) I b := mem_filter.mpr ⟨hxR, hbx⟩
    rw [hEmpty] at hLink
    simp at hLink
  rcases hClass a ha hax with hSmall | hMedium
  · exact Or.inl ⟨a, ha, hSmall, hax, hay⟩
  · have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
      (mem_filter.mpr ⟨hxR, hax⟩)
    have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
      (mem_filter.mpr ⟨hyR, hay⟩)
    obtain ⟨b, hb, hxb, hyb⟩ :=
      (local_anchor_near_saturated_untouched_pair hNo14 hI ha (by omega) hxT hyT hf.1.ne).resolve_left
        (fun h => h.2 ⟨a, hax, hay⟩)
    have hbI := mem_of_mem_erase hb
    rcases hClass b hbI hxb.symm with hSmall | hMediumB
    · exact Or.inl ⟨b, hbI, hSmall, hxb.symm, hyb.symm⟩
    · exact Or.inr ⟨a, ha, b, hbI, hMedium, hMediumB, (mem_erase.mp hb).1.symm,
        hax, hay, hxb.symm, hyb.symm⟩

open Classical in
/-- Label the one-private and two-private links and preserve every forced
diamond edge, including its second two-private support when required. -/
theorem eleven_diamond_anchor_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {n m : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hZero : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 = 0)
    (hOne : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 1 = n)
    (hTwo : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 2 = m)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j) :
    ∃ a : Fin n ↪ Fin 67, ∃ b : Fin m ↪ Fin 67,
      (∀ i, a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1) ∧
      (∀ j, b j ∈ I ∧ (privateGroup (G := G) I (b j)).card = 2) ∧
      (∀ c ∈ I, ∀ x ∈ residue (G := G) I, G.Adj c x →
        (∃ i, c = a i) ∨ (∃ j, c = b j)) ∧
      (∀ p ∈ elevenDiamondFourEdges,
        (∃ i, elevenDiamondFourCovers (elevenDiamondPhysicalSupport G e (a i)) p) ∨
        ∃ j l, j ≠ l ∧ elevenDiamondFourCovers (elevenDiamondPhysicalSupport G e (b j)) p ∧
          elevenDiamondFourCovers (elevenDiamondPhysicalSupport G e (b l)) p) := by
  let A := I.filter fun a => elevenAnchorPrivateSize G I a = 1
  let B := I.filter fun b => elevenAnchorPrivateSize G I b = 2
  have hA : A.card = n := hOne
  have hB : B.card = m := hTwo
  have hAType : Fintype.card (A : Set (Fin 67)) = n := by simpa using hA
  have hBType : Fintype.card (B : Set (Fin 67)) = m := by simpa using hB
  let f : Fin n ≃ (A : Set (Fin 67)) := (Fintype.equivFinOfCardEq hAType).symm
  let g : Fin m ≃ (B : Set (Fin 67)) := (Fintype.equivFinOfCardEq hBType).symm
  let a : Fin n ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let b : Fin m ↪ Fin 67 := g.toEmbedding.trans (Function.Embedding.subtype _)
  have hAimg (v : Fin 67) (hv : v ∈ I) (hp : (privateGroup (G := G) I v).card = 1) :
      ∃ i, v = a i := by
    have heq : elevenAnchorPrivateSize G I v = 1 := Fin.ext (by
      rw [eleven_anchor_private_size_eq hNo14 hI hSize hv, hp]; rfl)
    have hvA : v ∈ A := mem_filter.mpr ⟨hv, heq⟩
    exact ⟨f.symm ⟨v, hvA⟩, by simp [a]⟩
  have hBimg (v : Fin 67) (hv : v ∈ I) (hp : (privateGroup (G := G) I v).card = 2) :
      ∃ j, v = b j := by
    have heq : elevenAnchorPrivateSize G I v = 2 := Fin.ext (by
      rw [eleven_anchor_private_size_eq hNo14 hI hSize hv, hp]; rfl)
    have hvB : v ∈ B := mem_filter.mpr ⟨hv, heq⟩
    exact ⟨g.symm ⟨v, hvB⟩, by simp [b]⟩
  have hNotZero (v : Fin 67) (hv : v ∈ I) : (privateGroup (G := G) I v).card ≠ 0 := by
    intro hp
    have heq : elevenAnchorPrivateSize G I v = 0 := Fin.ext (by
      rw [eleven_anchor_private_size_eq hNo14 hI hSize hv, hp]; rfl)
    have hm : v ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 0) := mem_filter.mpr ⟨hv, heq⟩
    have hc := card_pos.mpr ⟨v, hm⟩
    change 0 < elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 at hc
    omega
  have hAprop (i : Fin n) : a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1 := by
    obtain ⟨hi, hp⟩ := mem_filter.mp (f i).property
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hi
    refine ⟨hi, ?_⟩
    change (privateGroup (G := G) I (f i).val).card = 1
    rw [← hVal, hp]
    rfl
  have hBprop (j : Fin m) : b j ∈ I ∧ (privateGroup (G := G) I (b j)).card = 2 := by
    obtain ⟨hj, hp⟩ := mem_filter.mp (g j).property
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hj
    refine ⟨hj, ?_⟩
    change (privateGroup (G := G) I (g j).val).card = 2
    rw [← hVal, hp]
    rfl
  have hClass (v : Fin 67) (hv : v ∈ I) (x : Fin 67)
      (hx : x ∈ residue (G := G) I) (hvx : G.Adj v x) :
      (∃ i, v = a i) ∨ (∃ j, v = b j) := by
    have hp := eleven_anchor_private_size_le_three hNo14 hI hSize hv
    have hp0 := hNotZero v hv
    by_cases h1 : (privateGroup (G := G) I v).card = 1
    · exact Or.inl (hAimg v hv h1)
    by_cases h2 : (privateGroup (G := G) I v).card = 2
    · exact Or.inr (hBimg v hv h2)
    have h3 : (privateGroup (G := G) I v).card = 3 := by omega
    have hEmpty := card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize hv).2.2.2 h3)
    have hLink : x ∈ tenAnchorLink (G := G) I v := mem_filter.mpr ⟨hx, hvx⟩
    rw [hEmpty] at hLink
    simp at hLink
  refine ⟨a, b, hAprop, hBprop, hClass, ?_⟩
  intro p hp
  rcases eleven_diamond_restricted_edge_cover hG hNo14 hI hSize e hAdj hp with hs | hm
  · obtain ⟨v, hv, hp, hx, hy⟩ := hs
    have hp1 : (privateGroup (G := G) I v).card = 1 := by have := hNotZero v hv; omega
    obtain ⟨i, rfl⟩ := hAimg v hv hp1
    left
    refine ⟨i, ?_⟩
    exact ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
  · obtain ⟨v, hv, w, hw, hpv, hpw, hvw, hvx, hvy, hwx, hwy⟩ := hm
    obtain ⟨j, rfl⟩ := hBimg v hv hpv
    obtain ⟨l, rfl⟩ := hBimg w hw hpw
    right
    refine ⟨j, l, (fun h => hvw (by rw [h])), ?_, ?_⟩
    · exact ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hvx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hvy⟩⟩⟩
    · exact ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hwx⟩⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hwy⟩⟩⟩

open Classical in
/-- A one-private support containing the first wing, with all other
supports avoiding its edges, supplies the physical replacement. -/
theorem eleven_diamond_good_wing_physical
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {n m : Nat}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j)
    (a : Fin n ↪ Fin 67) (b : Fin m ↪ Fin 67)
    (hA : ∀ i, a i ∈ I ∧ (privateGroup (G := G) I (a i)).card = 1)
    (hClass : ∀ c ∈ I, ∀ x ∈ residue (G := G) I, G.Adj c x →
      (∃ i, c = a i) ∨ (∃ j, c = b j))
    (i : Fin n) (hGood : elevenDiamondGoodWing (elevenDiamondPhysicalSupport G e (a i)))
    (hOtherA : ∀ j, j ≠ i → elevenDiamondNoWingEdge (elevenDiamondPhysicalSupport G e (a j)))
    (hOtherB : ∀ j, elevenDiamondNoWingEdge (elevenDiamondPhysicalSupport G e (b j))) : False := by
  have hInc0 : elevenDiamondInclusion 0 = 0 := rfl
  have hInc1 : elevenDiamondInclusion 1 = 1 := rfl
  have hInc2 : elevenDiamondInclusion 2 = 2 := rfl
  have hSee : G.Adj (a i) (e 0).val ∧ G.Adj (a i) (e 1).val ∧ G.Adj (a i) (e 2).val := by
    simpa [elevenDiamondGoodWing, elevenDiamondPhysicalSupport, elevenDiamondRestrict,
      elevenSevenSupport, hInc0, hInc1, hInc2] using hGood
  have hNoWingPhysical (c : Fin 67)
      (h : elevenDiamondNoWingEdge (elevenDiamondPhysicalSupport G e c)) :
      ¬ (G.Adj c (e 0).val ∧ G.Adj c (e 2).val) ∧
      ¬ (G.Adj c (e 1).val ∧ G.Adj c (e 2).val) := by
    simpa [elevenDiamondNoWingEdge, elevenDiamondFourCovers, elevenDiamondPhysicalSupport,
      elevenDiamondRestrict, elevenSevenSupport, hInc0, hInc1, hInc2] using h
  have hBlocked : ∀ c ∈ I.erase (a i),
      ¬ (G.Adj c (e 0).val ∧ G.Adj c (e 2).val) ∧
      ¬ (G.Adj c (e 1).val ∧ G.Adj c (e 2).val) := by
    intro c hc
    have hNoWingIfTwo (hc2 : G.Adj c (e 2).val) :
        elevenDiamondNoWingEdge (elevenDiamondPhysicalSupport G e c) := by
      rcases hClass c (mem_of_mem_erase hc) (e 2).val (e 2).property hc2 with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hji : j ≠ i := fun h => (mem_erase.mp hc).1 (by simpa [h] using hj)
        simpa [hj] using hOtherA j hji
      · simpa [hj] using hOtherB j
    constructor
    · intro h
      exact (hNoWingPhysical c (hNoWingIfTwo h.2)).1 h
    · intro h
      exact (hNoWingPhysical c (hNoWingIfTwo h.2)).2 h
  exact eleven_diamond_wing_replacement hNo14 hI hSize e hAdj (hA i).1 (hA i).2
    hSee.1 hSee.2.1 hSee.2.2 hBlocked

open Classical in
/-- The forced diamond is impossible in both surviving private profiles. -/
theorem eleven_eight_32_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ elevenEightDiamond.Adj i j) : False := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hProfile := eleven_diamond_private_profile hG hNo14 hI hLocal hSize hCut hR hE e hAdj
  change c 0 = 0 ∧ ((c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8) ∨
    (c 1 = 2 ∧ c 2 = 2 ∧ c 3 = 7)) at hProfile
  rcases hProfile.2 with hThree | hTwo
  · obtain ⟨a, b, hA, hB, hClass, hEdges⟩ :=
      eleven_diamond_anchor_labels (n := 3) (m := 0) hG hNo14 hI hSize hProfile.1
        hThree.1 hThree.2.1 e hAdj
    let S := fun i : Fin 3 => elevenDiamondPhysicalSupport G e (a i)
    have hTri (i : Fin 3) : elevenDiamondFourTriangleFree (S i) :=
      eleven_diamond_restricted_triangle_free hG e hAdj (a i)
    have hCover : ∀ p ∈ elevenDiamondFourEdges,
        elevenDiamondFourCovers (S 0) p ∨ elevenDiamondFourCovers (S 1) p ∨
          elevenDiamondFourCovers (S 2) p := by
      intro p hp
      rcases hEdges p hp with ⟨i, hi⟩ | ⟨j, _, _, _, _⟩
      · fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      · exact Fin.elim0 j
    rcases eleven_diamond_three_good_wing (S 0) (S 1) (S 2) (hTri 0) (hTri 1) (hTri 2) hCover with h | h | h
    · apply eleven_diamond_good_wing_physical hNo14 hI hSize e hAdj a b hA hClass 0 h.1
      · intro j hj; fin_cases j
        · exact False.elim (hj rfl)
        · exact h.2.1
        · exact h.2.2
      · intro j; exact Fin.elim0 j
    · apply eleven_diamond_good_wing_physical hNo14 hI hSize e hAdj a b hA hClass 1 h.1
      · intro j hj; fin_cases j
        · exact h.2.1
        · exact False.elim (hj rfl)
        · exact h.2.2
      · intro j; exact Fin.elim0 j
    · apply eleven_diamond_good_wing_physical hNo14 hI hSize e hAdj a b hA hClass 2 h.1
      · intro j hj; fin_cases j
        · exact h.2.1
        · exact h.2.2
        · exact False.elim (hj rfl)
      · intro j; exact Fin.elim0 j
  · obtain ⟨a, b, hA, hB, hClass, hEdges⟩ :=
      eleven_diamond_anchor_labels (n := 2) (m := 2) hG hNo14 hI hSize hProfile.1
        hTwo.1 hTwo.2.1 e hAdj
    let S := fun i : Fin 2 => elevenDiamondPhysicalSupport G e (a i)
    let T := fun i : Fin 2 => elevenDiamondPhysicalSupport G e (b i)
    have hTri (i : Fin 2) : elevenDiamondFourTriangleFree (S i) :=
      eleven_diamond_restricted_triangle_free hG e hAdj (a i)
    have hSizeT (i : Fin 2) : (T i).card ≤ 2 := by
      have h := eleven_diamond_restricted_card_le_link e (b i)
      have hCap := (eleven_anchor_link_caps hG hNo14 hI hSize (hB i).1).2.2.1 (hB i).2
      change (elevenDiamondPhysicalSupport G e (b i)).card ≤ 2
      exact h.trans hCap
    have hCover : ∀ p ∈ elevenDiamondFourEdges,
        elevenDiamondFourCovers (S 0) p ∨ elevenDiamondFourCovers (S 1) p ∨
          (elevenDiamondFourCovers (T 0) p ∧ elevenDiamondFourCovers (T 1) p) := by
      intro p hp
      rcases hEdges p hp with ⟨i, hi⟩ | ⟨j, l, hjl, hj, hl⟩
      · fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
      · fin_cases j <;> fin_cases l
        · exact False.elim (hjl rfl)
        · exact Or.inr (Or.inr ⟨hj, hl⟩)
        · exact Or.inr (Or.inr ⟨hl, hj⟩)
        · exact False.elim (hjl rfl)
    rcases eleven_diamond_two_double_good_wing (S 0) (S 1) (T 0) (T 1)
        (hSizeT 0) (hSizeT 1) (hTri 0) (hTri 1) hCover with h | h
    · apply eleven_diamond_good_wing_physical hNo14 hI hSize e hAdj a b hA hClass 0 h.1
      · intro j hj; fin_cases j
        · exact False.elim (hj rfl)
        · exact h.2.1
      · intro j; fin_cases j
        · exact h.2.2.1
        · exact h.2.2.2
    · apply eleven_diamond_good_wing_physical hNo14 hI hSize e hAdj a b hA hClass 1 h.1
      · intro j hj; fin_cases j
        · exact h.2.1
        · exact False.elim (hj rfl)
      · intro j; fin_cases j
        · exact h.2.2.1
        · exact h.2.2.2

open Classical in
/-- All three eight-edge six-residue atlas shapes are impossible below the
eleven-anchor effective-contact floor. -/
theorem eleven_anchor_six_eight_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 8) : False := by
  obtain ⟨i, hi, e, hAdj⟩ := eleven_eight_residue_labels hG hNo14 hI hSize hR hE
  rcases hi with hi | hi | hi
  · have h : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenEightGraph 0).Adj x y := by
      intro x y
      simpa [elevenEightGraph, hi] using hAdj x y
    exact eleven_eight_23_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e h
  · have h : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenEightGraph 1).Adj x y := by
      intro x y
      simpa [elevenEightGraph, hi] using hAdj x y
    exact eleven_eight_31_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e h
  · have h : ∀ x y, G.Adj (e x).val (e y).val ↔ elevenEightDiamond.Adj x y := by
      intro x y
      simpa [elevenEightDiamond, hi] using hAdj x y
    exact eleven_eight_32_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e h

end Erdos151.Order67
