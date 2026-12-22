import Order67ElevenAnchorSixNineAtlas
import Order67ElevenAnchorReplayDegree

/-! Nine-edge residues with two disjoint forced triangles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenNineTwoTriangleLabel (k : Fin 2) : Nat := if k = 0 then 20 else 28

def elevenNineTriangle (k : Fin 2) (side : Fin 2) : Fin 3 → Fin 6 :=
  if k = 0 then if side = 0 then ![0, 3, 4] else ![1, 2, 5]
  else if side = 0 then ![0, 2, 5] else ![1, 3, 4]

def elevenNineTwoTriangleEdges (k : Fin 2) : Finset (Fin 6 × Fin 6) :=
  if k = 0 then {(0, 3), (0, 4), (3, 4), (1, 2), (1, 5), (2, 5)}
  else {(0, 2), (0, 5), (2, 5), (1, 3), (1, 4), (3, 4)}

def elevenNineTriangleFree (i : Nat) (S : Finset (Fin 6)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ¬ ((elevenNineGraph i).Adj x y ∧ (elevenNineGraph i).Adj x z ∧ (elevenNineGraph i).Adj y z)

instance (i : Nat) (S : Finset (Fin 6)) : Decidable (elevenNineTriangleFree i S) := by
  unfold elevenNineTriangleFree
  infer_instance

set_option maxHeartbeats 0 in
theorem eleven_nine_two_triangle_finite :
    (∀ k, ∀ p ∈ elevenNineTwoTriangleEdges k, elevenNineForced (elevenNineTwoTriangleLabel k) p.1 p.2) ∧
    (∀ k, ∀ S : Finset (Fin 6), elevenNineTriangleFree (elevenNineTwoTriangleLabel k) S →
      ((elevenNineTwoTriangleEdges k).filter (elevenSevenCovers S)).card ≤ 2 ∧
      ∀ s, ((univ : Finset (Fin 3)).filter fun x => elevenNineTriangle k s x ∈ S).card ≤ 2) ∧
    (∀ k, ∀ S : Finset (Fin 6), S.card ≤ 2 →
      ((elevenNineTwoTriangleEdges k).filter (elevenSevenCovers S)).card ≤ 1) ∧
    (∀ k s x y, x ≠ y →
      (elevenNineTriangle k s x, elevenNineTriangle k s y) ∈ elevenNineTwoTriangleEdges k ∨
      (elevenNineTriangle k s y, elevenNineTriangle k s x) ∈ elevenNineTwoTriangleEdges k) ∧
    (∀ k v, ∃ s x, elevenNineTriangle k s x = v) := by
  decide +kernel

open Classical in
theorem eleven_nine_support_triangle_free
    {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {i : Nat} (hG : G.CliqueFree 4)
    (e : Fin 6 ≃ (R : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y) (a : Fin 67) :
    elevenNineTriangleFree i (elevenSevenSupport G e a) := by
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
theorem eleven_nine_two_triangle_support_bound
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenNineGraph (elevenNineTwoTriangleLabel k)).Adj i j) :
    let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
    let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
    12 ≤ 4 * small.card + medium.card := by
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  let covers := fun p a => elevenSevenCovers (elevenSevenSupport G e a) p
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
  have hCover : ∀ p ∈ elevenNineTwoTriangleEdges k, (∃ a ∈ small, covers p a) ∨
      ∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers p a ∧ covers p b := by
    intro p hp
    have hf := eleven_nine_physical_forced e hAdj (eleven_nine_two_triangle_finite.1 k p hp)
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
  have hSmall : ∀ a ∈ small, ((elevenNineTwoTriangleEdges k).filter (fun p => covers p a)).card ≤ 2 := by
    intro a ha
    exact (eleven_nine_two_triangle_finite.2.1 k _ (eleven_nine_support_triangle_free hG e hAdj a)).1
  have hMedium : ∀ a ∈ medium, ((elevenNineTwoTriangleEdges k).filter (fun p => covers p a)).card ≤ 1 := by
    intro a ha
    obtain ⟨haI, haP⟩ := mem_filter.mp ha
    have hc := ((eleven_anchor_link_caps hG hNo14 hI hSize haI).2.2.1 haP)
    exact eleven_nine_two_triangle_finite.2.2.1 k _ ((eleven_seven_support_card_le_link e a).trans hc)
  have h := forced_edge_support_count (elevenNineTwoTriangleEdges k) small medium covers hCover hSmall hMedium
  change 12 ≤ 4 * small.card + medium.card
  fin_cases k <;> norm_num [elevenNineTwoTriangleEdges] at h <;> exact h

open Classical in
theorem eleven_nine_two_triangle_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hG : G.CliqueFree 4)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ i j, G.Adj (e i).val (e j).val ↔ (elevenNineGraph (elevenNineTwoTriangleLabel k)).Adj i j) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8 := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let small := I.filter fun a => (privateGroup (G := G) I a).card ≤ 1
  let medium := I.filter fun a => (privateGroup (G := G) I a).card = 2
  have hCount := eleven_nine_two_triangle_support_bound hG hNo14 hI hSize k e hAdj
  change 12 ≤ 4 * small.card + medium.card at hCount
  have hSmall : small.card = c 0 + c 1 := by
    have h := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p ≤ 1 then 1 else 0)
    norm_num at h
    exact h
  have hMedium : medium.card = c 2 := by
    have h := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p = 2 then 1 else 0)
    norm_num at h
    exact h
  rw [hSmall, hMedium] at hCount
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  dsimp only at hProfile
  rw [hR, hE] at hProfile
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 9, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  change c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8
  rcases hProfile with h | h | h | h | h <;> omega

open Classical in
theorem eleven_anchor_three_one_private_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hProf : let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ c 3 = 8) :
    ∃ a : Fin 3 ↪ Fin 67,
      (∀ j, a j ∈ I ∧ (privateGroup (G := G) I (a j)).card = 1) ∧
      ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j := by
  let A := I.filter fun a => elevenAnchorPrivateSize G I a = 1
  have hACard : A.card = 3 := hProf.2.1
  have hAType : Fintype.card (A : Set (Fin 67)) = 3 := by simpa using hACard
  let f : Fin 3 ≃ (A : Set (Fin 67)) := (Fintype.equivFinOfCardEq hAType).symm
  let a : Fin 3 ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨a, ?_, ?_⟩
  · intro j
    obtain ⟨hj, hp⟩ := mem_filter.mp (f j).property
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hj
    refine ⟨hj, ?_⟩
    change (privateGroup (G := G) I (f j).val).card = 1
    rw [← hVal, hp]
    rfl
  · intro b hb x hx hbx
    have hp := eleven_seven_link_anchor_one_private hG hNo14 hI hSize hProf.1 hProf.2.2.1 hb hx hbx
    have hVal := eleven_anchor_private_size_eq hNo14 hI hSize hb
    have hOne : elevenAnchorPrivateSize G I b = 1 := Fin.ext (by rw [hVal, hp]; rfl)
    have hbA : b ∈ A := mem_filter.mpr ⟨hb, hOne⟩
    refine ⟨f.symm ⟨b, hbA⟩, ?_⟩
    simp [a]

open Classical in
theorem eleven_nine_forced_triangle_colors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {i : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph i).Adj x y)
    (a : Fin 3 ↪ Fin 67)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j)
    (t : Fin 3 → Fin 6) (hForced : ∀ x y, x ≠ y → elevenNineForced i (t x) (t y)) :
    ∃ color : Fin 3 → Fin 3, Function.Injective color ∧
      ∀ x j, G.Adj (a j) (e (t x)).val ↔ color x ≠ j := by
  let S := fun j : Fin 3 => (univ : Finset (Fin 3)).filter fun x => G.Adj (a j) (e (t x)).val
  have hSizeS (j : Fin 3) : (S j).card ≤ 2 := by
    by_contra! hn
    have hEq : S j = univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
    have hSees (x : Fin 3) : G.Adj (a j) (e (t x)).val :=
      (mem_filter.mp (show x ∈ S j by rw [hEq]; simp)).2
    have hEdge (x y : Fin 3) (hxy : x ≠ y) : G.Adj (e (t x)).val (e (t y)).val :=
      (hAdj (t x) (t y)).mpr (hForced x y hxy).1
    have hTriangle : G.IsNClique 3 ({(e (t 0)).val, (e (t 1)).val, (e (t 2)).val} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨_, _, _, hEdge 0 1 (by decide), hEdge 0 2 (by decide), hEdge 1 2 (by decide), rfl⟩
    apply hG _ (hTriangle.insert (a := a j) ?_)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hSees 0
    · exact hSees 1
    · exact hSees 2
  have hCover (x y : Fin 3) (hxy : x ≠ y) : ∃ j, x ∈ S j ∧ y ∈ S j := by
    have hf := eleven_nine_physical_forced e hAdj (hForced x y hxy)
    obtain ⟨b, hb, hbx, hby⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize
      (e (t x)).property (e (t y)).property hf
    obtain ⟨j, rfl⟩ := hAll b hb _ (e (t x)).property hbx
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hbx⟩, mem_filter.mpr ⟨mem_univ _, hby⟩⟩
  obtain ⟨color, hColor, hRel⟩ := eleven_three_support_triangle_colors S hSizeS hCover
  exact ⟨color, hColor, by simpa [S] using hRel⟩

open Classical in
theorem eleven_nine_two_triangle_colors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph (elevenNineTwoTriangleLabel k)).Adj x y)
    (a : Fin 3 ↪ Fin 67)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j) :
    ∃ color : Fin 6 → Fin 3,
      (∀ v j, G.Adj (a j) (e v).val ↔ color v ≠ j) ∧
      ∀ s, Function.Injective (color ∘ elevenNineTriangle k s) := by
  have hForced (s : Fin 2) (x y : Fin 3) (hxy : x ≠ y) :
      elevenNineForced (elevenNineTwoTriangleLabel k) (elevenNineTriangle k s x) (elevenNineTriangle k s y) := by
    rcases eleven_nine_two_triangle_finite.2.2.2.1 k s x y hxy with h | h
    · exact eleven_nine_two_triangle_finite.1 k _ h
    · obtain ⟨hadj, ⟨z, hzy, hzx⟩, w, hwy, hwx⟩ := eleven_nine_two_triangle_finite.1 k _ h
      exact ⟨hadj.symm, ⟨z, hzx, hzy⟩, w, hwx, hwy⟩
  choose colors hInj hColors using fun s => eleven_nine_forced_triangle_colors
    hG hNo14 hI hSize e hAdj a hAll (elevenNineTriangle k s) (hForced s)
  have hMiss (v : Fin 6) : ∃ j : Fin 3, ¬ G.Adj (a j) (e v).val := by
    obtain ⟨s, x, rfl⟩ := eleven_nine_two_triangle_finite.2.2.2.2 k v
    exact ⟨colors s x, fun h => (hColors s x _).mp h rfl⟩
  let color : Fin 6 → Fin 3 := fun v => (hMiss v).choose
  have hColorEq (s : Fin 2) (x : Fin 3) : color (elevenNineTriangle k s x) = colors s x := by
    by_contra hn
    exact (hMiss (elevenNineTriangle k s x)).choose_spec ((hColors s x _).mpr fun h => hn h.symm)
  refine ⟨color, ?_, ?_⟩
  · intro v j
    obtain ⟨s, x, rfl⟩ := eleven_nine_two_triangle_finite.2.2.2.2 k v
    rw [hColorEq]
    exact hColors s x j
  · intro s x y hxy
    change color (elevenNineTriangle k s x) = color (elevenNineTriangle k s y) at hxy
    rw [hColorEq, hColorEq] at hxy
    exact hInj s hxy

end Erdos151.Order67
