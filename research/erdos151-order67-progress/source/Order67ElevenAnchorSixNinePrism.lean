import Order67ElevenAnchorSixNineColoring

/-! The triangular prism admits a safe replacement at one or two anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenPrismKeep (color : Fin 6 → Fin 3) : Finset (Fin 3) :=
  if color 1 = 2 ∧ color 2 = 1 then {0} else {1, 2}

def elevenPrismDelete (color : Fin 6 → Fin 3) : Fin 3 :=
  if color 1 = 2 ∧ color 2 = 1 then 1 else 0

def elevenPrismTake (color : Fin 6 → Fin 3) : Finset (Fin 6) :=
  if color 1 = 0 then if color 2 = 1 then {2, 4, 5} else {2, 3, 4}
  else if color 1 = 1 then if color 2 = 0 then {1, 3, 4} else {1, 2, 3}
  else if color 2 = 0 then {1, 3, 5} else {0, 1, 3, 5}

def elevenPrismReplacement (color : Fin 6 → Fin 3) : Prop :=
    elevenPrismDelete color ∉ elevenPrismKeep color ∧
    (elevenPrismKeep color).card + (elevenPrismTake color).card = 5 ∧
    elevenNineTriangleFree 20 (elevenPrismTake color) ∧
    ∀ j ∈ elevenPrismKeep color, ∀ x ∈ elevenPrismTake color, ∀ y ∈ elevenPrismTake color,
      (elevenNineGraph 20).Adj x y → color x = j ∨ color y = j

private def elevenPrismReplacementCheck (color : Fin 6 → Fin 3) : Bool :=
  let A := elevenPrismKeep color
  let J := elevenPrismTake color
  decide (elevenPrismDelete color ∉ A) && decide (A.card + J.card = 5) &&
    decide (elevenNineTriangleFree 20 J) &&
    (List.finRange 3).all fun j => (List.finRange 6).all fun x => (List.finRange 6).all fun y =>
      decide (j ∈ A → x ∈ J → y ∈ J → (elevenNineGraph 20).Adj x y → color x = j ∨ color y = j)

private theorem eleven_prism_check_sound (color : Fin 6 → Fin 3)
    (h : elevenPrismReplacementCheck color = true) : elevenPrismReplacement color := by
  simp only [elevenPrismReplacementCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hDelete, hCard⟩, hTri⟩, hBlock⟩ := h
  refine ⟨hDelete, hCard, hTri, ?_⟩
  intro j hj x hx y hy hxy
  have hj' := List.all_eq_true.mp hBlock j (List.mem_finRange j)
  have hx' := List.all_eq_true.mp hj' x (List.mem_finRange x)
  have hy' := List.all_eq_true.mp hx' y (List.mem_finRange y)
  exact of_decide_eq_true hy' hj hx hy hxy

set_option maxHeartbeats 0 in
private theorem eleven_prism_table : ∀ a b c : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → elevenPrismReplacementCheck ![0, a, b, 1, 2, c] = true := by
  decide +kernel

theorem eleven_prism_replacement_finite (color : Fin 6 → Fin 3)
    (h0 : color 0 = 0) (h3 : color 3 = 1) (h4 : color 4 = 2)
    (h12 : color 1 ≠ color 2) (h15 : color 1 ≠ color 5) (h25 : color 2 ≠ color 5) :
    elevenPrismReplacement color := by
  have hEq : color = ![0, color 1, color 2, 1, 2, color 5] := by
    funext v
    fin_cases v <;> simp [h0, h3, h4]
  rw [hEq]
  exact eleven_prism_check_sound _ (eleven_prism_table (color 1) (color 2) (color 5) h12 h15 h25)

private theorem eleven_three_colors_have_common_anchor : ∀ x y : Fin 3, ∃ j : Fin 3, x ≠ j ∧ y ≠ j := by
  decide +kernel

open Classical in
theorem eleven_nine_ordinary_neighbors_of_colors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 3 ↪ Fin 67)
    (hA : ∀ j, a j ∈ I)
    (hAll : ∀ b ∈ I, ∀ x ∈ residue (G := G) I, G.Adj b x → ∃ j, b = a j)
    (color : Fin 6 → Fin 3) (hColor : ∀ v j, G.Adj (a j) (e v).val ↔ color v ≠ j) (v : Fin 6) :
    ordinaryNeighbors (G := G) I (e v).val = ((univ : Finset (Fin 3)).erase (color v)).map a := by
  ext b
  constructor
  · intro hb
    obtain ⟨hbI, hbAdj⟩ := mem_ordinaryNeighbors.mp hb
    obtain ⟨j, rfl⟩ := hAll b hbI _ (e v).property hbAdj.symm
    exact mem_map.mpr ⟨j, mem_erase.mpr ⟨((hColor v j).mp hbAdj.symm).symm, mem_univ _⟩, rfl⟩
  · intro hb
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    exact mem_ordinaryNeighbors.mpr ⟨hA j, ((hColor v j).mpr (mem_erase.mp hj).1.symm).symm⟩

open Classical in
theorem eleven_nine_one_private_misses_residue
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hProf : elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 3 = 8)
    (hDegree : ∀ x ∈ residue (G := G) I, 2 ≤ (ordinaryNeighbors (G := G) I x).card)
    {b : Fin 67} (hb : b ∈ I) (hbP : (privateGroup (G := G) I b).card = 1) :
    ∀ x ∈ residue (G := G) I, ∀ p ∈ privateGroup (G := G) I b, ¬ G.Adj x p := by
  let R := residue (G := G) I
  let cross := crossContacts (G := G) I R
  let base := fun a => if (privateGroup (G := G) I a).card = 3 then 6 else 0
  have hOrd : 12 ≤ ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card := by
    calc
      12 = ∑ _x ∈ R, 2 := by simp [R, hR]
      _ ≤ _ := sum_le_sum hDegree
  have hPhys := (eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal).2.2
  change 2 * (G.induce (R : Set (Fin 67))).edgeFinset.card +
      (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) + (∑ a ∈ I, cross a) ≤ 13 * R.card at hPhys
  rw [hR, hE] at hPhys
  have hCross : (∑ a ∈ I, cross a) ≤ 48 := by omega
  have hBase : (∑ a ∈ I, base a) = 48 := by
    have h := eleven_anchor_sum_private_weights hNo14 hI hSize (fun p => if p = 3 then 6 else 0)
    simpa [base, hProf] using h
  have hPoint (a : Fin 67) (ha : a ∈ I) : base a ≤ cross a := by
    by_cases hp : (privateGroup (G := G) I a).card = 3
    · have h := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha hp
      change max R.card (2 * R.card - 6) ≤ cross a at h
      rw [hR] at h
      simpa [base, hp] using h
    · simp [base, hp]
  have hSum := sum_le_sum (s := I.erase b) (fun a ha => hPoint a (mem_of_mem_erase ha))
  have hBaseSplit := sum_erase_add _ base hb
  have hCrossSplit := sum_erase_add _ cross hb
  have hBaseB : base b = 0 := by simp [base, hbP]
  have hZero : cross b = 0 := by omega
  intro x hx p hp hxp
  have hn : 1 ≤ ((privateGroup (G := G) I b).filter (G.Adj x)).card :=
    card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hxp⟩⟩
  have hxle : ((privateGroup (G := G) I b).filter (G.Adj x)).card ≤ cross b := by
    unfold cross crossContacts
    exact single_le_sum (f := fun y => ((privateGroup (G := G) I b).filter (G.Adj y)).card)
      (fun _ _ => Nat.zero_le _) hx
  omega

open Classical in
private theorem eleven_nine_private_continuation_bound
    {G : SimpleGraph (Fin 67)} {I A J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hA : A ⊆ I.erase a) (hJsub : J ⊆ residue (G := G) I)
    (hTsub : T ⊆ privateGroup (G := G) I a) (hJ : Safe G J)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ A, ∀ x ∈ J, ∀ y ∈ J, G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    A.card + T.card + J.card ≤ 13 := by
  have hAI : A ⊆ I := hA.trans (erase_subset _ _)
  have hAInd : G.IsIndepSet A := hI.mono (coe_subset.mpr hAI)
  have hTInd : G.IsIndepSet T := (privateGroup_independent I a).mono (coe_subset.mpr hTsub)
  have hBase : Safe G (A ∪ T) := safe_union_of_independent hAInd hTInd
    (fun b hb t ht => privateGroup_pair_compatible b (hA hb) t (hTsub ht))
  have hAnchor (b x : Fin 67) (hb : b ∈ A ∪ T) (hx : x ∈ J) (hbx : G.Adj b x) : b ∈ A :=
    (mem_union.mp hb).resolve_right (fun ht => hMiss x hx b ht hbx.symm)
  have hSafe : Safe G ((A ∪ T) ∪ J) := by
    refine safe_union_of_no_cross_triangle hBase hJ ?_ ?_ ?_
    · intro b hb x hx hbare
      exact residue_misses_anchors (hJsub hx) b (hAI (hAnchor b x hb hx hbare.1))
        ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
    · rintro u hu v hv x hx ⟨huv, hux, hvx⟩
      exact hAInd (hAnchor u x hu hx hux) (hAnchor v x hv hx hvx) huv.ne huv
    · rintro x hx y hy b hb ⟨hxy, hxb, hyb⟩
      exact hBlocked b (hAnchor b x hb hx hxb.symm) x hx y hy hxy ⟨hxb.symm, hyb.symm⟩
  have hAT : Disjoint A T := (privateGroup_disjoint_anchors I a).mono hAI hTsub
  have hAJ : Disjoint (A ∪ T) J := by
    apply Finset.disjoint_left.mpr
    intro x hx hxJ
    rcases mem_union.mp hx with ha | ht
    · exact (mem_residue.mp (hJsub hxJ)).1 (hAI ha)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) (hJsub hxJ) (hTsub ht)
  have hBound := hNo14 _ hSafe
  rwa [card_union_of_disjoint hAJ, card_union_of_disjoint hAT] at hBound

open Classical in
theorem eleven_nine_prism_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph 20).Adj x y) : False := by
  have hProf := eleven_nine_two_triangle_profile hNo14 hG hI hLocal hSize hCut hR hE 0 e hAdj
  obtain ⟨original, hOriginal, hOriginalAll⟩ := eleven_anchor_three_one_private_labels hG hNo14 hI hSize hProf
  obtain ⟨raw, hRaw, hRain⟩ := eleven_nine_two_triangle_colors hG hNo14 hI hSize 0 e hAdj original hOriginalAll
  let f : Fin 3 ≃ Fin 3 := Equiv.ofBijective (raw ∘ elevenNineTriangle 0 0)
    ⟨hRain 0, Finite.surjective_of_injective (hRain 0)⟩
  let a := f.toEmbedding.trans original
  let color : Fin 6 → Fin 3 := f.symm ∘ raw
  have hA (j : Fin 3) : a j ∈ I ∧ (privateGroup (G := G) I (a j)).card = 1 := hOriginal (f j)
  have hAll (b : Fin 67) (hb : b ∈ I) (x : Fin 67) (hx : x ∈ residue (G := G) I)
      (hbx : G.Adj b x) : ∃ j, b = a j := by
    obtain ⟨j, rfl⟩ := hOriginalAll b hb x hx hbx
    exact ⟨f.symm j, by simp [a]⟩
  have hColor (v : Fin 6) (j : Fin 3) : G.Adj (a j) (e v).val ↔ color v ≠ j := by
    change G.Adj (original (f j)) (e v).val ↔ f.symm (raw v) ≠ j
    rw [hRaw]
    exact not_congr f.symm_apply_eq.symm
  have hFirst (j : Fin 3) : color (elevenNineTriangle 0 0 j) = j := f.symm_apply_apply j
  have hRight : Function.Injective (color ∘ elevenNineTriangle 0 1) := f.symm.injective.comp (hRain 1)
  have h12 : color 1 ≠ color 2 := fun h => (by decide : (0 : Fin 3) ≠ 1) (@hRight 0 1 h)
  have h15 : color 1 ≠ color 5 := fun h => (by decide : (0 : Fin 3) ≠ 2) (@hRight 0 2 h)
  have h25 : color 2 ≠ color 5 := fun h => (by decide : (1 : Fin 3) ≠ 2) (@hRight 1 2 h)
  obtain ⟨hDeleted, hParts, hTri, hBlock⟩ :=
    eleven_prism_replacement_finite color (hFirst 0) (hFirst 1) (hFirst 2) h12 h15 h25
  let d := elevenPrismDelete color
  let B := ((univ : Finset (Fin 3)) \ elevenPrismKeep color).map a
  let A := I \ B
  let P := privateGroup (G := G) I (a d)
  let embed : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let J := (elevenPrismTake color).map embed
  have hB : B ⊆ I := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := mem_map.mp hb
    exact (hA j).1
  have hdB : a d ∈ B := mem_map.mpr ⟨d, mem_sdiff.mpr ⟨mem_univ _, hDeleted⟩, rfl⟩
  have hRetain : A ⊆ I.erase (a d) := by
    intro b hb
    obtain ⟨hbI, hbB⟩ := mem_sdiff.mp hb
    exact mem_erase.mpr ⟨fun h => hbB (h.symm ▸ hdB), hbI⟩
  have hJsub : J ⊆ residue (G := G) I := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact (e v).property
  have hJ : Safe G J := by
    constructor
    · rintro x hx y hy z hz ⟨hxy, hxz, hyz⟩
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      exact hTri u hu v hv w hw ⟨(hAdj u v).mp hxy, (hAdj u w).mp hxz, (hAdj v w).mp hyz⟩
    · intro x hx y hy hBare
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := mem_map.mp hy
      obtain ⟨j, hu, hv⟩ := eleven_three_colors_have_common_anchor (color u) (color v)
      exact hBare.2 ⟨a j, (hColor u j).mpr hu, (hColor v j).mpr hv⟩
  have hDegree (x : Fin 67) (hx : x ∈ residue (G := G) I) :
      2 ≤ (ordinaryNeighbors (G := G) I x).card := by
    obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
    have hv' : (e v).val = x := congrArg Subtype.val hv
    rw [← hv', eleven_nine_ordinary_neighbors_of_colors e a (fun j => (hA j).1) hAll color hColor v]
    simp
  have hMiss : ∀ x ∈ J, ∀ p ∈ P, ¬ G.Adj x p := fun x hx =>
    eleven_nine_one_private_misses_residue hG hNo14 hI hLocal hSize hR hE hProf.2.2.2 hDegree
      (hA d).1 (hA d).2 x (hJsub hx)
  have hBlocked (b : Fin 67) (hb : b ∈ A) (x : Fin 67) (hx : x ∈ J) (y : Fin 67) (hy : y ∈ J)
      (hxy : G.Adj x y) : ¬ (G.Adj b x ∧ G.Adj b y) := by
    intro hBoth
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    obtain ⟨j, rfl⟩ := hAll b (mem_sdiff.mp hb).1 _ (e u).property hBoth.1
    have hj : j ∈ elevenPrismKeep color := by
      by_contra hn
      exact (mem_sdiff.mp hb).2 (mem_map.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, hn⟩, rfl⟩)
    rcases hBlock j hj u hu v hv ((hAdj u v).mp hxy) with h | h
    · exact (hColor u j).mp hBoth.1 h
    · exact (hColor v j).mp hBoth.2 h
  have hBound := eleven_nine_private_continuation_bound hNo14 hI hRetain hJsub
    (show P ⊆ privateGroup (G := G) I (a d) from Subset.rfl) hJ hMiss hBlocked
  have hACard := card_sdiff_add_card_eq_card hB
  change A.card + B.card = I.card at hACard
  have hBCard : B.card + (elevenPrismKeep color).card = 3 := by
    simpa [B] using (card_sdiff_add_card_eq_card (subset_univ (elevenPrismKeep color)))
  have hPC : P.card = 1 := (hA d).2
  have hJC : J.card = (elevenPrismTake color).card := card_map _
  omega

#print axioms eleven_nine_prism_excluded_of_labels

end Erdos151.Order67
