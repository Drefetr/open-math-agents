import Order67ElevenAnchorJointCredit
import Order67ElevenAnchorResidualAtlasPhysical
import Order67ElevenAnchorCataloguePhysical

/-! The six-vertex, ten-edge residue with at most one ambient bare edge. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- An ordinary-unique vertex in a one-private group converts a bound on
its residual bare neighbors into a cross-cost bound. -/
theorem eleven_six_one_unique_cross_of_bare_neighbors
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a x : Fin 67} {k : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hR : (residue (G := G) I).card = 6)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hBare : ((residue (G := G) I).filter (Bare G x)).card ≤ k) :
    2 ≤ crossContacts (G := G) I (residue (G := G) I) a + k := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, _, hW⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  have hWcard : W.card ≤ 3 := card_le_three_of_independent_one hG (T := W) (by
    intro J hJW hInd
    have hj := hW J hJW hInd
    change P.card + J.card ≤ 2 at hj
    change P.card = 1 at hOne
    omega)
  have hBsub : B ⊆ R.filter (Bare G x) := by
    intro y hy
    obtain ⟨hyT, hyB⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_tenAnchorUntouched.mp hyT).1, hyB⟩
  have hBcard : B.card ≤ k := (card_le_card hBsub).trans hBare
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 6 at hR
  change 2 ≤ crossContacts (G := G) I R a + k
  omega


/-- All ambient bare edges induced by a residual set have the same unordered endpoints. -/
def ElevenResidueAtMostOneBareEdge (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ u ∈ R, ∀ v ∈ R,
    Bare G x y → Bare G u v → ({x,y} : Finset (Fin 67)) = {u,v}

open Classical in
/-- If the residue has at most one bare edge, a one-private anchor pays at
least its number of ordinary-unique vertices in cross contacts. -/
theorem eleven_six_one_cross_ge_unique
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) (ha : a ∈ I)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hR : (residue (G := G) I).card = 6)
    (hBareOne : ElevenResidueAtMostOneBareEdge G (residue (G := G) I)) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤
      crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let B := fun x => R.filter (Bare G x)
  change U.card ≤ crossContacts (G := G) I R a
  have hBareAt (x : Fin 67) (hx : x ∈ R) : (B x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hyR, hxy⟩ := mem_filter.mp hy
    obtain ⟨hzR, hxz⟩ := mem_filter.mp hz
    have heq := hBareOne x hx y hyR x hx z hzR hxy hxz
    have hm : y ∈ ({x,z} : Finset (Fin 67)) := by rw [← heq]; simp
    rcases mem_insert.mp hm with h | h
    · exact False.elim (hxy.1.ne h.symm)
    · exact mem_singleton.mp h
  have hAnchor (x : Fin 67) (hx : x ∈ U) : G.Adj x a := by
    have heq := (mem_filter.mp hx).2
    have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
    exact (mem_ordinaryNeighbors.mp haN).2
  have hq := eleven_anchor_unique_le_two hG hLocal ha
  change U.card ≤ 2 at hq
  by_cases hz : U.card = 0
  · simp [hz]
  by_cases ht : U.card = 1
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have hc := eleven_six_one_unique_cross_of_bare_neighbors hG hNo14 hI hSize ha hOne hR hx (hBareAt x hxR)
    change 2 ≤ crossContacts (G := G) I R a + 1 at hc
    omega
  have hTwo : U.card = 2 := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have hxR : x ∈ R := (mem_filter.mp hx).1
  have hyR : y ∈ R := (mem_filter.mp hy).1
  have hNoXY : ¬ Bare G x y := fun hb => hb.2 ⟨a, (hAnchor x hx).symm, (hAnchor y hy).symm⟩
  have hEmpty : (B x).card = 0 ∨ (B y).card = 0 := by
    by_contra! hh
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (B x).card by omega)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B y).card by omega)
    obtain ⟨huR, hxu⟩ := mem_filter.mp hu
    obtain ⟨hvR, hyv⟩ := mem_filter.mp hv
    have heq := hBareOne x hxR u huR y hyR v hvR hxu hyv
    have hm : y ∈ ({x,u} : Finset (Fin 67)) := by rw [heq]; simp
    rcases mem_insert.mp hm with h | h
    · exact hxy h.symm
    · have hyu : y = u := mem_singleton.mp h
      apply hNoXY
      simpa [hyu] using hxu
  rcases hEmpty with hx0 | hy0
  · have hc := eleven_six_one_unique_cross_of_bare_neighbors hG hNo14 hI hSize ha hOne hR hx (by omega : (B x).card ≤ 0)
    change 2 ≤ crossContacts (G := G) I R a + 0 at hc
    omega
  · have hc := eleven_six_one_unique_cross_of_bare_neighbors hG hNo14 hI hSize ha hOne hR hy (by omega : (B y).card ≤ 0)
    change 2 ≤ crossContacts (G := G) I R a + 0 at hc
    omega


/-- Cross cost at six residual vertices, including all ordinary uniques, when
there is no empty private group and at most one bare residual edge. -/
theorem eleven_six_ten_cross_pointwise
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) (ha : a ∈ I)
    (hPositive : 1 ≤ (privateGroup (G := G) I a).card)
    (hR : (residue (G := G) I).card = 6)
    (hBareOne : ElevenResidueAtMostOneBareEdge G (residue (G := G) I)) :
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
    (if p = 2 then 3 else if p = 3 then 6 else 0) + q ≤
      crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let U := ordinaryUnique (G := G) I R a
  let p := P.card
  let q := U.card
  let cross := crossContacts (G := G) I R a
  change R.card = 6 at hR
  change 1 ≤ p at hPositive
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hCaps := eleven_anchor_unique_caps hG hNo14 hI hLocal hSize ha
  change p + q ≤ 3 ∧ q ≤ 2 ∧ (p = 2 → q ≤ 1) ∧ (p = 3 → q = 0) at hCaps
  change (if p = 2 then 3 else if p = 3 then 6 else 0) + q ≤ cross
  interval_cases hp' : p
  · have hc := eleven_six_one_cross_ge_unique hG hNo14 hI hLocal hSize ha
      (show P.card = 1 from hp') hR hBareOne
    change q ≤ cross at hc
    simpa [hp'] using hc
  · by_cases hq : q = 0
    · have hc := eleven_anchor_size_two_cross_cost hG hNo14 hI hSize ha (show P.card = 2 from hp')
      change R.card - 3 ≤ cross at hc
      simp [hp', hq]
      omega
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
      have hc := eleven_anchor_size_two_unique_cross_cost hNo14 hI hSize ha
        (show P.card = 2 from hp') hx
      change R.card - 2 ≤ cross at hc
      simp [hp']
      omega
  · have hc := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha (show P.card = 3 from hp')
    change max R.card (2 * R.card - 6) ≤ cross at hc
    simp [hp']
    omega

open Classical in
/-- The two tight e=10 profiles contradict the physical degree ledger once
all private groups are nonempty and the bare residual edges are unique. -/
theorem eleven_six_ten_impossible_of_one_bare_edge
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 10)
    (hPositive : ∀ a ∈ I, 1 ≤ (privateGroup (G := G) I a).card)
    (hBase : 48 ≤ ∑ a ∈ I, (if (privateGroup (G := G) I a).card = 2 then 3
      else if (privateGroup (G := G) I a).card = 3 then 6 else 0))
    (hBareOne : ElevenResidueAtMostOneBareEdge G (residue (G := G) I)) : False := by
  let R := residue (G := G) I
  let cross := fun a => crossContacts (G := G) I R a
  let unique := fun a => (ordinaryUnique (G := G) I R a).card
  let base := fun a => if (privateGroup (G := G) I a).card = 2 then 3
    else if (privateGroup (G := G) I a).card = 3 then 6 else 0
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  have hc := sum_le_sum (s := I) (fun a ha =>
    eleven_six_ten_cross_pointwise hG hNo14 hI hLocal hSize ha (hPositive a ha) hR hBareOne)
  change (∑ a ∈ I, (base a + unique a)) ≤ (∑ a ∈ I, cross a) at hc
  simp only [sum_add_distrib] at hc
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  change R.card ≤ ord ∧ 2 * R.card ≤ ord + (∑ a ∈ I, unique a) ∧
    2 * (G.induce (R : Set (Fin 67))).edgeFinset.card + ord + (∑ a ∈ I, cross a) ≤ 13 * R.card at hPhys
  change 48 ≤ ∑ a ∈ I, base a at hBase
  change R.card = 6 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 10 at hE
  omega


/-- An internal edge with no triangle witness inside the six-vertex graph. -/
def elevenSixTenInternallyUnwitnessed (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (a b : Fin 6) : Prop :=
  H.Adj a b ∧ ∀ z : Fin 6, ¬ (H.Adj a z ∧ H.Adj b z)

instance (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (a b : Fin 6) :
    Decidable (elevenSixTenInternallyUnwitnessed H a b) := by
  unfold elevenSixTenInternallyUnwitnessed
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- In every ten-edge residue from the checked six-vertex complement atlas,
at most one unordered edge lacks an internal triangle witness. -/
theorem eleven_six_ten_atlas_unwitnessed_unique :
    ∀ i : Fin 38, i.val ∈ residualAtlasGood6 →
      let H := (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ
      H.edgeFinset.card = 10 →
      ∀ a b c d : Fin 6, elevenSixTenInternallyUnwitnessed H a b →
        elevenSixTenInternallyUnwitnessed H c d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide +kernel


open Classical in
/-- A physical ten-edge residue inherits the atlas's at-most-one-bare-edge property. -/
theorem eleven_six_ten_residue_bare_unique
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 10) :
    ElevenResidueAtMostOneBareEdge G (residue (G := G) I) := by
  let R := residue (G := G) I
  change R.card = 6 at hR
  let f : Fin 6 ≃ (R : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa [R] using hR)).symm
  obtain ⟨i, hi, e, hSide⟩ := eleven_anchor_filtered_residue_labels hG hNo14 hI hSize f hE.le
    atlasLevel6Rows residualAtlasGood6 elevenResidueAtlasGood6 residual_atlas_cover_6 eleven_residue_atlas_filter6
  have hGood : i.val ∈ residualAtlasGood6 := by
    have h : ∀ j : Fin 38, j.val ∈ elevenResidueAtlasGood6 → j.val ∈ residualAtlasGood6 := by decide +kernel
    exact h i hi
  let A := atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])
  let j : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let iso : G.comap j ≃g Aᶜ := ⟨Equiv.refl _, by
    intro a b
    exact (hSide a b).symm⟩
  have hGraphEdges : (G.comap j).edgeFinset.card = 10 := by
    rw [eleven_anchor_labeled_residue_edges e]
    exact hE
  have hAtlasEdges : Aᶜ.edgeFinset.card = 10 := iso.card_edgeFinset_eq ▸ hGraphEdges
  have hInternal {a b : Fin 6} (hb : Bare G (e a).val (e b).val) :
      elevenSixTenInternallyUnwitnessed Aᶜ a b := by
    refine ⟨(hSide a b).mp hb.1, ?_⟩
    intro z hz
    exact hb.2 ⟨(e z).val, ((hSide a z).mpr hz.1).symm, ((hSide b z).mpr hz.2).symm⟩
  intro x hx y hy u hu v hv hxy huv
  obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := e.surjective ⟨y, hy⟩
  obtain ⟨c, hc⟩ := e.surjective ⟨u, hu⟩
  obtain ⟨d, hd⟩ := e.surjective ⟨v, hv⟩
  have ha' : (e a).val = x := congrArg Subtype.val ha
  have hb' : (e b).val = y := congrArg Subtype.val hb
  have hc' : (e c).val = u := congrArg Subtype.val hc
  have hd' : (e d).val = v := congrArg Subtype.val hd
  have hxy' : Bare G (e a).val (e b).val := by simpa only [ha', hb'] using hxy
  have huv' : Bare G (e c).val (e d).val := by simpa only [hc', hd'] using huv
  have hUniq := eleven_six_ten_atlas_unwitnessed_unique i hGood hAtlasEdges a b c d
    (hInternal hxy') (hInternal huv')
  rcases hUniq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all [Finset.pair_comm]


open Classical in
/-- The ten-edge six-residue rows of the effective-at-most-73 catalogue
are impossible in the ambient graph. -/
theorem eleven_anchor_six_ten_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 10) : False := by
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  dsimp only at hProfile
  rw [hR, hE] at hProfile
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 10, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  have hc0 : c 0 = 0 := by omega
  have hcBase : 48 ≤ 3 * c 2 + 6 * c 3 := by omega
  have hPositive : ∀ a ∈ I, 1 ≤ (privateGroup (G := G) I a).card := by
    intro a ha
    have hSizeEq := eleven_anchor_private_size_eq hNo14 hI hSize ha
    by_contra! h
    have hp : elevenAnchorPrivateSize G I a = 0 := Fin.ext (by omega)
    have hmem : a ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 0) := mem_filter.mpr ⟨ha, hp⟩
    have hpos : 0 < (I.filter fun x => elevenAnchorPrivateSize G I x = 0).card := card_pos.mpr ⟨a, hmem⟩
    change 0 < c 0 at hpos
    omega
  have hWeights := eleven_anchor_sum_private_weights hNo14 hI hSize
    (fun p => if p = 2 then 3 else if p = 3 then 6 else 0)
  have hBase : 48 ≤ ∑ a ∈ I, (if (privateGroup (G := G) I a).card = 2 then 3
      else if (privateGroup (G := G) I a).card = 3 then 6 else 0) := by
    norm_num at hWeights
    change (∑ a ∈ I, (if (privateGroup (G := G) I a).card = 2 then 3
      else if (privateGroup (G := G) I a).card = 3 then 6 else 0)) = 3 * c 2 + 6 * c 3 at hWeights
    omega
  exact eleven_six_ten_impossible_of_one_bare_edge hG hNo14 hI hLocal hSize hR hE
    hPositive hBase (eleven_six_ten_residue_bare_unique hG hNo14 hI hSize hR hE)

end Erdos151.Order67
