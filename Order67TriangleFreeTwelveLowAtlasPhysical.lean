import Order67ResidualRootAtlasLabels
import Order67ResidualDensity
import Order67ResidualRootGraph
import Order67ResidualRootColumnDegrees
import Order67RootedCutPairPhysical

/-! A sparse triangle-free order-twelve graph has a degree-three root. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Every vertex has at least three neighbors: nine misses would contain an independent four. -/
theorem triangle_free_twelve_degree_ge_three
    {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (v : Fin 12) :
    3 ≤ G.degree v := by
  let W := Gᶜ.neighborFinset v
  have hW : W.card ≤ 8 := by
    by_contra! hw
    obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
    let f₀ : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
    let f : Fin 9 ↪ Fin 12 := f₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let J := G.comap f
    have hTri : J.CliqueFree 3 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
    have hFree : Jᶜ.CliqueFree 4 := by
      intro T hT
      have hm : Gᶜ.IsNClique 4 (T.map f) := by
        have heq : Jᶜ = Gᶜ.comap f := by
          ext a b
          simp [J, SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.eq_iff]
        have ht : (Gᶜ.comap f).IsNClique 4 T := heq ▸ hT
        exact ht.map.mono (map_comap_le f Gᶜ)
      apply hGc _ (hm.insert (a := v) ?_)
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      have hmem : f i ∈ W := hSW (f₀.symm i).property
      exact (Gᶜ.mem_neighborFinset _ _).mp hmem
    exact ramseyThreeFourOnNine J hTri hFree
  change (Gᶜ.neighborFinset v).card ≤ 8 at hW
  rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin] at hW
  omega

open Classical in
/-- At most twenty-one edges forces a degree-three vertex. -/
theorem triangle_free_twelve_sparse_root
    {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (hE : G.edgeFinset.card ≤ 21) :
    ∃ v, G.degree v = 3 ∧ ∀ x, 3 ≤ G.degree x := by
  have hMin (x : Fin 12) := triangle_free_twelve_degree_ge_three hG hGc x
  by_contra! hNone
  have hSum := sum_le_sum (s := (univ : Finset (Fin 12))) (fun x _ => show 4 ≤ G.degree x by
    have := hMin x
    have hne : G.degree x ≠ 3 := by
      intro hx
      obtain ⟨y, hy⟩ := hNone x hx
      have := hMin y
      omega
    omega)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hSum
  omega


open Classical in
/-- The nonneighbors of a degree-three root are one of the checked (3,4) graphs. -/
theorem triangle_free_twelve_far_labels
    {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (v : Fin 12)
    (hv : G.degree v = 3) :
    ∃ i : Fin 410, i.val ∈ residualAtlasGood8 ∧
      ∃ e : Fin 8 ≃ Gᶜ.neighborFinset v,
      ∀ a b, G.Adj (e a).val (e b).val ↔
        (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])).Adj a b := by
  let W := Gᶜ.neighborFinset v
  have hw : W.card = 8 := by
    change (Gᶜ.neighborFinset v).card = 8
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  let f₀ : Fin 8 ≃ W := (Fintype.equivFinOfCardEq (by simpa using hw)).symm
  let f : Fin 8 ↪ Fin 12 := f₀.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hTri : AtlasTriangleFree B := by
    intro a b c hab hbc hca
    apply hG _ (is3Clique_iff.mpr ⟨f a, f b, f c, hab, G.adj_symm hca, hbc, rfl⟩)
  have hFree : Bᶜ.CliqueFree 4 := by
    intro T hT
    have hm : Gᶜ.IsNClique 4 (T.map f) := by
      have heq : Bᶜ = Gᶜ.comap f := by
        ext a b
        simp [B, SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.eq_iff]
      exact (heq ▸ hT).map.mono (map_comap_le f Gᶜ)
    apply hGc _ (hm.insert (a := v) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (Gᶜ.mem_neighborFinset _ _).mp (f₀ i).property
  obtain ⟨i, hi, ⟨iso⟩⟩ := residual_atlas_cover_8 B hTri hFree
  exact ⟨i, hi, iso.symm.toEquiv.trans f₀, fun a b => iso.symm.map_rel_iff⟩


open Classical in
/-- Triangle-free neighborhoods are independent, so their size is at most four. -/
theorem triangle_free_twelve_degree_le_four
    {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (v : Fin 12) :
    G.degree v ≤ 4 := by
  by_contra! h
  obtain ⟨S, hS, hCard⟩ := exists_subset_card_eq
    (show 5 ≤ (G.neighborFinset v).card by rw [G.card_neighborFinset_eq_degree]; omega)
  have hInd : G.IsIndepSet (S : Set (Fin 12)) :=
    by
    intro x hx y hy hxy
    exact G.isIndepSet_neighborSet_of_triangleFree hG v
      ((G.mem_neighborFinset v x).mp (hS hx)) ((G.mem_neighborFinset v y).mp (hS hy)) hxy
  apply hGc S
  refine ⟨?_, hCard⟩
  intro x hx y hy hxy
  exact (G.compl_adj x y).mpr ⟨hxy, hInd hx hy hxy⟩

/-- Complement coding needed by the shared rooted-graph reconstruction. -/
def triangleFreeTwelveOutside (i : Fin 410) : Array Nat :=
  if i.val = 211 then #[242,205,170,86,105,149,27,39]
  else if i.val = 215 then #[240,204,170,86,105,149,27,39]
  else #[236,220,179,115,46,29,139,71]

theorem triangle_free_twelve_outside_complement (i : Fin 410)
    (hi : i.val ∈ residualAtlasGood8) (a b : Fin 8) :
    (atlasGraphOfRows (triangleFreeTwelveOutside i))ᶜ.Adj a b ↔
    (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])).Adj a b := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h
  · have heq : i = ⟨211, by decide⟩ := Fin.ext h
    subst i
    have ht : ∀ a b : Fin 8,
      (atlasGraphOfRows (triangleFreeTwelveOutside ⟨211, by decide⟩))ᶜ.Adj a b ↔
      (atlasGraphOfRows (atlasLevel8Rows[211]?.getD #[])).Adj a b := by decide +kernel
    exact ht a b
  · have heq : i = ⟨215, by decide⟩ := Fin.ext h
    subst i
    have ht : ∀ a b : Fin 8,
      (atlasGraphOfRows (triangleFreeTwelveOutside ⟨215, by decide⟩))ᶜ.Adj a b ↔
      (atlasGraphOfRows (atlasLevel8Rows[215]?.getD #[])).Adj a b := by decide +kernel
    exact ht a b
  · have heq : i = ⟨243, by decide⟩ := Fin.ext h
    subst i
    have ht : ∀ a b : Fin 8,
      (atlasGraphOfRows (triangleFreeTwelveOutside ⟨243, by decide⟩))ᶜ.Adj a b ↔
      (atlasGraphOfRows (atlasLevel8Rows[243]?.getD #[])).Adj a b := by decide +kernel
    exact ht a b


private def triangleFreeTwelveEmbedding {k : Nat} {P : Finset (Fin 12)}
    (e : Fin k ≃ P) : Fin k ↪ Fin 12 :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem triangleFreeTwelveEmbedding_map {k : Nat} {P : Finset (Fin 12)}
    (e : Fin k ≃ P) : univ.map (triangleFreeTwelveEmbedding e) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

/-- Callback for a finite rooted-cut catalogue. The reconstructed graph uses
complement-coded far rows and an empty near graph. -/
def TriangleFreeTwelveLowCutsCovered (catalogue : List (SimpleGraph (Fin 12))) : Prop :=
  ∀ (i : Fin 410), i.val ∈ residualAtlasGood8 → ∀ masks : Nat → Nat,
    let H := residualRootGraph 8 3 (triangleFreeTwelveOutside i) #[0,0,0] masks
    (∀ j : Fin 3, masks j.val < 2^8) →
    (∀ z : Fin 8, 3 ≤ residualRootColumnDegree 8 3 (triangleFreeTwelveOutside i) masks z.val ∧
      residualRootColumnDegree 8 3 (triangleFreeTwelveOutside i) masks z.val ≤ 4) →
    (∀ j : Fin 3, 2 ≤ residualRootMaskCard 8 (masks j.val) ∧
      residualRootMaskCard 8 (masks j.val) ≤ 3) →
    ((List.range 3).map fun j => residualRootMaskCard 8 (masks j)).sum ≤
      21 - 3 - (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card →
    H.CliqueFree 3 → Hᶜ.CliqueFree 5 →
    (∀ x, 3 ≤ H.degree x ∧ H.degree x ≤ 4) →
    ∃ B ∈ catalogue, Nonempty (H ≃g B)

open Classical in
/-- Physical coverage from a finite rooted-cut callback. -/
theorem triangle_free_twelve_low_atlas_of_checked_cuts
    {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (hE : G.edgeFinset.card ≤ 21)
    {catalogue : List (SimpleGraph (Fin 12))}
    (hChecked : TriangleFreeTwelveLowCutsCovered catalogue) :
    ∃ B ∈ catalogue, Nonempty (G ≃g B) := by
  obtain ⟨v, hv, hMin⟩ := triangle_free_twelve_sparse_root hG hGc hE
  obtain ⟨i, hi, eS₀, hSide⟩ := triangle_free_twelve_far_labels hG hGc v hv
  have hNcard : (G.neighborFinset v).card = 3 := by rw [G.card_neighborFinset_eq_degree, hv]
  let eN₀ : Fin 3 ≃ G.neighborFinset v :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hNcard)).symm
  let eS := triangleFreeTwelveEmbedding eS₀
  let eN := triangleFreeTwelveEmbedding eN₀
  have hS : univ.map eS = Gᶜ.neighborFinset v := triangleFreeTwelveEmbedding_map eS₀
  have hN : univ.map eN = G.neighborFinset v := triangleFreeTwelveEmbedding_map eN₀
  have hOut (a b : Fin 8) : G.Adj (eS a) (eS b) ↔
      (atlasGraphOfRows (triangleFreeTwelveOutside i))ᶜ.Adj a b :=
    (hSide a b).trans (triangle_free_twelve_outside_complement i hi a b).symm
  have hIn (a b : Fin 3) : G.Adj (eN a) (eN b) ↔
      (atlasGraphOfRows #[0,0,0]).Adj a b := by
    have ha : G.Adj v (eN a) := (G.mem_neighborFinset v _).mp (eN₀ a).property
    have hb : G.Adj v (eN b) := (G.mem_neighborFinset v _).mp (eN₀ b).property
    have hn : ¬ G.Adj (eN a) (eN b) := by
      by_cases hab : a = b
      · subst b
        exact fun he => he.ne rfl
      · exact G.isIndepSet_neighborSet_of_triangleFree hG v ha hb (eN.injective.ne hab)
    have he : ¬ (atlasGraphOfRows (n := 3) #[0,0,0]).Adj a b := by
      fin_cases a <;> fin_cases b <;> decide
    exact iff_of_false hn he
  let masks := rootedCutPhysicalMasks G eS eN
  let H := residualRootGraph 8 3 (triangleFreeTwelveOutside i) #[0,0,0] masks
  let iso : H ≃g G := residual_root_graph_iso G v (triangleFreeTwelveOutside i) #[0,0,0]
    eS eN hS hN hOut hIn
  have hBound (j : Fin 3) : masks j.val < 2^8 := rootMaskCode_bound _
  have hColumn (z : Fin 8) : 3 ≤ residualRootColumnDegree 8 3 (triangleFreeTwelveOutside i) masks z.val ∧
      residualRootColumnDegree 8 3 (triangleFreeTwelveOutside i) masks z.val ≤ 4 := by
    have heq : masks = (fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)) := by
      funext k
      rfl
    rw [heq, ← residual_root_labeled_column_degree v (triangleFreeTwelveOutside i) eS eN hS hN hOut z]
    exact ⟨hMin _, triangle_free_twelve_degree_le_four hG hGc _⟩
  have hWidth (j : Fin 3) : 2 ≤ residualRootMaskCard 8 (masks j.val) ∧
      residualRootMaskCard 8 (masks j.val) ≤ 3 := by
    have hD := residual_root_labeled_degree_split v #[0,0,0] eS eN hS hN hIn j
    have hUp := triangle_free_twelve_degree_le_four hG hGc (eN j)
    have hLo := hMin (eN j)
    change 2 ≤ residualRootMaskCard 8 (rootMaskCode (residualRootLabeledSelection G eS eN j.val)) ∧
      residualRootMaskCard 8 (rootMaskCode (residualRootLabeledSelection G eS eN j.val)) ≤ 3
    simp only [residual_root_mask_code_card]
    have hZero : residualRootNeighborDegree 3 #[0,0,0] j.val = 0 := by fin_cases j <;> decide
    rw [hZero] at hD
    omega
  have hBudget : ((List.range 3).map fun j => residualRootMaskCard 8 (masks j)).sum ≤
      21 - 3 - (atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])).edgeFinset.card := by
    have hSedge := (residual_root_side_iso G _ eS hS (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])) hSide).card_edgeFinset_eq
    have hNedge := (residual_root_side_iso G _ eN hN (atlasGraphOfRows #[0,0,0]) hIn).card_edgeFinset_eq
    have hPart := residual_root_edge_partition G v
    dsimp only at hPart
    have hSum := residual_root_labeled_cross_sum v eS eN hS hN
    have hZero : (atlasGraphOfRows (n := 3) #[0,0,0]).edgeFinset.card = 0 := by decide +kernel
    simp only [masks, rootedCutPhysicalMasks, residual_root_mask_code_card]
    rw [hSum, hSedge]
    omega
  have hFree : H.CliqueFree 3 := hG.comap iso.toEmbedding.isContained
  have hAlpha : Hᶜ.CliqueFree 5 := hGc.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have hDegree (x : ResidualRootLabel 8 3) : 3 ≤ H.degree x ∧ H.degree x ≤ 4 := by
    have hd : H.degree x = G.degree (iso x) := by
      let neighbors : H.neighborSet x ≃ G.neighborSet (iso x) :=
        Equiv.subtypeEquiv iso.toEquiv (fun _ => iso.map_rel_iff.symm)
      rw [← H.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree, Fintype.card_congr neighbors]
    rw [hd]
    exact ⟨hMin _, triangle_free_twelve_degree_le_four hG hGc _⟩
  obtain ⟨B, hB, ⟨f⟩⟩ := hChecked i hi masks hBound hColumn hWidth hBudget hFree hAlpha hDegree
  exact ⟨B, hB, ⟨iso.symm.trans f⟩⟩

end Erdos151.Order67
