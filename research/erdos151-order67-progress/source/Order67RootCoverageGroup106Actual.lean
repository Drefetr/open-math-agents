import Order67RootCoverageGroup106Ambient
import Order67RootCoverageGroup106AtLeastTwo
import Order67LabelledGlobalRaw

/-! Actual XII prices and the B-side hypotheses for topology 106. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade degreeSixLabel_neighbors)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected B regular)

theorem actual_global_price {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    globalPrice rows (highLabels emb K) (fun v => 7 - spokes v) ≤ 4 := by
  let L := degreeSixLabel outside rows spokes
  let S := highLabels emb K
  let T := univ \ S
  let adj := neighbors outside rows
  let crossing := fun j => (S ∩ adj j).card
  let E := ∑ j ∈ T, (crossing j - 2)
  let σ := ∑ j ∈ T, (2 - crossing j)
  let δ := ∑ i ∈ S, (7 - spokes i)
  let w := S.card
  obtain ⟨hI, hWidth, hRaw⟩ := degreeSix_global_cap_raw_budget h hInd hLocal hSize L.grade (fun _ => le_rfl)
  simp only [degreeSixLabel_neighbors] at hI hRaw
  change w ≤ 12 at hWidth
  change 84 + E ≤ 5 * (12 - w) + ∑ i ∈ S, L.grade i at hRaw
  have hSymm (i j : Vertex) : j ∈ adj i ↔ i ∈ adj j := by
    simp only [adj, neighbors, mem_filter, mem_univ, true_and]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  have hCount : T.card + w = 14 := by
    change (univ \ S).card + S.card = 14
    simpa using card_sdiff_add_card_inter (univ : Finset Vertex) S
  have hCut : (∑ i ∈ S, (adj i).card) + σ = 2 * T.card + E := by
    rw [zero_mark_global_high_cut adj S hSymm hI]
    change (∑ j ∈ T, crossing j) + (∑ j ∈ T, (2 - crossing j)) = 2 * T.card + ∑ j ∈ T, (crossing j - 2)
    rw [← sum_add_distrib, show 2 * T.card = ∑ _ ∈ T, (2 : Nat) by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by omega
  have hSpokes : (∑ i ∈ S, spokes i) + δ = 7 * w := by
    change (∑ i ∈ S, spokes i) + (∑ i ∈ S, (7 - spokes i)) = 7 * S.card
    rw [← sum_add_distrib, show 7 * S.card = ∑ _ ∈ S, (7 : Nat) by simp [Nat.mul_comm]]
    exact sum_congr rfl fun v _ => by have := bounds.zeroMark v; omega
  have hGrade : (∑ i ∈ S, L.grade i) = (∑ i ∈ S, (adj i).card) + ∑ i ∈ S, spokes i := by
    simp only [L, adj, degreeSixLabel_grade, sum_add_distrib]
  change δ + σ ≤ 4
  omega

structure GlobalSupport (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat) : Prop where
  degree : ∀ v, (neighbors outside rows v).card ≤ 5
  deficit : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v
  independentRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k
  independent : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j
  width : 6 ≤ S.card
  price : globalPrice rows S d ≤ 4
  omitRoot : rootVertex ∉ S
  outsideB : outsideSelected S ⊆ B
  twoRegular : 2 ≤ (outsideSelected S ∩ regular).card

theorem actual_global_support {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    GlobalSupport rows (highLabels emb K) (fun v => 7 - spokes v) := by
  let S := highLabels emb K
  let d := fun v => 7 - spokes v
  have hBudget : globalPrice rows S d ≤ 4 := actual_global_price h bounds hInd hLocal hSize
  have hDef (i : Vertex) : spokeDeficit (neighbors outside rows i).card ≤ d i :=
    Nat.sub_le_sub_left (bounds.spokes_le_cap outside i) _
  obtain ⟨hWidth, hI, _⟩ := global_projection h bounds hInd hLocal hSize
  have hRow := rows_independent h
  obtain ⟨hRoot, hU⟩ := global_support_B rows S d bounds.degree hDef hI hWidth hBudget
  exact ⟨bounds.degree, hDef, hRow, hI, hWidth, hBudget, hRoot, hU,
    global_support_two_regular rows S d bounds.degree hDef hRow hI hWidth hBudget⟩

end Erdos151.Order67.RootCoverageGroup106
