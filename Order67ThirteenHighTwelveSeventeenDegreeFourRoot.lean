import Order67ThirteenHighTwelveSeventeenReservoirModel
import Order67FourFiveRootWidthDensity

/-! Exact edge and degree counts at a degree-four vertex in a seventeen-vertex reservoir. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical

noncomputable def degreeFour (B : SimpleGraph (Fin 17)) : Finset (Fin 17) := univ.filter (fun z => B.degree z = 4)

theorem local_degree_sum {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B) (N : Finset (Fin 17)) :
    (∑ z ∈ N, B.degree z) + (N.filter (fun z => B.degree z = 4)).card = 5*N.card := by
  classical
  have he (z : Fin 17) : B.degree z + (if B.degree z = 4 then 1 else 0) = 5 := by
    rcases h.degree_four_or_five z with hh | hh <;> simp [hh]
  have hs := sum_congr (s₁ := N) rfl (fun z _ => he z)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hs
  omega

theorem degree_four_count {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B) :
    2*B.edgeFinset.card + (degreeFour B).card = 85 := by
  have hh := h.local_degree_sum univ
  rw [B.sum_degrees_eq_twice_card_edges,card_univ,Fintype.card_fin] at hh
  exact hh

theorem four_root_edge_ledger {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B) {v : Fin 17} (hv : B.degree v = 4) :
    let N := B.neighborFinset v
    let A := Bᶜ.neighborFinset v
    A.card = 12 ∧ 26 ≤ (B.induce (A : Set (Fin 17))).edgeFinset.card ∧
    B.edgeFinset.card + (B.induce (N : Set (Fin 17))).edgeFinset.card +
      (N.filter (fun z => B.degree z = 4)).card = 20 + (B.induce (A : Set (Fin 17))).edgeFinset.card ∧
    (N.filter (fun z => B.degree z = 4)).card + 1 ≤ (degreeFour B).card := by
  classical
  intro N A
  have hn : N.card = 4 := (B.card_neighborFinset_eq_degree v).trans hv
  have ha : A.card = 12 := by
    change (Bᶜ.neighborFinset v).card = 12
    rw [Bᶜ.card_neighborFinset_eq_degree,B.degree_compl,Fintype.card_fin,hv]
  have hd := four_five_root_nonneighbor_edge_floor_of h.fourFree h.fiveFree v ha
    (bound := 26) (fun _ _ => residual_twelve_edges_ge_26)
  have hSum := sum_congr (s₁ := N) rfl fun x hx =>
    residual_root_neighbor_degree B v x ((B.mem_neighborFinset _ _).mp hx)
  change (∑ x ∈ N, B.degree x) = ∑ x ∈ N, (1+(N.filter (B.Adj x)).card+(A.filter (B.Adj x)).card) at hSum
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,residue_internal_degree_sum] at hSum
  have hEd := residual_root_edge_partition B v
  change B.edgeFinset.card = B.degree v + (B.induce (N : Set (Fin 17))).edgeFinset.card +
    (B.induce (A : Set (Fin 17))).edgeFinset.card + ∑ x ∈ N, (A.filter (B.Adj x)).card at hEd
  have hLoc := h.local_degree_sum N
  have hvL : v ∈ degreeFour B := mem_filter.mpr ⟨mem_univ _,hv⟩
  have hSub : N.filter (fun z => B.degree z = 4) ⊆ (degreeFour B).erase v := by
    intro z hz
    obtain ⟨hzN,hz4⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨((B.mem_neighborFinset _ _).mp hzN).ne.symm,mem_filter.mpr ⟨mem_univ _,hz4⟩⟩
  have hL := card_le_card hSub
  rw [card_erase_of_mem hvL] at hL
  have hPos := card_pos.mpr ⟨v,hvL⟩
  exact ⟨ha,hd,by omega,by omega⟩

private theorem four_atlas_bounds : ∀ i : Fin 7,
    let F := atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])
    F.edgeFinset.card ≤ 4 ∧ (3 ≤ F.edgeFinset.card → ∀ j : Fin 4, ∃ k : Fin 4, F.Adj j k) ∧
    (4 ≤ F.edgeFinset.card → ∀ j : Fin 4, F.degree j = 2) := by decide +kernel

theorem degree_four_has_no_bare_edges {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B) {v : Fin 17} (hv : B.degree v = 4) :
    ∀ y, ¬ Bare B v y := by
  classical
  obtain ⟨hA,hFloor,hLedger,hOther⟩ := h.four_root_edge_ledger hv
  obtain ⟨i,f,w,hN,hInside,_,hAdj,_⟩ := four_five_root_width_labeled_atlas h.fourFree h.fiveFree v hv
    (fun x => by rcases h.degree_four_or_five x with hx | hx <;> omega) hA hFloor
    (limit := 42) (by rcases h.edge_cases with he | he <;> omega) atlasLevel4Rows atlasEightCover4
  have hCount := h.degree_four_count
  have hAtLeast : 3 ≤ (atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])).edgeFinset.card := by
    rcases h.edge_cases with he | he <;> omega
  intro y hBare
  have hyN : y ∈ univ.map f := by rw [hN]; exact (B.mem_neighborFinset v y).mpr hBare.1
  obtain ⟨j,_,rfl⟩ := mem_map.mp hyN
  obtain ⟨k,hjk⟩ := (four_atlas_bounds i).2.1 hAtLeast j
  have hkN : f k ∈ B.neighborFinset v := hN ▸ mem_map.mpr ⟨k,mem_univ _,rfl⟩
  exact hBare.2 ⟨f k,((B.mem_neighborFinset _ _).mp hkN).symm,((hAdj j k).mpr hjk).symm⟩

#print axioms local_degree_sum
#print axioms degree_four_count
#print axioms four_root_edge_ledger
#print axioms degree_four_has_no_bare_edges

private theorem four_edges_only_ring : ∀ i : Fin 7,
    4 ≤ (atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])).edgeFinset.card → i = 5 := by
  decide +kernel

theorem forty_two_degree_four_ring {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v : Fin 17} (hv : B.degree v = 4) :
    let N := B.neighborFinset v
    let A := Bᶜ.neighborFinset v
    A.card = 12 ∧ (B.induce (A : Set (Fin 17))).edgeFinset.card = 26 ∧
    (∑ x ∈ N, (A.filter (B.Adj x)).card) = 8 ∧
    ∃ f : Fin 4 ↪ Fin 17, univ.map f = N ∧ ∀ j k, B.Adj (f j) (f k) ↔
      (atlasGraphOfRows (n := 4) #[6,9,9,6]).Adj j k := by
  intro N A
  obtain ⟨hA,hFloor,hLedger,hOther⟩ := h.four_root_edge_ledger hv
  obtain ⟨i,f,_,hf,hInside,_,hAdj,_⟩ := four_five_root_width_labeled_atlas h.fourFree h.fiveFree v hv
    (fun x => by rcases h.degree_four_or_five x with hx | hx <;> omega) hA hFloor
    (limit := 42) he.le atlasLevel4Rows atlasEightCover4
  have hCount := h.degree_four_count
  have hUpper := (four_atlas_bounds i).1
  have hLower : 4 ≤ (atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])).edgeFinset.card := by omega
  have hSplit := residual_root_edge_partition B v
  change B.edgeFinset.card = B.degree v + (B.induce (N : Set (Fin 17))).edgeFinset.card +
    (B.induce (A : Set (Fin 17))).edgeFinset.card + ∑ x ∈ N, (A.filter (B.Adj x)).card at hSplit
  change (B.induce (N : Set (Fin 17))).edgeFinset.card = _ at hInside
  change 26 ≤ (B.induce (A : Set (Fin 17))).edgeFinset.card at hFloor
  change B.edgeFinset.card + (B.induce (N : Set (Fin 17))).edgeFinset.card + _ =
    20 + (B.induce (A : Set (Fin 17))).edgeFinset.card at hLedger
  refine ⟨hA,by omega,by omega,f,hf,?_⟩
  have hi := four_edges_only_ring i hLower
  subst i
  exact hAdj

#print axioms forty_two_degree_four_ring
end Erdos151.Order67.SafeFiveSeventeen
