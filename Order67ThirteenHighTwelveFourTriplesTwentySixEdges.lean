import Order67ThirteenHighTwelveFourTriplesCrossMatchingTransversal
import Order67TenAnchorResidueBudget

/-! A 26-edge exterior covered by four triangles has a missing cross pair. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

theorem four_triples_twenty_six_edges_independent_four
    (Y : Finset (Fin 17)) (hY : Y.card = 12)
    (R : Fin 4 → Finset (Fin 17)) (hCard : ∀ i, (R i).card = 3)
    (hDis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hClique : ∀ i, B.IsClique (R i : Set (Fin 17)))
    (hCover : univ.biUnion R = Y)
    (hCross : ∀ i j, i ≠ j → ∀ v ∈ R i, ((R j).filter (B.Adj v)).card ≤ 1)
    (hEdges : (B.induce (Y : Set (Fin 17))).edgeFinset.card = 26) :
    ∃ T : Finset (Fin 17), T.card = 4 ∧ B.IsIndepSet T ∧ T ⊆ Y := by
  have hLow : ∃ y ∈ Y, (Y.filter (B.Adj y)).card ≤ 4 := by
    by_contra hNo
    have hEach (y : Fin 17) (hy : y ∈ Y) : 5 ≤ (Y.filter (B.Adj y)).card := by
      by_contra hn
      exact hNo ⟨y,hy,by omega⟩
    have hs := sum_le_sum hEach
    have hFive : (∑ _y ∈ Y, (5 : Nat)) = 60 := by simp [hY]
    rw [hFive,residue_internal_degree_sum B Y,hEdges] at hs
    omega
  obtain ⟨y,hy,hLowY⟩ := hLow
  have hyCover : y ∈ univ.biUnion R := hCover.symm ▸ hy
  obtain ⟨i,_,hyi⟩ := mem_biUnion.mp hyCover
  have hOwn : (R i).filter (B.Adj y) = (R i).erase y := by
    ext z
    simp only [mem_filter,mem_erase]
    constructor
    · intro hz
      exact ⟨hz.2.ne.symm,hz.1⟩
    · intro hz
      exact ⟨hz.2,hClique i hyi hz.2 hz.1.symm⟩
  have hOwn2 : ((R i).filter (B.Adj y)).card = 2 := by
    rw [hOwn,card_erase_of_mem hyi,hCard i]
  let F (j : Fin 4) := (R j).filter (B.Adj y)
  have hFdis : ∀ p ∈ (univ : Finset (Fin 4)), ∀ q ∈ univ, p ≠ q → Disjoint (F p) (F q) := by
    intro p _ q _ hpq
    exact (hDis p q hpq).mono (filter_subset _ _) (filter_subset _ _)
  have hYfilter : Y.filter (B.Adj y) = univ.biUnion F := by
    ext z
    rw [← hCover]
    simp only [mem_filter,mem_biUnion,mem_univ,true_and,F]
    constructor
    · rintro ⟨⟨j,hj⟩,hzAdj⟩
      exact ⟨j,hj,hzAdj⟩
    · rintro ⟨j,hj,hzAdj⟩
      exact ⟨⟨j,hj⟩,hzAdj⟩
  have hCount : (Y.filter (B.Adj y)).card = ∑ j : Fin 4, (F j).card := by
    rw [hYfilter,card_biUnion hFdis]
  have hMissing : ∃ p q, p ≠ q ∧ ∃ a ∈ R p, ∀ b ∈ R q, ¬ B.Adj a b := by
    by_contra hNo
    have hOther (j : Fin 4) (hj : j ∈ (univ : Finset (Fin 4)).erase i) : 1 ≤ (F j).card := by
      by_contra hn
      apply hNo
      refine ⟨i,j,(mem_erase.mp hj).1.symm,y,hyi,?_⟩
      intro b hb hyb
      have hp : 0 < (F j).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hyb⟩⟩
      omega
    have hOtherSum : 3 ≤ ∑ j ∈ (univ : Finset (Fin 4)).erase i, (F j).card := by
      have hh := sum_le_sum hOther
      have hc : ((univ : Finset (Fin 4)).erase i).card = 3 := by simp
      simpa [hc] using hh
    have hSplit := sum_erase_add (univ : Finset (Fin 4)) (fun j => (F j).card) (mem_univ i)
    have hi : (F i).card = 2 := hOwn2
    omega
  obtain ⟨T,hTcard,hTind,hTsub⟩ :=
    four_triples_cross_matching_missing_pair_transversal R hCard hDis hCross hMissing
  exact ⟨T,hTcard,hTind,hCover ▸ hTsub⟩

#print axioms four_triples_twenty_six_edges_independent_four
end Erdos151.Order67.AfterIsolation
