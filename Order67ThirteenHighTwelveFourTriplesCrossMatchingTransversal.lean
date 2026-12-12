import Order67Reduction

/-! Four triples with cross matchings and one missing cross neighbour have an independent transversal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

theorem triple_avoids_two_vertices (C : Finset (Fin 17)) (hC : C.card = 3)
    (a b : Fin 17) (ha : (C.filter (B.Adj a)).card ≤ 1)
    (hb : (C.filter (B.Adj b)).card ≤ 1) :
    ∃ c ∈ C, ¬ B.Adj a c ∧ ¬ B.Adj b c := by
  by_contra hNo
  let A := C.filter (B.Adj a)
  let E := C.filter (B.Adj b)
  change A.card ≤ 1 at ha
  change E.card ≤ 1 at hb
  have hSub : C ⊆ A ∪ E := by
    intro c hc
    by_cases hac : B.Adj a c
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hac⟩)
    · by_cases hbc : B.Adj b c
      · exact mem_union_right _ (mem_filter.mpr ⟨hc,hbc⟩)
      · exact (hNo ⟨c,hc,hac,hbc⟩).elim
  have hh := card_le_card hSub
  have hu := card_union_le A E
  omega

theorem four_triples_cross_matching_missing_pair_transversal
    (R : Fin 4 → Finset (Fin 17)) (hCard : ∀ i, (R i).card = 3)
    (hDis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hCross : ∀ i j, i ≠ j → ∀ v ∈ R i, ((R j).filter (B.Adj v)).card ≤ 1)
    (hMissing : ∃ i j, i ≠ j ∧ ∃ a ∈ R i, ∀ b ∈ R j, ¬ B.Adj a b) :
    ∃ T : Finset (Fin 17), T.card = 4 ∧ B.IsIndepSet T ∧ T ⊆ univ.biUnion R := by
  obtain ⟨i,j,hij,a,ha,hMiss⟩ := hMissing
  have hOther : ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  obtain ⟨k,l,hki,hkj,hli,hlj,hkl⟩ := hOther
  obtain ⟨c,hc,hac,_⟩ := triple_avoids_two_vertices (R k) (hCard k) a a
    (hCross i k hki.symm a ha) (hCross i k hki.symm a ha)
  obtain ⟨d,hd,had,hcd⟩ := triple_avoids_two_vertices (R l) (hCard l) a c
    (hCross i l hli.symm a ha) (hCross k l hkl c hc)
  obtain ⟨b,hb,hcb,hdb⟩ := triple_avoids_two_vertices (R j) (hCard j) c d
    (hCross k j hkj c hc) (hCross l j hlj d hd)
  have hab : ¬ B.Adj a b := hMiss b hb
  have hba : ¬ B.Adj b a := fun hh => hab hh.symm
  have hca : ¬ B.Adj c a := fun hh => hac hh.symm
  have hda : ¬ B.Adj d a := fun hh => had hh.symm
  have hdc : ¬ B.Adj d c := fun hh => hcd hh.symm
  have hbc : ¬ B.Adj b c := fun hh => hcb hh.symm
  have hbd : ¬ B.Adj b d := fun hh => hdb hh.symm
  have hNe {p q : Fin 4} (hpq : p ≠ q) {u v : Fin 17} (hu : u ∈ R p) (hv : v ∈ R q) : u ≠ v := by
    intro huv
    subst v
    exact (Finset.disjoint_left.mp (hDis p q hpq) hu) hv
  have habNe := hNe hij ha hb
  have hacNe := hNe hki.symm ha hc
  have hadNe := hNe hli.symm ha hd
  have hbcNe := hNe hkj.symm hb hc
  have hbdNe := hNe hlj.symm hb hd
  have hcdNe := hNe hkl hc hd
  let T : Finset (Fin 17) := {a,b,c,d}
  have hTcard : T.card = 4 := by simp [T,habNe,hacNe,hadNe,hbcNe,hbdNe,hcdNe]
  have hTind : B.IsIndepSet T := by
    intro p hp q hq hpq hpqAdj
    change p ∈ T at hp
    change q ∈ T at hq
    simp only [T,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> aesop
  have hTsub : T ⊆ univ.biUnion R := by
    intro x hx
    simp only [T,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_biUnion.mpr ⟨i,mem_univ _,ha⟩
    · exact mem_biUnion.mpr ⟨j,mem_univ _,hb⟩
    · exact mem_biUnion.mpr ⟨k,mem_univ _,hc⟩
    · exact mem_biUnion.mpr ⟨l,mem_univ _,hd⟩
  exact ⟨T,hTcard,hTind,hTsub⟩

#print axioms triple_avoids_two_vertices
#print axioms four_triples_cross_matching_missing_pair_transversal
end Erdos151.Order67.AfterIsolation
