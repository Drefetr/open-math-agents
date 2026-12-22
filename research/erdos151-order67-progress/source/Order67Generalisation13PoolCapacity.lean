import Order67Generalisation13DefectAccounts

/-! The degree budget at the independent anchors of the individually addable pool. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem capacity_of_meeting_pool (G : Graph) (A R S C : Finset (Fin 67))
    (hRS : Disjoint R S) (hRC : Disjoint R C) (hSC : Disjoint S C)
    (hDeg : ∀ a ∈ A, G.degree a≤13) (hMeet : ∀ x ∈ C, ∃ a ∈ A, G.Adj a x) :
    (∑ a ∈ A,(R.filter (G.Adj a)).card)+(∑ a ∈ A,(S.filter (G.Adj a)).card)+C.card≤13*A.card := by
  classical
  have hEach (a : Fin 67) (ha : a∈A) :
      (R.filter (G.Adj a)).card + (S.filter (G.Adj a)).card + (C.filter (G.Adj a)).card ≤ 13 := by
    have h₁ : Disjoint (R.filter (G.Adj a)) (S.filter (G.Adj a)) :=
      hRS.mono (filter_subset _ _) (filter_subset _ _)
    have h₂ : Disjoint (R.filter (G.Adj a) ∪ S.filter (G.Adj a)) (C.filter (G.Adj a)) :=
      disjoint_union_left.mpr ⟨hRC.mono (filter_subset _ _) (filter_subset _ _),
        hSC.mono (filter_subset _ _) (filter_subset _ _)⟩
    rw [←card_union_of_disjoint h₁,←card_union_of_disjoint h₂]
    apply le_trans (card_le_card (t := G.neighborFinset a) ?_)
    · simpa using hDeg a ha
    · intro x hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h <;> exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have hCross : (∑ a ∈ A,(C.filter (G.Adj a)).card) = ∑ x ∈ C,(A.filter fun a => G.Adj a x).card := by
    simp only [card_filter]; exact sum_comm
  have hPay := sum_le_sum (s:=C) (f:=fun _ => 1) (g:=fun x => (A.filter fun a => G.Adj a x).card)
    (fun x hx => by
      obtain ⟨a,ha,hax⟩ := hMeet x hx
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hax⟩⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at hPay
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hCross] at hSum
  omega

theorem contact_deficit_partition (G : Graph) (v : Fin 67) (R C : Finset (Fin 67))
    (hC : ∀ x∈C, 1≤((G.neighborFinset v).filter fun y => Eligible G v y x).card)
    (hOther : ∀ x∈outside G v, x∉R → x∉C → 2≤((G.neighborFinset v).filter fun y => Eligible G v y x).card) :
    2*(outside G v).card ≤ contacts G v + 2*R.card + C.card := by
  classical
  let X := outside G v
  let f (x : Fin 67) := ((G.neighborFinset v).filter fun y => Eligible G v y x).card
  have point (x : Fin 67) (hx : x∈X) : 2≤f x+(if x∈R then 2 else 0)+(if x∈C then 1 else 0) := by
    by_cases hr : x∈R
    · simp only [if_pos hr]; omega
    · by_cases hc : x∈C
      · have h : 1≤f x := hC x hc
        simp [hr,hc]; omega
      · simpa [hr,hc] using hOther x hx hr hc
  have h := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter] at h
  simp only [sum_const,smul_eq_mul,mul_one] at h
  have r := card_le_card (show X.filter (· ∈ R) ⊆ R from fun _ hx => (mem_filter.mp hx).2)
  have c := card_le_card (show X.filter (· ∈ C) ⊆ C from fun _ hx => (mem_filter.mp hx).2)
  change 2*X.card≤(∑ x∈X,f x)+2*R.card+C.card
  omega

#print axioms capacity_of_meeting_pool
#print axioms contact_deficit_partition
end Erdos151.Order67.G13