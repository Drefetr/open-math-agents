import Order67ThirteenHighElevenActualLowIncidence

/-! Finite high-side conditions and signed budgets for the actual grade-nine probes. -/
namespace Erdos151.Order67.RankElevenLowIncidence
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

abbrev Vertex := Fin 67
abbrev Vertices := Finset Vertex

noncomputable def need (G : SimpleGraph Vertex) (i : Vertex) (S : Vertices) (n : ℕ) :=
  18 - n - bareContacts G S i

noncomputable def omitted (H S : Vertices) (i : Vertex) := (H \ S).erase i

noncomputable def spent (G : SimpleGraph Vertex) (H Y S : Vertices) (i : Vertex) (n : ℕ) : ℕ :=
  (S \ Y).card + (6*n-47) + (bareContacts G S i + need G i S n - 2) +
    ∑ j ∈ omitted H S i, (bareContacts G S j - 2)

def Feasible (G : SimpleGraph Vertex) (H Y : Vertices) (i : Vertex) (S : Vertices) (n : ℕ) : Prop :=
  S ⊆ H ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b) ∧ i ∉ S ∧ S.card ≤ n ∧
  (n = 9 ∨ n = 10 ∨ n = 11) ∧ bareContacts G H i ≤ bareContacts G S i + (n-9) ∧
  S.card ≤ bareContacts G S i + 2*(n-9) ∧ spent G H Y S i n ≤ 4*S.card

theorem actual_grade_nine_certificate_row {G : SimpleGraph Vertex} {H : Vertices}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    {i : Vertex} (hi : bareDegree G i = 9) :
    let Y := H.filter (fun z => bareDegree G z = 9)
    ∃ e : Endpoint G H (bareRow G i),
      let S := e.J ∩ H
      let R := retained G H e.J i
      Feasible G H Y i S e.J.card ∧ need G i S e.J.card ≤ R.card ∧
      (∑ j ∈ omitted H S i, (bareContacts G R j - (2-bareContacts G S j))) ≤
        4*S.card - spent G H Y S i e.J.card := by
  intro Y
  obtain ⟨e,hOrd,hF,hOut,hLost,hGrow,hKeep,hBudget⟩ := actual_grade_nine_probe ctx ha hi
  refine ⟨e,?_⟩
  intro S R
  have hUS : omitted H S i = (H \ e.J).erase i := by
    ext z
    simp only [omitted,S,mem_erase,mem_sdiff,mem_inter]
    tauto
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ S, bareDegree G z at hRaw
  have hGrades := sum_le_sum (s := S) (fun z hz => show
    bareDegree G z + (if z ∉ Y then 1 else 0) ≤ 9 from by
      have hzH := (mem_inter.mp hz).2
      have hc := hCap z hzH
      by_cases h9 : bareDegree G z = 9
      · have hY : z ∈ Y := mem_filter.mpr ⟨hzH,h9⟩
        simp [hY,h9]
      · have hY : z ∉ Y := fun h => h9 (mem_filter.mp h).2
        simp [hY]; omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hGrades
  have hDiff : S.filter (fun z => z ∉ Y) = S \ Y := by ext; simp
  rw [hDiff] at hGrades
  have hCols := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hCols
  have hSize := e.bare_row_bounds.1
  rw [hi] at hSize
  change bareContacts G H i ≤ bareContacts G S i + e.steps at hLost
  change S.card ≤ bareContacts G S i + 2*e.steps at hGrow
  have hPaid : spent G H Y S i e.J.card +
      (∑ j ∈ omitted H S i, (bareContacts G R j - (2-bareContacts G S j))) ≤ 4*S.card := by
    unfold spent
    rw [hUS]
    change e.floor + (bareContacts G S i + need G i S e.J.card - 2) +
      (∑ j ∈ (H \ e.J).erase i, (bareContacts G S j-2)) +
      (∑ j ∈ (H \ e.J).erase i, (bareContacts G R j-(2-bareContacts G S j))) ≤ e.raw at hBudget
    rcases hOrd with hn|hn|hn <;> omega
  refine ⟨⟨inter_subset_right,?_,fun hx => hOut (mem_inter.mp hx).1,card_le_card inter_subset_left,
    hOrd,by omega,by omega,by omega⟩,hKeep,by omega⟩
  intro a ha b hb hab
  exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab.1.ne hab.1

#print axioms actual_grade_nine_certificate_row
end Erdos151.Order67.RankElevenLowIncidence
