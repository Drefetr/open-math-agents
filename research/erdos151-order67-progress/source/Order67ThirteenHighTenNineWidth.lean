import Order67ThirteenHighTenNineThreeEndpoint

/-! Under a grade-nine ceiling, an independent nine needs two high vertices. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)}

theorem nine_grade_nine_width (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (cap : ∀ v, bareDegree G v≤9) (ji : G.IsIndepSet J) (js : J.card=9) :
    2≤(J∩H).card := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H:=H) ji
  have size := e.size
  have n := e.independent.card_le_indepNum.trans_eq ha
  have raw := c.raw_partition_bound e.J
  have hi := sum_le_sum (s:=e.J∩H) (fun v _ => cap v)
  rw [sum_const,smul_eq_mul] at hi
  have width := e.high_growth
  change (e.J∩H).card+((J∩H) \ e.J).card≤(J∩H).card+2*e.steps at width
  have part := card_sdiff_add_card_inter e.J H
  have eq := bareDegree_sum_eq_effective_add_excess e.independent
  change (∑ v∈e.J,bareDegree G v)=effective G e.J+∑ z∈univ \ e.J,(bareContacts G e.J z-2) at eq
  by_cases ten : e.J.card=10
  · have loc := ordinary_local_of_maximum_independent e.independent (ten.trans ha.symm)
    have : 63≤effective G e.J := effective_floor_at_local_ten c.fourFree c.no14 e.independent loc ten
    omega
  have nine : e.J.card=9 := by omega
  have : 52≤effective G e.J := effective_floor_at_local_nine c.fourFree c.no14 e.independent e.isLocal nine
  omega

#print axioms nine_grade_nine_width
end Erdos151.Order67.TenSlack
