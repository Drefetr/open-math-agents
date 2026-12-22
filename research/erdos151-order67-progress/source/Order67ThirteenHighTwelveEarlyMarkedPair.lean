import Order67ThirteenHighTwelveMarkedEndpointShape

/-! Exact high grades in the only early marked endpoint. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_early_marked_selected_pair
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hSize : e.J.card = 11) (hWidth : e.width = 5) (hK : e.markCount = 3)
    (hRaw : e.raw = 79) (hDef : e.deficit = 4) :
    ∃ a b, a ∈ e.J ∩ H ∧ b ∈ e.J ∩ H ∧ a ≠ b ∧
      spokes G H a ≠ 8 ∧ spokes G H b ≠ 8 ∧
      ((bareDegree G a = 12 ∧ spokes G H a = 4 ∧ bareDegree G b = 10 ∧ spokes G H b = 6) ∨
       (bareDegree G b = 12 ∧ spokes G H b = 4 ∧ bareDegree G a = 10 ∧ spokes G H a = 6) ∨
       (bareDegree G a = 11 ∧ spokes G H a = 5 ∧ bareDegree G b = 11 ∧ spokes G H b = 5)) := by
  let U := e.marks
  let S := e.J ∩ H
  let M := e.J ∩ U
  let T := S \ U
  let L := e.J \ H
  have hM : M ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hM3 : M.card = 3 := hK
  have hS5 : S.card = 5 := hWidth
  have hT2 : T.card = 2 := by
    have he : T = S \ M := by ext x; simp [T,M,S,and_assoc] <;> tauto
    rw [he,card_sdiff_of_subset hM,hS5,hM3]
  obtain ⟨a,b,hab,hTab⟩ := card_eq_two.mp hT2
  have haT : a ∈ T := hTab.symm ▸ (by simp)
  have hbT : b ∈ T := hTab.symm ▸ (by simp)
  have haS := (mem_sdiff.mp haT).1
  have hbS := (mem_sdiff.mp hbT).1
  have haU := (mem_sdiff.mp haT).2
  have hbU := (mem_sdiff.mp hbT).2
  have haH := (mem_inter.mp haS).2
  have hbH := (mem_inter.mp hbS).2
  have ha8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
  have hb8 : spokes G H b ≠ 8 := fun h => hbU (mem_filter.mpr ⟨hbH,h⟩)
  have hDefM : (∑ x ∈ M, (7 - spokes G H x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h8 := (mem_filter.mp (mem_inter.mp hx).2).2
    omega
  have hPartDef := sum_sdiff (f := fun x => 7 - spokes G H x) hM
  have hDefT : (∑ x ∈ T, (7 - spokes G H x)) = 4 := by
    have he : S \ M = T := by ext x; simp [T,M,S,and_assoc] <;> tauto
    rw [he,hDefM] at hPartDef
    change _ + 0 = e.deficit at hPartDef
    omega
  have hDefPair : (7 - spokes G H a) + (7 - spokes G H b) = 4 := by
    rw [hTab,sum_insert (by simp [hab]),sum_singleton] at hDefT
    exact hDefT
  have hLowCard : L.card = 6 := by
    have hh := card_sdiff_add_card_inter e.J H
    change L.card + S.card = e.J.card at hh
    omega
  have hLow : (∑ x ∈ L, bareDegree G x) ≤ 30 := by
    have hh := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul,hLowCard] at hh
    omega
  have hMarkedEach (x : Fin 67) (hx : x ∈ M) : bareDegree G x ≤ 9 := by
    have hxH := (mem_filter.mp (mem_inter.mp hx).2).1
    have hx8 := (mem_filter.mp (mem_inter.mp hx).2).2
    have ht := hGrade x hxH
    omega
  have hMarked : (∑ x ∈ M, bareDegree G x) ≤ 27 := by
    have hh := sum_le_sum hMarkedEach
    rw [sum_const,smul_eq_mul,hM3] at hh
    omega
  have hRawPart := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawPart
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRawPart
  have hHighPart := sum_sdiff (f := bareDegree G) hM
  have hTsum : (∑ x ∈ T, bareDegree G x) + (∑ x ∈ M, bareDegree G x) = ∑ x ∈ S, bareDegree G x := by
    have he : S \ M = T := by ext x; simp [T,M,S,and_assoc] <;> tauto
    simpa [he] using hHighPart
  have hGradePair : 22 ≤ bareDegree G a + bareDegree G b := by
    rw [hTab,sum_insert (by simp [hab]),sum_singleton] at hTsum
    omega
  have haCap := hGrade a haH
  have hbCap := hGrade b hbH
  have ha12 := (bare_degree_le_independence_number G a).trans hAlpha.le
  have hb12 := (bare_degree_le_independence_number G b).trans hAlpha.le
  have haSp := ctx.spokesCap a haH
  have hbSp := ctx.spokesCap b hbH
  refine ⟨a,b,haS,hbS,hab,ha8,hb8,?_⟩
  omega

#print axioms gen03_early_marked_selected_pair
end Erdos151.Order67.LocalEndpoint
