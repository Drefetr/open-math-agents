import Order67ThirteenHighElevenOneFourSpokeRemainder

/-! Each residual high has a bare neighbor of type (9,7) in the four-spoke star. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_four_spoke_links
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) :
    let S := H.filter (Bare G p)
    let W := (H \ insert p (isolates G H)) \ S
    ∀ w ∈ W, ∃ x ∈ S, Bare G x w ∧ bareDegree G x = 9 ∧ spokes G H x = 7 := by
  intro S W
  let d := fun x => 7 - spokes G H x
  obtain ⟨hpU,_,hS7,_,_,_⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change S.card + spokes G H p = 11 at hS7
  rw [hp4] at hS7
  have hS : S.card = 7 := by omega
  obtain ⟨hGrade,_⟩ := rank_eleven_one_eight_four_spoke_eleven_rows c hH hAlpha hOne hp hp11 hp4
  obtain ⟨hW,hRest⟩ := rank_eleven_one_eight_four_spoke_remainder c hH hAlpha hOne hp hp11 hp4
  change W.card = 4 at hW
  have hEq : bareRow G p ∩ H = S := by ext x; simp [S,bareRow,and_comm]
  have hBudget := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
  let δ := ∑ x ∈ S, d x
  have hδ : δ ≤ 1 := by
    unfold sevenDeficit at hBudget
    rw [hEq,hp4] at hBudget
    change δ + 4 ≤ 5 at hBudget
    omega
  have hSp (x : Fin 67) (hx : x ∈ S) : spokes G H x ≤ 7 := by
    have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    have hCap := c.spokesCap x hxH
    by_contra! h
    have h8 : spokes G H x = 8 := by omega
    exact hIso x (mem_filter.mpr ⟨hxH,h8⟩) p hp hpx.1.symm
  have hRow (x : Fin 67) (hx : x ∈ S) : bareContacts G W x = 1 + d x := by
    have he := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hx
    change bareContacts G H x = 1 + bareContacts G W x at he
    obtain ⟨hh,hh'⟩ := bare_row_cut (G := G) (H := H) x
    rw [hh',hGrade x hx] at hh
    change bareContacts G H x + spokes G H x = 9 at hh
    have := hSp x hx
    change bareContacts G W x = 1 + (7 - spokes G H x)
    omega
  have hCross : (∑ x ∈ W, bareContacts G S x) = 7 + δ := by
    rw [sum_bareContacts_comm]
    calc
      _ = ∑ x ∈ S, (1 + d x) := sum_congr rfl hRow
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hS]
  intro w hw
  by_contra! hNo
  have hTerm (x : Fin 67) (hx : x ∈ S.filter (Bare G w)) : 1 ≤ d x := by
    obtain ⟨hxS,hwx⟩ := mem_filter.mp hx
    have hxw : Bare G x w := ⟨hwx.1.symm,fun ⟨z,hxz,hzw⟩ => hwx.2 ⟨z,hzw,hxz⟩⟩
    have hn : spokes G H x ≠ 7 := hNo x hxS hxw (hGrade x hxS)
    have hs := hSp x hxS
    change 1 ≤ 7 - spokes G H x
    omega
  have hCount : bareContacts G S w ≤ δ := by
    have ha := sum_le_sum (s := S.filter (Bare G w)) hTerm
    rw [sum_const,smul_eq_mul,mul_one] at ha
    exact ha.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hUpper := sum_le_sum (s := W.erase w) (g := fun _ => 2)
    (fun x hx => (hRest x (mem_erase.mp hx).2).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hw,hW] at hUpper
  change (∑ x ∈ W.erase w, bareContacts G S x) ≤ _ at hUpper
  have hSum := sum_erase_add (f := bareContacts G S) W hw
  omega

#print axioms rank_eleven_one_eight_four_spoke_links
end Erdos151.Order67
