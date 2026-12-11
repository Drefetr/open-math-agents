import Order67ThirteenHighTwelveNoEightPTerminalExteriorAContactLower

/-! A D high must spend at least one or two of its three high contacts on A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem nine_a_d_external_degree_bound
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {p x : Fin 67}
    (hAsub : A ⊆ H) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6)
    (hA1 : 1 ≤ (A.filter (Bare G x)).card)
    (hA2 : ¬ Bare G x p → 2 ≤ (A.filter (Bare G x)).card) :
    bareContacts G (H \ A) x ≤ 2 ∧
      (¬ Bare G x p → bareContacts G (H \ A) x ≤ 1) := by
  have hHigh : bareContacts G H x = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := A) x
  rw [inter_eq_right.mpr hAsub] at hPart
  change 1 ≤ bareContacts G A x at hA1
  have hA2' : ¬ Bare G x p → 2 ≤ bareContacts G A x := hA2
  constructor
  . omega
  . intro h
    have hh := hA2' h
    omega

#print axioms nine_a_d_external_degree_bound
end Erdos151.Order67
