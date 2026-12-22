import Order67ThirteenHighElevenMultipleHubSeparation
/-! Common old-high neighbourhoods of two grade-eleven hubs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_grade_eleven_common_contacts_lower
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) :
    9 + (H.filter (fun x => bareDegree G x = 11)).card ≤
      bareContacts G (H.filter (Bare G p)) q + spokes G H p + spokes G H q := by
  let M := H.filter (fun x => bareDegree G x = 11)
  let P := H.filter (Bare G p)
  let Q := H.filter (Bare G q)
  have hMsub : M ⊆ H := filter_subset _ _
  have hPsub : P ⊆ H \ M := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hpx := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro hxM
    have hx11 := (mem_filter.mp hxM).2
    exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hxH hx11 hpx
  have hQsub : Q ⊆ H \ M := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hqx := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro hxM
    have hx11 := (mem_filter.mp hxM).2
    exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hqH hq11 hxH hx11 hqx
  have hUnion : P ∪ Q ⊆ H \ M := union_subset hPsub hQsub
  have hCard := card_le_card hUnion
  have hHM : (H \ M).card + M.card = 13 := by
    have hh := card_sdiff_add_card_inter H M
    rw [inter_eq_right.mpr hMsub,hH] at hh
    exact hh
  have hP : P.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change P.card + spokes G H p = bareDegree G p at h
    omega
  have hQ : Q.card + spokes G H q = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) q
    rw [hr] at h
    change Q.card + spokes G H q = bareDegree G q at h
    omega
  have hEq := card_union_add_card_inter P Q
  have hCross : (P ∩ Q).card = bareContacts G P q := by
    have hs : P ∩ Q = P.filter (Bare G q) := by ext x; simp [P,Q,and_assoc,and_left_comm,and_comm]
    rw [hs]; rfl
  change 9 + M.card ≤ bareContacts G P q + spokes G H p + spokes G H q
  omega
#print axioms rank_eleven_grade_eleven_common_contacts_lower
end Erdos151.Order67
