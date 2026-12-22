import Order67ThirteenHighTwelveEarlyMarkedPair
import Order67ThirteenHighTwelveEarlyMarkNeighbors

/-! The early marked terminal violates its forced high-grade profile. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_no_early_marked_endpoint
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ e.J)
    (hm : e.marks.card = 4) (hSize : e.J.card = 11) (hWidth : e.width = 5)
    (hk : e.markCount = 3) (hRaw : e.raw = 79) (hDef : e.deficit = 4) : False := by
  let U := e.marks
  have hU4 : (H.filter (fun y => spokes G H y = 8)).card = 4 := hm
  have hNbr (p : Fin 67) (hp : p ∈ e.J) : bareContacts G U p ≤ 1 := by
    have hh := card_le_card (gen03_early_selected_high_mark_contacts e huH hu8 huJ hm hk p hp)
    change bareContacts G U p ≤ ({u} : Finset (Fin 67)).card at hh
    simpa using hh
  have hNo12 (p : Fin 67) (hp : p ∈ e.J ∩ H)
      (hp12 : bareDegree G p = 12) (hp4 : spokes G H p = 4) : False := by
    have hh := gen03_four_marks_twelve_four_needs_three ctx hH hAlpha hP hU4 (mem_inter.mp hp).2 hp12 hp4
    change 3 ≤ bareContacts G U p at hh
    have hc := hNbr p (mem_inter.mp hp).1
    omega
  have hActive (p : Fin 67) (hp : p ∈ e.J ∩ H)
      (hp11 : bareDegree G p = 11) (hp5 : spokes G H p = 5) : Bare G p u := by
    have hpPos : 0 < bareContacts G U p := by
      by_contra hn
      have h0 : bareContacts G U p = 0 := by omega
      exact gen03_four_marks_no_inactive_eleven_five ctx hH hAlpha hP hU4 (mem_inter.mp hp).2 hp11 hp5 h0
    obtain ⟨v,hv⟩ := card_pos.mp hpPos
    have hSub := gen03_early_selected_high_mark_contacts e huH hu8 huJ hm hk p (mem_inter.mp hp).1
    have he : v = u := mem_singleton.mp (hSub hv)
    exact he ▸ (mem_filter.mp hv).2
  obtain ⟨a,b,ha,hb,hab,_,_,hCases⟩ := gen03_early_marked_selected_pair e ctx hAlpha hGrade hSize hWidth hk hRaw hDef
  rcases hCases with hA | hB | hBoth
  · exact hNo12 a ha hA.1 hA.2.1
  · exact hNo12 b hb hB.1 hB.2.1
  · have hau := hActive a ha hBoth.1 hBoth.2.1
    have hbu := hActive b hb hBoth.2.2.1 hBoth.2.2.2
    have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
      ⟨h.1.symm,fun ⟨t,hyt,hxt⟩ => h.2 ⟨t,hxt,hyt⟩⟩
    have hSub : ({a,b} : Finset (Fin 67)) ⊆ H.filter (Bare G u) :=
      insert_subset (mem_filter.mpr ⟨(mem_inter.mp ha).2,hSymm hau⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp hb).2,hSymm hbu⟩))
    have hh := card_le_card hSub
    rw [card_pair hab] at hh
    change 2 ≤ bareContacts G H u at hh
    have hCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP huH hu8
    omega

#print axioms gen03_no_early_marked_endpoint
end Erdos151.Order67.LocalEndpoint
