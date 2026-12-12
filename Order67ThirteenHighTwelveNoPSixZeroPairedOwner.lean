import Order67ThirteenHighTwelveNoPSixZeroPairedTerminal

/-! Every hub outside a paired pair owns a distinct center of type (9,7). -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_paired_leaf_owner
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hAll : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    {a b : Fin 67} (ha : a ∈ H) (ha8 : spokes G H a = 8)
    (hb : b ∈ H) (hb8 : spokes G H b = 8) (hab : G.Adj a b) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ x ∈ U, x ≠ a → x ≠ b →
      ∃ p ∈ X, Bare G x p ∧ U.filter (Bare G p) = {x} ∧
        bareDegree G p = 9 ∧ spokes G H p = 7 := by
  intro U X x hx hxa hxb
  let hi := rank_twelve_no_p_six_all_marks_pure_of_no_exception ctx hH hAlpha hP hAll
  have haU : a ∈ U := mem_filter.mpr ⟨ha,ha8⟩
  have hbU : b ∈ U := mem_filter.mpr ⟨hb,hb8⟩
  have habB := (hi a ha ha8).2.2 b hab
  have hbaB := (hi b hb hb8).2.2 a hab.symm
  have haUni (x : Fin 67) (hx : x ∈ H) (hax : G.Adj a x) :=
    (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP ha ha8 hb hx habB hax).symm
  have hbUni (x : Fin 67) (hx : x ∈ H) (hbx : G.Adj b x) :=
    (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hb hb8 ha hx hbaB hbx).symm
  obtain ⟨z,hz,hInc⟩ := rank_twelve_no_p_six_mark_edges_incident_to_one_mark ctx hH hAlpha hP hCount
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
  have hxOne := (hi x hxH hx8).2.1
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < bareContacts G H x by omega)
  obtain ⟨hpH,hxp⟩ := mem_filter.mp hp
  have hpU : p ∉ U := by
    intro hpU
    have hzCase := hInc a haU b hbU hab
    have hpCase := hInc x hx p hpU hxp.1
    rcases hzCase with he | he <;> subst z
    · have hpa : p = a := hpCase.resolve_left hxa
      exact hxb (haUni x hxH (hpa ▸ hxp.1.symm))
    · have hpb : p = b := hpCase.resolve_left hxb
      exact hxa (hbUni x hxH (hpb ▸ hxp.1.symm))
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨J,hJ,hpJ,_,_,hKeep,hGrade,_⟩ :=
    rank_twelve_no_p_six_paired_mixed_terminal ctx hH hAlpha hP hCount
      ha ha8 hb hb8 hab hxH hx8 hpH hp8 hxp
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,hpU⟩
  have hpx := (hi x hxH hx8).2.2
  have hAll : U.filter (Bare G p) = {x} := by
    ext y
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hyU,hpy⟩
      by_contra hyx
      have hyH := (mem_filter.mp hyU).1
      have hyA : y ≠ a := fun h => hpU (by
        have he := haUni p hpH (h ▸ hpy.1.symm)
        simpa [he] using hbU)
      have hyB : y ≠ b := fun h => hpU (by
        have he := hbUni p hpH (h ▸ hpy.1.symm)
        simpa [he] using haU)
      exact hJ (mem_inter.mp hpJ).1 (hKeep y hyU hyA hyB hyx) hpy.1.ne hpy.1
    · rintro rfl
      exact ⟨hx,⟨hxp.1.symm,fun ⟨w,hpw,hxw⟩ => hxp.2 ⟨w,hxw,hpw⟩⟩⟩
  exact ⟨p,hpX,hxp,hAll,hGrade p hpJ⟩

#print axioms rank_twelve_no_p_six_paired_leaf_owner
end Erdos151.Order67
