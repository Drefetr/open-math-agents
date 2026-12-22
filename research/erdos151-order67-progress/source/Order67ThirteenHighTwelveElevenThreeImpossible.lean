import Order67ThirteenHighTwelveElevenThreeLeaf

/-! The root probe at three marks requires a grade-nine leaf and hence excludes (11,3). -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_no_eleven_three (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hx : x ∈ H) (hb : bareDegree G x = 11) (hc : spokes G H x = 3) : False := by
  obtain ⟨z,f⟩ := eleven_three_frame h hH hm hx hb hc
  let A := bareRow G x
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent x (G := G))
  obtain ⟨hs,hw,hl,hr⟩ := e.bare_row_bounds
  have ht := e.independent.card_le_indepNum.trans_eq hAlpha
  have hO := TwelveHighUpper.omitted_of_positive_low_contacts e.independent
    (show 0 < e.retainedLow x by omega)
  have hRaw := e.raw_root_floor ctx hx hO
  have hFloor := e.floor_cases (by omega) hAlpha
  have hIso (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8) : bareContacts G H v = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 v hv hv8).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  have hF : A ∩ e.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => by
    obtain ⟨hyA,hyM⟩ := mem_inter.mp hy
    exact (h.1 y (mem_filter.mp hyM).1 (mem_filter.mp hyM).2).1 x hx (mem_filter.mp hyA).2.1.symm)
  have hM : e.J ∩ e.marks ⊆ e.J \ A := by
    intro y hy
    obtain ⟨hyJ,hyM⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨hyJ,fun hyA => by
      have hh : y ∈ A ∩ e.marks := mem_inter.mpr ⟨hyA,hyM⟩
      simp [hF] at hh⟩
  have hGain := (enlargement_chain_bounds e.chain.toEnlargementChain).2.2
  change (e.J \ A).card ≤ 2 * e.steps at hGain
  have hApproach := card_le_card hM
  change e.markCount ≤ (e.J \ A).card at hApproach
  have hBud := e.isolated_budget ctx hH hIso hx hO
  rw [if_neg (show spokes G H x ≠ 8 by omega)] at hBud
  change e.marks.card = 3 at hm
  have hT : e.J.card = 12 ∧ e.steps = 1 ∧ e.markCount = 2 ∧ e.floor = 84 := by
    rcases hFloor with hf | hf | hf | hf <;> omega
  have hAll : e.J ∩ e.marks = e.J \ A :=
    eq_of_subset_of_card_le hM (show (e.J \ A).card ≤ e.markCount by omega)
  have hG := endpoint_raw_two_exceptions e ctx 3 0 0 x z (by
    intro y hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
    have hh : bareDegree G y ≤ 8 := by
      by_cases hyA : y ∈ A
      · exact f.no_nine_leaf ctx hH hAlpha h hm hyH (mem_filter.mp hyA).2
      · have hyNew : y ∈ e.J \ A := mem_sdiff.mpr ⟨hyJ,hyA⟩
        rw [← hAll] at hyNew
        exact (marked_grade h y hyH (mem_filter.mp (mem_inter.mp hyNew).2).2).le
    simpa using hh)
  omega

#print axioms three_marks_no_eleven_three
end Erdos151.Order67.AfterIsolation
