import Order67ThirteenHighElevenOneNonbareHolders
import Order67ThirteenHighElevenOneATerminalPure

/-! Seven nonbare low holders exclude the six low-pure highs forced by a (9,7) terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_no_a_of_grade_caps
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hv : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let U := isolates G H
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by change 0 < (isolates G H).card; omega)
  have hu8 := (mem_filter.mp hu).2
  have hvu : v ≠ u := fun h => by subst v; omega
  let E := (H.erase u).filter fun x => ∃ y ∉ H, G.Adj x y ∧ ¬ Bare G x y
  have hE : 7 ≤ E.card :=
    rank_eleven_one_eight_seven_nonbare_low_holders c hH hAlpha hOne hu hGrade hSp
  obtain ⟨J,_,hJ11,hvJ,hS6,hδ,hP,hRaw⟩ :=
    rank_eleven_one_eight_a_terminal_under_grade_caps c hH hAlpha hOne hv hv9 hv7 hGrade hSp
  have hPure := rank_eleven_one_eight_a_terminal_low_purity c hH hAlpha hOne hGrade hSp hJ11 hS6 hδ hP hRaw
  have hvPure := rank_eleven_one_eight_nine_six_or_seven_pure c hH hAlpha hOne hv hv9 (by omega) hGrade hSp
  let S := (J ∩ H) \ U
  let T := insert v S
  have hvS : v ∉ S := fun h => hvJ (mem_inter.mp (mem_sdiff.mp h).1).1
  have hT : T ⊆ H.erase u := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_erase.mpr ⟨hvu,hv⟩
    · obtain ⟨hxF,hxU⟩ := mem_sdiff.mp h
      exact mem_erase.mpr ⟨fun he => hxU (he.symm ▸ hu),(mem_inter.mp hxF).2⟩
  have hDis : Disjoint T E := disjoint_left.mpr fun x hx he => by
    obtain ⟨_,⟨y,hy,hadj,hn⟩⟩ := mem_filter.mp he
    rcases mem_insert.mp hx with rfl | h
    · exact hn (hvPure y hadj)
    · exact hn (hPure x h y hy hadj)
  have hS : 5 ≤ S.card := by
    have hh := card_sdiff_add_card_inter (J ∩ H) U
    have h1 : ((J ∩ H) ∩ U).card ≤ 1 := (card_le_card inter_subset_right).trans_eq hOne
    change S.card + _ = (J ∩ H).card at hh
    omega
  have hTotal := card_le_card (union_subset hT (filter_subset _ _ : E ⊆ H.erase u))
  rw [card_union_of_disjoint hDis,show T.card = S.card + 1 from card_insert_of_notMem hvS,
    card_erase_of_mem (isolates_subset hu),hH] at hTotal
  omega

#print axioms rank_eleven_one_eight_no_a_of_grade_caps
end Erdos151.Order67
