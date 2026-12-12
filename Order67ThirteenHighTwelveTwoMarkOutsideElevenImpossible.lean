import Order67ThirteenHighTwelveTwoMarkOutsideCounting
import Order67ThirteenHighTwelveTwoMarkOutsideOverlap
import Order67ThirteenHighTwelveTwoMarkIncidence

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

/-- A selected outside (9,7) high cannot have a width-six one-mark
terminal retaining the original (10,6) root. -/
theorem two_mark_outside_one_mark_eleven_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {x y : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (f : LocalEndpoint.Endpoint G H (bareRow G y)) (r : LocalEndpoint.Endpoint G H I)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hxE : x ∉ e.J) (hM : e.marks ⊆ e.J) (hWidthE : e.width = 8)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hQ : ∀ z ∈ (e.J ∩ H) \ e.marks, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCols : ∀ z ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) z = 2)
    (hYQ : ∀ z ∈ (H \ e.J).erase x, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hyY : y ∈ (H \ e.J).erase x) (hyF : y ∉ f.J) (hxF : x ∈ f.J)
    (hfSize : f.J.card = 11) (hfWidth : f.width = 6) (hfMark : f.markCount = 1)
    (hxR : x ∈ r.J) (hYR : (H \ e.J).erase x ⊆ r.J) (hrEx : r.lowExcess = 0) : False := by
  let M := e.marks
  let O := bareRow G x ∩ H
  let T := (e.J ∩ H) \ M
  let Z := T \ O
  let Y := (H \ e.J).erase x
  let S := f.J ∩ ({x} ∪ Y)
  obtain ⟨_,_,hZ2,_,_,_,_,_⟩ :=
    two_mark_terminal_old_new_incidence hH hIso e hxH hx10 hx6 hxE hm hM hWidthE hKeep hQ hCols
  change Z.card = 2 at hZ2
  have hCover : f.J ∩ H ⊆ ({x} ∪ Y) ∪ f.marks ∪ Z := by
    intro z hz
    obtain ⟨hzF,hzH⟩ := mem_inter.mp hz
    by_cases hzx : z = x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton.mpr hzx)))
    by_cases hzE : z ∈ e.J
    · by_cases hzM : z ∈ M
      · exact mem_union_left _ (mem_union_right _ hzM)
      · have hzT : z ∈ T := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzE,hzH⟩,hzM⟩
        have hzO : z ∉ O := by
          intro hzO
          have hxz := (mem_filter.mp (mem_inter.mp hzO).1).2
          exact f.independent hxF hzF hxz.1.ne hxz.1
        exact mem_union_right _ (mem_sdiff.mpr ⟨hzT,hzO⟩)
    · have hzY : z ∈ Y := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzE⟩⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ hzY))
  have hThree : 3 ≤ S.card := two_mark_outside_three_selected_count f hfWidth hfMark hZ2 hCover
  have hSource : S ⊆ f.J := inter_subset_left
  have hShared : S ⊆ r.J := by
    intro z hz
    rcases mem_union.mp (mem_inter.mp hz).2 with hz | hz
    · exact (mem_singleton.mp hz) ▸ hxR
    · exact hYR hz
  have hType : ∀ z ∈ S, z ∈ H ∧
      ((bareDegree G z = 9 ∧ spokes G H z = 7) ∨
       (bareDegree G z = 10 ∧ spokes G H z = 6)) := by
    intro z hz
    rcases mem_union.mp (mem_inter.mp hz).2 with hz | hz
    · have hzEq := mem_singleton.mp hz
      subst z
      exact ⟨hxH,Or.inr ⟨hx10,hx6⟩⟩
    · exact ⟨(mem_sdiff.mp (mem_erase.mp hz).2).1,Or.inl (hYQ z hz)⟩
  exact two_mark_outside_three_shared_impossible ctx hH hAlpha hP hm hGrade f r S
    (hYQ y hyY).1 (hYQ y hyY).2 hyF (hYR hyY) hrEx hfSize hfWidth hSource hShared hThree hType

#print axioms two_mark_outside_one_mark_eleven_impossible
end Erdos151.Order67.AfterIsolation
