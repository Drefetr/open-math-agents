import Order67ThirteenHighTwelveIsolatedEqualityEach

/-! Once one old probe selects all outside highs, each has type (9,7). -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem two_mark_selected_outside_all_nine_seven
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (f : LocalEndpoint.Endpoint G H I)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6) (hxF : x ∈ f.J)
    (hM : e.marks ⊆ e.J) (hY : (H \ e.J).erase x ⊆ f.J)
    (hfSize : f.J.card = 11) (hfWidth : f.width = 6) (hfMarks : f.markCount = 1)
    (hfRaw : f.raw = 79) (hfDef : f.deficit = 1) :
    ∀ y ∈ (H \ e.J).erase x, bareDegree G y = 9 ∧ spokes G H y = 7 := by
  have hfM : 1 ≤ f.marks.card := by change 1 ≤ (H.filter fun u => spokes G H u = 8).card; omega
  have hEqRaw : f.raw + f.markCount = 5 * f.J.card + 4 * f.width + f.deficit := by omega
  have hEach := f.gen03_isolated_raw_equality_each_unmarked ctx hH hAlpha hP hfM hIso hGrade hEqRaw
  intro y hy
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hyE := (mem_sdiff.mp (mem_erase.mp hy).2).2
  have hyF := hY hy
  have hyM : y ∉ f.marks := fun h => hyE (hM h)
  have hyT : y ∈ (f.J ∩ H) \ f.marks := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyF,hyH⟩,hyM⟩
  have hPair : ({x,y} : Finset (Fin 67)) ⊆ f.J ∩ H :=
    insert_subset (mem_inter.mpr ⟨hxF,hxH⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyF,hyH⟩))
  have hh := sum_le_sum_of_subset_of_nonneg hPair (fun _ _ _ => Nat.zero_le _)
    (f := fun z => 7 - spokes G H z)
  rw [sum_insert (by simp [Ne.symm hyx]),sum_singleton] at hh
  change (7 - spokes G H x) + (7 - spokes G H y) ≤ f.deficit at hh
  have hy8 : spokes G H y ≠ 8 := fun h => hyM (mem_filter.mpr ⟨hyH,h⟩)
  have hyCap := ctx.spokesCap y hyH
  have hy7 : spokes G H y = 7 := by omega
  have hyEq := hEach y hyT
  refine ⟨?_,hy7⟩
  omega

#print axioms two_mark_selected_outside_all_nine_seven
end Erdos151.Order67.AfterIsolation
