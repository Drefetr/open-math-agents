import Order67ThirteenHighTwelveMarkedPuritySupply

/-! Reciprocal marked terminals force a strict increase of the selected spoke deficit. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open DiscardedSpokes (LowPureAt mutual_low_capacity)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_reciprocal_growth
    {u v : Fin 67} (e : Endpoint G H (bareRow G u)) (f : Endpoint G H (bareRow G v))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : e.marks.card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8) (huJ : u ∉ e.J)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv8 : spokes G H v = 8) (hvJ : v ∉ f.J)
    (huK : u ∈ f.J) : e.deficit + 1 ≤ f.deficit := by
  have hmf : f.marks.card ≤ 5 := hm
  obtain ⟨_,_,_,hL5,hAll,hZeroE,hSlack⟩ :=
    gen03_marked_twelve_saturation e ctx hH hAlpha hP hm hGrade huH hu9 hu8 huJ
  obtain ⟨_,_,_,_,_,hZeroF,_⟩ :=
    gen03_marked_twelve_saturation f ctx hH hAlpha hP hmf hGrade hvH hv9 hv8 hvJ
  have hPure := gen03_marked_twelve_purity_supply f ctx hH hAlpha hP hmf hGrade hvH hv9 hv8 hvJ
  let R := e.J \ H
  let C := (lows H).filter (Bare G u)
  let D := C \ R
  have hR : R ⊆ C := by
    intro l hl
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hl).2⟩,hAll l hl⟩
  have hC8 : C.card = 8 := hu8
  have hD3 : D.card = 3 := by
    change (C \ R).card = 3
    rw [card_sdiff_of_subset hR,hC8,hL5]
  have hDsub : D ⊆ lows H \ f.J := by
    intro l hl
    have hlC := (mem_sdiff.mp hl).1
    obtain ⟨hlLow,hul⟩ := mem_filter.mp hlC
    have hlJ : l ∉ f.J := fun hh => f.independent huK hh hul.1.ne hul.1
    exact mem_sdiff.mpr ⟨hlLow,hlJ⟩
  have hDle := sum_le_sum_of_subset_of_nonneg hDsub
    (f := fun l => bareContacts G f.J l - 2) (fun _ _ _ => Nat.zero_le _)
  change (∑ l ∈ D, (bareContacts G f.J l - 2)) ≤ f.lowExcess at hDle
  have hDzero : (∑ l ∈ D, (bareContacts G f.J l - 2)) = 0 := by omega
  have hCap := mutual_low_capacity ctx hH hAlpha hP huH hu8 hR f.independent huK
  change ((f.J ∩ H).filter (LowPureAt G H)).card ≤
    2 + D.card + (∑ l ∈ R, (bareContacts G H l - 1)) +
      (∑ l ∈ D, (bareContacts G f.J l - 2)) at hCap
  rw [hD3,hDzero] at hCap
  change (∑ l ∈ R, (bareContacts G H l - 1)) + e.deficit ≤ 1 at hSlack
  omega

#print axioms gen03_marked_reciprocal_growth
end Erdos151.Order67.LocalEndpoint
