import Order67ThirteenHighTwelveMarkedTwelveSaturation
import Order67ThirteenHighTwelveAfterIsolationLowPurity

/-! At a saturated marked terminal, the spoke deficit pays for every impure selected high. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open DiscardedSpokes (LowPureAt)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_twelve_purity_supply
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : e.marks.card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) :
    7 ≤ ((e.J ∩ H).filter (LowPureAt G H)).card + e.deficit := by
  obtain ⟨hm4,hn12,hw7,hk,hr88,hd⟩ :=
    gen03_marked_endpoint_twelve e ctx hH hAlpha hP hm hGrade huH hu9 hu8 huJ
  have hDef1 : e.deficit ≤ 1 := by omega
  let S := e.J ∩ H
  let L := e.J \ H
  let B := S.filter fun x => ¬ LowPureAt G H x
  let P := S.filter (LowPureAt G H)
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ B then 1 else 0) ≤ 9 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have hCap := hGrade x hxH
    have hSp := ctx.spokesCap x hxH
    have hD := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    change 7 - spokes G H x ≤ e.deficit at hD
    by_cases hPure : LowPureAt G H x
    · have hn : x ∉ B := by simp [B,hPure]
      simpa [hn] using hCap
    · have hxB : x ∈ B := mem_filter.mpr ⟨hx,hPure⟩
      simp only [hxB,if_true]
      have hx8 : spokes G H x ≠ 8 := by
        intro he
        apply hPure
        intro y hy hxy
        exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP he (mem_sdiff.mp hy).2 hxy
      have hC : spokes G H x = 6 ∨ spokes G H x = 7 := by omega
      rcases hC with h6 | h7
      · have hNot10 : bareDegree G x ≠ 10 := by
          intro hb
          exact hPure (gen03_boundary_high_low_pure ctx hH hAlpha hP hm hGrade hxH (Or.inr ⟨hb,h6⟩))
        omega
      · have hNot9 : bareDegree G x ≠ 9 := by
          intro hb
          exact hPure (gen03_boundary_high_low_pure ctx hH hAlpha hP hm hGrade hxH (Or.inl ⟨hb,h7⟩))
        omega
  have hIndicator : (∑ x ∈ S, (if x ∈ B then 1 else 0)) = B.card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext x
    simp [B]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHigh
  change (∑ x ∈ S, bareDegree G x) + B.card ≤ S.card * 9 + e.deficit at hHigh
  have hLow := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + S.card = e.J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  have hCards : P.card + B.card = S.card := card_filter_add_card_filter_not (s := S) (p := LowPureAt G H)
  change 7 ≤ P.card + e.deficit
  change S.card = 7 at hw7
  omega

#print axioms gen03_marked_twelve_purity_supply
end Erdos151.Order67.LocalEndpoint
