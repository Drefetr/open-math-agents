import Order67ThirteenHighTwelveThreeMarksMixedTwoRegularIncidence
import Order67ThirteenHighTwelvePositivePrivateRows

/-! A lower-grade old neighbour consumes the entire spare unit of a three-mark grade-nine terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence (retained)
open RankTwelveMask (physical_probe_budget retained_private_cost)
open scoped Classical

theorem nine_seven_neighbour_forces_four_private {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hTwo : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2)
    {x y : Fin 67} (hx : x ∈ H) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7)
    (hy : y ∈ H) (hxy : Bare G x y) (hy8 : bareDegree G y ≤ 8) :
    bareDegree G y = 8 ∧ 4 ≤ (highBarePrivateFiber G H x).card := by
  obtain ⟨e,hOut,hn,hw,hk,hR,hDef,_,hCross,_⟩ :=
    three_marks_two_regular_nine_seven_root_incidence ctx hH ha h hm hCap hTwo hx hx9 hx7
  let S := e.J ∩ H
  let R := retained G H e.J x
  let O := (H \ e.J).erase x
  let d := bareContacts G S
  have hA : (bareRow G x ∩ H).card = 2 :=
    (ManyHigh.bare_row_cut (G := G) (H := H) x).2.trans (hTwo x hx (by omega))
  have hs := e.bare_row_bounds.1
  have hg := e.high_growth
  have hRet : bareRow G x ∩ H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hyS : y ∈ S := mem_inter.mpr ⟨hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxy⟩,hy⟩),hy⟩
  have hyM : y ∉ e.marks := fun hp => (h.1 y hy (mem_filter.mp hp).2).1 x hx hxy.1.symm
  have hyOff : spokes G H y ≠ 8 := fun he => hyM (mem_filter.mpr ⟨hy,he⟩)
  have hTerm := single_le_sum (f := fun j => 7-spokes G H j) (fun _ _ => Nat.zero_le _) hyS
  change 7-spokes G H y ≤ e.deficit at hTerm
  have hY := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
  have hY2 := hTwo y hy hyOff
  have hExact : bareDegree G y = 8 := by omega
  have hScore (j : Fin 67) (hj : j ∈ S) :
      bareDegree G j + (if j ∈ e.marks then 1 else 0) + (if j = y then 1 else 0) ≤ 9 := by
    have hjH := (mem_inter.mp hj).2
    by_cases hmy : j = y
    · subst j; simp [hyM,hExact]
    · by_cases hmj : j ∈ e.marks
      · simp [hmj,hmy,marked_grade h j hjH (mem_filter.mp hmj).2]
      · simpa [hmj,hmy] using hCap j hjH
  have hMark : S.filter (fun j => j ∈ e.marks) = e.J ∩ e.marks := by
    ext j
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun hj => ⟨hj.1.1,hj.2⟩,fun hj => ⟨⟨hj.1,(mem_filter.mp hj.2).1⟩,hj.2⟩⟩
  have hSum := sum_le_sum hScore
  simp only [sum_add_distrib,sum_boole,sum_const,smul_eq_mul,hMark] at hSum
  have hyOnly : S.filter (fun j => j = y) = {y} := by ext j; simp +contextual [hyS]
  rw [hyOnly,card_singleton] at hSum
  change (∑ j ∈ S, bareDegree G j) + e.markCount + 1 ≤ e.width*9 at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ j ∈ S, bareDegree G j at hRaw
  have hRC : R.card = 4 := hR
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hn]
  have hroot : d x = 2 := hCross x (mem_sdiff.mpr ⟨hx,hOut⟩)
  have hPay := physical_probe_budget ctx e hx hOut (le_of_eq hRC.symm)
  change e.floor + (d x+4-2) + (∑ j ∈ O, (d j-2)) +
    (∑ j ∈ O, (bareContacts G R j-(2-d j))) + e.lowExcess ≤ e.raw at hPay
  have hPrivate := retained_private_cost (H := H) e.independent x
  change R.card ≤ (highBarePrivateFiber G H x).card + (∑ j ∈ O, (2-d j)) +
    (∑ j ∈ O, (bareContacts G R j-(2-d j))) at hPrivate
  have hFree : (∑ j ∈ O, (2-d j)) = 0 := sum_eq_zero (fun j hj => by
    have hd : d j = 2 := hCross j (mem_erase.mp hj).2
    omega)
  exact ⟨hExact,by omega⟩

#print axioms nine_seven_neighbour_forces_four_private
end Erdos151.Order67.AfterIsolation
