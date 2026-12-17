import Order67G11LampLight

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

open LiveEight

theorem spent (R L : Finset (Fin 67)) (lu : L ⊆ live G univ \ live G R)
    (small : ∀ i ∈ L, insideMarked G (live G univ) i ≤ 8) (many : 9 ≤ L.card) :
    27 ≤ 8*((live G univ \ live G R).card - L.card) +
      removed G univ R + boundary G univ R := by
  let T := live G univ
  let U := T \ live G R
  let H := U \ L
  have hu : H ⊆ U := sdiff_subset
  have lt : L ⊆ T := lu.trans sdiff_subset
  have surplus : (∑ x ∈ H, (insideMarked G T x - 8)) ≤ removed G univ R :=
    sum_le_sum_of_subset hu
  have inc : U ⊆ T := sdiff_subset
  have z := outside lt small many
  have imp : (∑ x ∈ H, insideMarked G T x) ≤ 8*H.card + removed G univ R := by
    have eq (x) (hx : x ∈ H) :
        insideMarked G T x = 8 + (insideMarked G T x - 8) :=
      (Nat.add_sub_of_le (live_degree (inc (hu hx)))).symm
    rw [sum_congr rfl eq,sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    exact Nat.add_le_add_left surplus _
  have see : (∑ x ∈ L, insideMarked G H x) ≤ 8*H.card + removed G univ R :=
    (insideMarked_cross G L H).trans_le ((sum_le_sum (s:=H) fun x _ =>
      insideMarked_mono G lt x).trans imp)
  have pay : (∑ x ∈ L, insideMarked G (live G R) x) ≤ boundary G univ R :=
    sum_le_sum_of_subset lu
  have eq (x) (_ : x ∈ L) :
      insideMarked G (live G univ \ L) x = insideMarked G H x + insideMarked G (live G R) x := by
    have a := insideMarked_sdiff G T lt x
    have b := insideMarked_sdiff G U lu x
    have c := insideMarked_sdiff G T (live_mono G (subset_univ R)) x
    change insideMarked G (T \ L) x = _
    change insideMarked G H x + _ = _ at b
    change insideMarked G U x + _ = _ at c
    omega
  rw [sum_congr rfl eq,sum_add_distrib] at z

  have eqH : H.card = (live G univ \ live G R).card - L.card := card_sdiff_of_subset lu
  rw [← eqH]
  omega

theorem large_drop (R : Finset (Fin 67))
    (big : 11 ≤ (live G univ \ live G R).card) (limit : (live G univ \ live G R).card < 21) :
    liveExcess G R + 12 ≤ liveExcess G univ := by
  let T := live G univ
  let U := T \ live G R
  change 11 ≤ U.card at big
  have inc : U ⊆ T := sdiff_subset
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨Q,q,sub,ax⟩ := mem_live.mp (inc hx)
  have cut := partial_cut (S:=R) q sub ⟨x,hx,ax⟩ (fun h =>
    (not_le_of_gt limit) (q.twenty_one.trans (card_le_card h)))
  have bill := exact_loss (G:=G) (subset_univ R)
  by_contra! bad
  have first := liveExcess_add G R
  have last := liveExcess_add G univ
  rw [insideMarked_twice] at first last
  have low : removed G univ R + boundary G univ R ≤ 10 := by omega
  let H := U.filter fun x => 9 ≤ insideMarked G T x
  let L := U \ H
  have hu : H ⊆ U := filter_subset _ _
  have lu : L ⊆ U := sdiff_subset
  have lt : L ⊆ T := lu.trans inc
  have surplus : (∑ x ∈ H, (insideMarked G T x - 8)) ≤ removed G univ R :=
    sum_le_sum_of_subset hu
  have upper : H.card ≤ removed G univ R := by
    have z : (∑ _x ∈ H, 1) ≤ ∑ x ∈ H, (insideMarked G T x - 8) :=
      sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
    simpa only [sum_const,smul_eq_mul,mul_one] using z.trans surplus
  have total : L.card + H.card = U.card := card_sdiff_add_card_eq_card hu
  have many : 9 ≤ L.card := by omega
  have small (x) (hx : x ∈ L) : insideMarked G T x ≤ 8 := by
    by_contra! b
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨lu hx,b⟩)
  have z := spent R L lu small many
  change 27 ≤ 8*(U.card - L.card) + removed G univ R + boundary G univ R at z
  omega

#print axioms large_drop
end Erdos151.Order67.G11.Frontier.Transfer.Lamp