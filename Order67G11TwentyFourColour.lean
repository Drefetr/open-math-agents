import Order67G11ColourDeletion
import Order67G11TwentyFourColourScan
import Order67G11NineteenColourDeficiency
import Order67G11StarWidth
import Order67G11TwentyFourLedger
import Order67G11AnchorTwelve
import Order67G11AnchorRoot
import Order67G11Pointwise

/-! Combine both comparison deficiencies, the extra cost forced by
simultaneous recolouring at stars and the weighted deletion sum. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna G11Core
open scoped Classical
set_option maxHeartbeats 500000

namespace Colour

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G = 24)
  (floorOK : ∀ v, floor (G.degree v) (bareDegree G v) ≤
    ∑ x ∈ coverOutsiders G v, contactLambda2 G v x)

variable (x : Fin 67 → Nat)

noncomputable def physical (v : Fin 67) : Int :=
  score (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v) (X v).low (x v)

theorem selected_le {d b k y : Nat} (hy : y ≤ d-b) :
    selected d b k y ≤ max (selected d b k 0) (selected d b k (d-b)) := by
  let slope := 2 * deleteWeight * (100*(d : Int) - 50*Int.ofNat (d-b)) - balanceWeight
  have affine (i : Nat) : selected d b k i =
      selected d b k 0 + (i : Int) * slope := by
    simp only [selected,deletionTerm,slope,Nat.cast_zero,Int.ofNat_eq_natCast]
    ring
  rw [affine y]
  rcases le_total 0 slope with pos|neg
  · refine le_trans ?_ (le_max_right _ _)
    rw [affine (d-b)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hy) pos) _
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by omega) neg)).trans (le_max_left _ _)

theorem selected_sum (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    0 ≤ ∑ v, max (selected (G.degree v) (bareDegree G v) (X v).I.card 0)
      (selected (G.degree v) (bareDegree G v) (X v).I.card (G.degree v - bareDegree G v)) := by
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun v _ => selected_le
    (k:=(X v).I.card) (count_le G X v)))
  unfold selected
  rw [sum_add_distrib,← mul_sum,← mul_sum,Y,mul_zero,zero_add]
  exact mul_nonneg (by decide : 0 ≤ deleteWeight) (colourable_deletion G X good)

include h4 cap hc floorOK

theorem lower (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c)
    (total : 0 ≤ ∑ v, doubleDeficiency (TriangleTwelve.twelveRow 12) (G.degree v) (bareDegree G v) (x v)) :
    widthWeight * 1304 ≤ ∑ v, physical G X x v := by
  have hu : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (↑(univ : Finset (Fin 67)) : Set (Fin 67))) c := by
    obtain ⟨c,hc⟩ := good
    exact ⟨(fun u v => c u.val v.val),fun u v => hc.1 u.val v.val,
      fun a b d => hc.2 a.val b.val d.val⟩
  obtain ⟨t,ht,lower⟩ := residualW_width_lower G univ
    (TriangleTwelve.twelve_covered le_rfl) (subset_univ _) cap hu
  rw [card_univ,Fintype.card_fin] at ht
  change some 326 = some t at ht
  have eq := Option.some.inj ht
  rw [residualW_univ] at lower
  have sub := starWidth_univ G X
  have bound : 1304 + (∑ v, starBonus (G.degree v) (bareDegree G v) (X v).I.card) ≤
      ∑ v, (G.degree v + bareDegree G v) := by omega
  have width : (1304 : Int) ≤ ∑ v, ((G.degree v : Int) + bareDegree G v -
      starBonus (G.degree v) (bareDegree G v) (X v).I.card) := by
    rw [sum_sub_distrib,le_sub_iff_add_le]
    exact_mod_cast bound
  have ledgerSum := ledger G X ∅ L rebate paidPairs paidMarks steps h4 cap hc floorOK
    (by simp) (Or.inl rfl)
  have free : Band.globalCost L (Band.heavySet G).card 0 = 0 := by
    simp [Band.globalCost,show L.mu = 0 from rfl,show L.nu = 0 from rfl]
  simp only [card_empty,free,zero_add,show ∀ v : Fin 67, flag ∅ v = false by simp [flag]] at ledgerSum
  unfold physical score
  rw [sum_add_distrib]
  refine le_add_of_nonneg_of_le (selected_sum G X good) ?_
  rw [sum_add_distrib, ← mul_sum]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left width (by decide : 0 ≤ widthWeight)) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,add_assoc]
  exact add_nonneg (mul_nonneg (by decide : 0 ≤ colour) total) ledgerSum

theorem upper (hx : ∀ v, bareDegree G v ≤ x v ∧ x v ≤ G.degree v) :
    (∑ v, physical G X x v) < widthWeight * 1304 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X x v ≤
      low + if 6 ≤ bareDegree G v then high-low else 0 := by
    have part := original_partition G v
    have point := (floorOK v).trans (lambda_upper G hd v)
    have bound := score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v)
      (X v).lookup ⟨(retained_anchor_limits h4 cap (X v)).1,
        anchor_twelve_limit h4 cap (X v)⟩ point (hx v)
    exact bound.trans (by split <;> omega)
  have h := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  change _ ≤ (67 : Int)*low + ((highSet G).card : Int)*(high-low) at h
  rw [show (highSet G).card = 24 from hc] at h
  exact lt_of_le_of_lt h (by decide)

#print axioms lower
#print axioms upper
end Colour

theorem marked_noncolourable (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 24)
    (floorOK : ∀ v, floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨x,hx,total⟩ := colour_deficiency (TriangleTwelve.twelve_covered (by decide : 12 ≤ 13)) G cap good
  exact not_lt_of_ge (Colour.lower G X h4 cap hc floorOK x good total) (Colour.upper G X h4 cap hc floorOK x hx)

#print axioms marked_noncolourable
end Erdos151.Order67.G11.TwentyFour
