import Order67G11TwentyFiveColourFits
import Order67G11TwentyFiveColourScan
import Order67G11TwentyFiveSigned
import Order67G11TwentyFiveContact
import Order67G11ColourDeletion
import Order67G11AnchorTwelve
import Order67G11AnchorRoot
import Order67G11Pointwise

/-! Transport one offer to the original graph. The edge threshold
and the square-degree cap come from the same smaller comparison. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna G11Core
open scoped Classical
set_option maxHeartbeats 500000

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (T : Offer)

noncomputable def physical (v : Fin 67) : Int :=
  score T (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v) (X v).low

theorem selected_le {d b k y : Nat} (hy : y ≤ d-b) :
    selected T d b k y ≤ max (selected T d b k 0) (selected T d b k (d-b)) := by
  let slope := 2 * (T.base.deletion : Int) * (100*(d : Int) - 50*Int.ofNat (d-b)) - T.base.balance
  have affine (i : Nat) : selected T d b k i =
      selected T d b k 0 + (i : Int) * slope := by
    simp only [selected,deletionTerm,slope,Nat.cast_zero,Int.ofNat_eq_natCast]
    ring
  rw [affine y]
  rcases le_total 0 slope with pos|neg
  · refine le_trans ?_ (le_max_right _ _)
    rw [affine (d-b)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hy) pos) _
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by omega) neg)).trans (le_max_left _ _)

theorem selected_sum (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    0 ≤ ∑ v, max (selected T (G.degree v) (bareDegree G v) (X v).I.card 0)
      (selected T (G.degree v) (bareDegree G v) (X v).I.card (G.degree v - bareDegree G v)) := by
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun v _ => selected_le T
    (k:=(X v).I.card) (count_le G X v)))
  unfold selected
  rw [sum_add_distrib,← mul_sum,← mul_sum,Y,mul_zero,zero_add]
  exact mul_nonneg (Int.natCast_nonneg T.base.deletion) (colourable_deletion G X good)


variable (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25)
    (spare : Spare G) (ok : Valid T)

include h4 cap hc spare ok

theorem lower {E : Nat} (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c)
    (fit : Fits G X E) :
    (T.width : Int)*(12*(E : Int)) - (T.square : Int)*Pair.limit 67 E .square ≤
      Band.globalCost T.base.L (Band.heavySet G).card 0 + ∑ v, physical G X T v := by
  have ledgerSum := Clip.ledger G X ∅ T.base.L T.rebate ok.pairsOk ok.marksOk ok.steps
    h4 cap hc (contact_lower G h4 cap spare hc) (by simp) ok.noNu
  simp only [card_empty,show ∀ v : Fin 67, flag ∅ v = false by simp [flag]] at ledgerSum
  have cost := mul_le_mul_of_nonneg_left (Fits.square G X fit) (Int.natCast_nonneg T.square)
  have sel := selected_sum G X T good
  have wide := mul_le_mul_of_nonneg_left fit.width (Int.natCast_nonneg T.width)
  unfold physical score
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum]
  omega

theorem upper :
    Band.globalCost T.base.L (Band.heavySet G).card 0 + (∑ v, physical G X T v) ≤
      Band.population T.base 25 (Band.heavySet G).card 0 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X T v ≤
      T.base.low + (if 6 ≤ bareDegree G v then T.base.high-T.base.low else 0) -
      (if v ∈ Band.heavySet G then T.base.theta else 0) := by
    have part := original_partition G v
    have point := (contact_lower G h4 cap spare hc v).1.trans (lambda_upper G hd v)
    have bound := ok.score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v)
      (X v).lookup ⟨(retained_anchor_limits h4 cap (X v)).1,
        anchor_twelve_limit h4 cap (X v)⟩ point
    refine bound.trans ?_
    simp [Band.localBound,Band.heavySet]
    split <;> omega
  have sum := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
  have count : (univ.filter fun v => 6 ≤ bareDegree G v).card = 25 := hc
  rw [count] at sum
  unfold Band.population
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  omega

#print axioms lower
#print axioms upper
end Erdos151.Order67.G11.TwentyFive.Colour
