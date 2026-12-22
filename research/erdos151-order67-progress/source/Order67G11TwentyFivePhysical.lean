import Order67G11TwentyThreePhysical
import Order67G11TwentyFiveScan
import Order67G11TwentyFiveSigned
import Order67G11TwentyFiveTotal
import Order67G11SurgeSmall

/-! The live set, both degree sums, and the retained links used in the
local inequalities all come from the graph to which the deletion
argument was applied. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable {K : Budget} {T : Offer} {r : Requirement} (G : SimpleGraph (Fin 67))
  (X : ∀ v, SharedRoot G v 13)

theorem live_marked (v : Fin 67) (hv : v ∈ live G univ) :
    8 ≤ (markedNbrs G v ∩ live G univ).card := by
  obtain ⟨J,c,sub,av⟩ := mem_live.mp hv
  exact (c.active_marked v av).trans (card_le_card (inter_subset_inter_left (c.live sub)))

noncomputable def physical (T : Offer) (r : Requirement)
    (A : Finset (Fin 67)) (v : Fin 67) (K : Budget := standard) : Int :=
  score T r (flag A v) (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low (received (fun x => (X x).I) v) K

structure Satisfied (r : Requirement) : Prop where
  amount : TwentyThree.Satisfied G X r.row
  triangle : r.triCap ≠ 0 → Pair.total G .triangle ≤ r.triCap
  odd : r.oddCap ≠ 0 → Pair.total G .odd ≤ r.oddCap
  miss : r.noHit = true → ¬ Surge.Hit G

private theorem priced (s : Pair.Shape) (weighted : s ≠ .count) (price bound : Nat)
    (paid : bound = 0 → price = 0)
    (cap : bound ≠ 0 → Pair.total G s ≤ bound) :
    (price : Int) * (∑ v, (s.weight (bareDegree G v) : Int)) ≤ (price : Int)*bound := by
  by_cases zero : bound = 0
  · simp [paid zero]
  rw [← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg price)
  apply Int.ofNat_le.mpr
  refine le_trans ?_ (cap zero)
  refine le_of_eq (Eq.symm (sum_subset (subset_univ _) ?_))
  intro v _ hv
  have low : bareDegree G v < 6 := Nat.lt_of_not_ge
    (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
  cases s with
  | count => exact (weighted rfl).elim
  | odd => simp only [Pair.Shape.weight]; omega
  | triangle => simp only [Pair.Shape.weight]; omega
  | square => simp [Pair.Shape.weight,show bareDegree G v - 9 = 0 by omega]

/-- An additive change to the local charge can be used directly in
the physical sum, provided it was proved for the same links. -/
theorem lower_of_ledger (a : Fin 67 → Int) (ne : (live G univ).Nonempty)
    (req : Satisfied G X r) (triOk : r.triCap = 0 → T.tri = 0)
    (oddOk : r.oddCap = 0 → T.odd = 0) (missOk : r.noHit = false → T.miss = 0)
    (ledger : Int.ofNat (T.outside * ∑ v, surplus G (live G univ) v) ≤
      Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, (charge T.base.L T.rebate (flag (live G univ) v) (G.degree v) (bareDegree G v)
        (highBareContacts G v) K + a v)) +
      ∑ v, Int.ofNat (mixedCost (T.base.L.prices (flag (live G univ) v)) (G.degree v)
        (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low)
        (TwentyFour.shift (bareDegree G v) (highBareContacts G v)))) :
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, (physical G X T r (live G univ) v K + a v)) - (T.scale : Int)*r.target - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  have surplusCost := Int.ofNat_le.mpr (Nat.mul_le_mul_left T.outside (surplus_live G ne))
  rw [Nat.mul_comm T.outside 8] at surplusCost
  have saved := surplusCost.trans ledger
  rw [Nat.cast_mul,Nat.cast_ofNat] at saved
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  have extra : r.target ≤
      ∑ v, r.row.localCost (flag (live G univ) v) (G.degree v) (bareDegree G v) (X v).I.card := by
    rw [TwentyThree.sum_requirement]
    exact req.amount
  have amt := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr extra) (Int.natCast_nonneg T.scale)
  rw [Nat.cast_sum] at amt
  have tri := priced G .triangle (by decide) T.tri r.triCap triOk req.triangle
  have odd := priced G .odd (by decide) T.odd r.oddCap oddOk req.odd
  have miss (v : Fin 67) : (if flag (live G univ) v = true ∧ G.degree v = 13 ∧ bareDegree G v = 5 ∧
      highBareContacts G v = 3 then T.miss else 0) = 0 := by
    split
    · next h =>
      cases e : r.noHit
      · exact missOk e
      · exact (req.miss e ⟨v,of_decide_eq_true h.1,h.2⟩).elim
    rfl
  rw [sum_add_distrib] at saved
  unfold physical score
  simp only [miss,add_zero,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_sub_distrib] at Y
  rw [Y,mul_zero]
  omega


theorem live_cut (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (v : Fin 67) (hf : flag (live G univ) v = true) :
    8 ≤ G.degree v-bareDegree G v ∧ 4 ≤ G.degree v-bareDegree G v-(X v).I.card ∧
    (G.degree v-bareDegree G v = 8 → bareDegree G v = 5 → 3 ≤ highBareContacts G v) := by
  have hv : v ∈ live G univ := of_decide_eq_true hf
  have three := live_eight_three h4 cap X v hv
  obtain ⟨J,crit,_,hv⟩ := mem_live.mp hv
  exact ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v),three⟩

variable (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = K.highs)
    (floorOK : ∀ v, K.raw (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ∧
      K.clip (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v)
    (ne : (live G univ).Nonempty) (ok : Valid T r K)

include h4 cap hc floorOK ne ok

theorem lower (req : Satisfied G X r) :
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, physical G X T r (live G univ) v K) - (T.scale : Int)*r.target - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  have charge := Clip.ledger_extra (K:=K) G X (live G univ) T.base.L T.rebate ok.pairsOk ok.marksOk ok.steps
    h4 cap hc floorOK (live_marked G) ok.priced T.outside ok.spareOk
  simpa only [add_zero] using lower_of_ledger (K:=K) (T:=T) G X (fun _ => 0) ne req
    ok.useTri ok.useOdd ok.useMiss (by simpa only [add_zero] using charge)

variable (limits : ∀ v, G.degree v + bareDegree G v ≤ K.width)
include limits

theorem upper :
    Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, physical G X T r (live G univ) v K) - (T.scale : Int)*r.target - 8*(T.outside : Int) +
        T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) ≤
        population T r (Band.heavySet G).card K := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X T r (live G univ) v K ≤
      Band.localBound T.base (flag (live G univ) v) (bareDegree G v) := by
    have part := original_partition G v
    have cost := (floorOK v).1.trans (lambda_upper G hd v)
    exact ok.score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      ⟨(retained_anchor_limits h4 cap (X v)).1,
        anchor_twelve_limit h4 cap (X v)⟩
      (X v).lookup (limits v) cost _ (live_cut G X h4 cap v)
  have core := mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (live_minimum_eight ne).1) ok.paidCore
  have h := sum_local G T.base (live G univ) 21 _ hc (K.noNu ok.priced) core localBound
  unfold population
  omega

theorem exclude (req : Satisfied G X r)
    (neg : population T r (Band.heavySet G).card K < 0) : False := by
  have lo := lower G X h4 cap hc floorOK ne ok req
  have hi := upper G X h4 cap hc floorOK ne ok limits
  omega

#print axioms lower
#print axioms upper
#print axioms exclude
end Erdos151.Order67.G11.TwentyFive
