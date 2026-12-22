import Order67G11ElevenScan
import Order67G11EightPhysical
import Order67G11EightAccounting

/-! The cold branch adds a nonnegative transfer at live vertices with
bare degree at most three. The same sum appears on the lower-bound side,
so the physical comparison is unchanged apart from this matched term. -/
namespace Erdos151.Order67.G11.Eleven
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Extended (zTotal)
open Double (rates actual_eligible)
open scoped Classical

noncomputable def coldSet (G : SimpleGraph (Fin 67)) : Nat :=
  ∑ v ∈ live G univ, coldWeight (G.degree v) (bareDegree G v)

structure Bound (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (r : TwentyFive.Requirement) (c k : Nat) : Prop where
  amount : r.target ≤ r.row.evaluate (Flow.afterLeaves X) (poolEnergy G) (poolExcess G)
    (densePool G univ).card (poolShortfall G) + c * k
  triangle : r.triCap ≠ 0 → Pair.total G .triangle ≤ r.triCap
  odd : r.oddCap ≠ 0 → Pair.total G .odd ≤ r.oddCap
  miss : r.noHit = true → ¬ Surge.Hit G

theorem Bound.of_satisfied {G : SimpleGraph (Fin 67)} {X : ∀ v, SharedRoot G v 13}
    {r : TwentyFive.Requirement} (h : TwentyFive.Satisfied G X r) : Bound G X r 0 0 := by
  refine ⟨?_,h.triangle,h.odd,h.miss⟩
  have hh := h.amount
  unfold TwentyThree.Satisfied at hh
  simpa [TwentyFive.Requirement.row] using hh

theorem rate_paid (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    {L : Band.System} {R : Pure.Rebate} {rho : Nat}
    (ok : Triple.checkPairs L R rho = true) (A : Finset (Fin 67))
    (v : Fin 67) (d : G.degree v = 13) (b : bareDegree G v ≤ 5) :
    let p := Pure.paidRate G A L v
    Triple.difference p rho ≤ Triple.lowReserve G X p rho v := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using limit _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have t := highBareContacts_le G v
  have fee := (Triple.caps ok (flag A v) (hd v) (by omega) t).2.2.2 (by omega)
  exact Triple.low_paid G X h4 limit hc v b d _ _ fee

private theorem priced (G : SimpleGraph (Fin 67)) (s : Pair.Shape) (weighted : s ≠ .count)
    (price bound : Nat) (paid : bound = 0 → price = 0)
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

theorem lower_of_ledger_extra (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    {K : TwentyFive.Budget} {T : TwentyFive.Offer} {r : TwentyFive.Requirement}
    (c k : Nat) (a : Fin 67 → Int) (ne : (live G univ).Nonempty)
    (req : Bound G X r c k) (triOk : r.triCap = 0 → T.tri = 0)
    (oddOk : r.oddCap = 0 → T.odd = 0) (missOk : r.noHit = false → T.miss = 0)
    (ledger : Int.ofNat (T.outside * ∑ v, TwentyFive.surplus G (live G univ) v) ≤
      Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, (TwentyFive.charge T.base.L T.rebate (flag (live G univ) v)
        (G.degree v) (bareDegree G v) (highBareContacts G v) K + a v)) +
      ∑ v, Int.ofNat (mixedCost (T.base.L.prices (flag (live G univ) v)) (G.degree v)
        (bareDegree G v) (X v).I.card
        (TwentyFour.minLink (G.degree v-bareDegree G v) (X v).I.card (X v).low)
        (TwentyFour.shift (bareDegree G v) (highBareContacts G v)))) :
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, (TwentyFive.physical G X T r (live G univ) v K + a v)) +
      Int.ofNat (T.scale * (c * k)) -
      (T.scale : Int)*r.target - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  have surplusCost := Int.ofNat_le.mpr (Nat.mul_le_mul_left T.outside (TwentyFive.surplus_live G ne))
  rw [Nat.mul_comm T.outside 8] at surplusCost
  have saved := surplusCost.trans ledger
  rw [Nat.cast_mul,Nat.cast_ofNat] at saved
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  have extra : r.target ≤
      (∑ v, r.row.localCost (flag (live G univ) v) (G.degree v) (bareDegree G v)
        (X v).I.card) + c * k := by
    rw [TwentyThree.sum_requirement]
    exact req.amount
  have amt3 : ((T.scale * r.target : Nat) : Int) ≤
      ((T.scale * (∑ v, r.row.localCost (flag (live G univ) v) (G.degree v)
        (bareDegree G v) (X v).I.card) +
        T.scale * (c * k) : Nat) : Int) := by
    apply Int.ofNat_le.mpr
    calc T.scale * r.target ≤ T.scale * ((∑ v, r.row.localCost (flag (live G univ) v)
        (G.degree v) (bareDegree G v) (X v).I.card) + c * k) :=
          Nat.mul_le_mul_left _ extra
      _ = T.scale * (∑ v, r.row.localCost (flag (live G univ) v) (G.degree v)
        (bareDegree G v) (X v).I.card) + T.scale * (c * k) :=
          Nat.mul_add _ _ _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at amt3
  have castExtra : (T.scale : Int) * ((c : Int) * (k : Int)) =
      Int.ofNat (T.scale * (c * k)) := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
  rw [castExtra] at amt3
  have tri := priced G .triangle (by decide) T.tri r.triCap triOk req.triangle
  have odd := priced G .odd (by decide) T.odd r.oddCap oddOk req.odd
  have miss (v : Fin 67) : (if flag (live G univ) v = true ∧ G.degree v = 13 ∧
      bareDegree G v = 5 ∧ highBareContacts G v = 3 then T.miss else 0) = 0 := by
    split
    · next h =>
      cases e : r.noHit
      · exact missOk e
      · exact (req.miss e ⟨v,of_decide_eq_true h.1,h.2⟩).elim
    rfl
  rw [sum_add_distrib] at saved
  unfold TwentyFive.physical TwentyFive.score
  simp only [miss,add_zero,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_sub_distrib] at Y
  rw [Y,mul_zero]
  omega

variable {rho zFloor zRate : Nat} {P : Eight.Plan} {m : Fin 67 → Nat}
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (F : Triple.Funds G X m Extended.rawPlus P.boost)

private theorem finish {B p q c z t f o i j : Int}
    (lo : 0 ≤ B + p - (t+f) - o + i + j) (paid : p + z - f ≤ q)
    (hi : B + q ≤ c) (bad : c - t - o + i + j - z < 0) : False := by
  omega

include h4 cap hc F

theorem weighted_lower_extra {r : TwentyFive.Requirement} {T : TwentyFive.Offer}
    (c k amt : Nat) (ne : (live G univ).Nonempty) (ok : Eight.Passed 26 T rho zRate P r)
    (paid : Eight.Settled G X T.base.L T.rebate P rho)
    (req : Bound G X {r with target := r.target + amt} c k) :
    let A := live G univ
    let a := fun v => Eight.net T rho P (flag A v)
      (G.degree v) (bareDegree G v) (highBareContacts G v)
    let b := fun v => TwentyFive.physical G X T r A v (rates 26)
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card A.card + (∑ v, (b v + a v)) +
      Int.ofNat (T.scale * (c * k)) -
      ((T.scale : Int)*r.target + (T.scale : Int)*amt) - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  intro A a b
  let add v := P.bonus T.base.L rho (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
  have cost := Triple.ledger_residual G X A T.base.L T.rebate paid.1 ok.marksOk ok.steps
    h4 cap hc F (TwentyFive.live_marked G) ok.priced add
      paid.2 T.outside ok.spareOk
  have lo := lower_of_ledger_extra (K := rates 26) G X c k a ne req ok.useTri ok.useOdd ok.useMiss cost
  simpa only [Extended.same_score,Nat.cast_add,mul_add,b,A] using lo

omit X h4 cap hc F in
theorem total_extra (T : TwentyFive.Offer) (rho zRate : Nat) (P : Eight.Plan)
    (base : Fin 67 → Int) (r : TwentyFive.Requirement) (c k : Nat)
    (zFloor : Nat) (z : zFloor ≤ zTotal G)
    (transferEq : (∑ v, P.transfer (flag (live G univ) v) (G.degree v)
      (bareDegree G v) (highBareContacts G v)) =
        Int.ofNat (T.scale * (c * k))) :
    (∑ v, (base v + Eight.net T rho P (flag (live G univ) v) (G.degree v)
      (bareDegree G v) (highBareContacts G v))) +
      Int.ofNat (T.scale * (c * k)) + Int.ofNat (zRate * zFloor) -
      (T.scale : Int) * (Eight.assess G P.tax : Int) ≤
    ∑ v, (base v + Eight.adjust 26 T rho zRate P (flag (live G univ) v)
      (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  have h : Int.ofNat (zRate * zFloor) ≤
      ∑ v, Int.ofNat (zRate * Extended.deficit (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
    simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ z)
  have tax : (∑ v, Int.ofNat (T.scale * P.tax (flag (live G univ) v) (G.degree v)
      (bareDegree G v) (highBareContacts G v))) = (T.scale : Int) * (Eight.assess G P.tax : Int) := by
    simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum,Nat.cast_mul,Eight.assess]
  simp only [Eight.adjust_eq,sum_add_distrib,sum_sub_distrib,tax,transferEq]
  omega

theorem exclude_extra {r : TwentyFive.Requirement} {T : TwentyFive.Offer} (c k : Nat)
    (ne : (live G univ).Nonempty) (ok : Eight.Passed 26 T rho zRate P r)
    (paid : Eight.Settled G X T.base.L T.rebate P rho)
    (req : Bound G X {r with target := r.target + Eight.assess G P.tax} c k)
    (z : zFloor ≤ zTotal G)
    (neg : Extended.population 26 T zRate r zFloor (Band.heavySet G).card < 0)
    (transferEq : (∑ v, P.transfer (flag (live G univ) v) (G.degree v)
      (bareDegree G v) (highBareContacts G v)) =
        Int.ofNat (T.scale * (c * k))) : False := by
  have lo := weighted_lower_extra G X h4 cap hc F c k (Eight.assess G P.tax) ne ok paid req
  have hi := Eight.weighted_upper G X h4 cap hc ne ok
  have paidSum := total_extra (G := G) T rho zRate P
    (fun v => TwentyFive.physical G X T r (live G univ) v (rates 26)) r c k zFloor z transferEq
  unfold Extended.population TwentyFive.population at neg
  simp only [show (rates 26).highs = 26 from rfl] at neg
  dsimp only at lo paidSum hi
  generalize hE : Int.ofNat (T.scale * (c * k)) = E at lo paidSum
  omega

end Erdos151.Order67.G11.Eleven
