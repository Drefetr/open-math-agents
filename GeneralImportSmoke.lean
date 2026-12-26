import GeneralN
import GeneralNoObstruction
import GeneralRecurrence
import GeneralAllowance
import GeneralContactEstimates
import GeneralIntegration
import GeneralSpecialization67
import GeneralLower
import GeneralLocal
import GeneralLocal28
import GeneralHypothesisEquivalence67
import General85HighCount27
import General85HighCount26
import General85HighCount24
import General85HighCount23
import General85HighCount19
import General85AllCounts
import GeneralCap14Band
import GeneralCap14CoreBand
import GeneralCap14Direct
import GeneralCap15NinetyNine
import General94Direct
import General93Witness
import General93Floor
import GeneralCap14Boundary
import GeneralWitness16
import GeneralWitnessOrder
import GeneralCap14SmallScalar
import GeneralCap14Literal
import GeneralContactComponents
import GeneralContactBudget
import General85TerminalWitness

/-! Import smoke test for the general layer after the parametric reduction,
derived `NoObstruction n`, structured lower/late-region extensions, and exact
`N = 67` core-bound specializations. -/

open Erdos151.GeneralLower
open Erdos151.GeneralContactEstimates
open Classical

example {n : Nat} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    (a : Local P) (b : Bad G) (fl : OrderFloor G P.orderFloor) :
    Facts G P :=
  facts a b fl

example {n : Nat} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    (a : Local P) (b : Fixed G P) : Facts G P :=
  fixed_facts a b

example {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (b : Bad G) (fl : OrderFloor G 27) :
    Facts G factsParams67 :=
  facts_at_67 a b fl

example {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (b : Fixed G factsParams67) :
    Facts G factsParams67 :=
  fixed_facts_at_67 a b

example : defaultParams 67 = factsParams67 :=
  defaultParams_at_67

example {n : Nat} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    (a : Local P) (l : LowerWithParams P) (b : Fixed G P) : False :=
  through32 a l b

example {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (l : Lower 67)
    (b : Fixed G factsParams67) : False :=
  through32_at_67 a l b

example {n : Nat} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    (a : Local P) (l : LowerWithParams P)
    (b : Bad G) (stop : NoSigning G) (done : Complete G)
    (lo : Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
      graphHighCount G) :
    Erdos151.GeneralContactEstimates.highCountThreshold n ≤ graphHighCount G :=
  lower33 a l b stop done lo

example {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (l : Lower 67)
    (b : Bad G) (stop : NoSigning G) (done : Complete G)
    (hH : Erdos151.H 67 = 14)
    (lo : 26 ≤ graphHighCount G) :
    33 ≤ graphHighCount G :=
  lower33_at_67 a l b stop done hH lo

example (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.highDegreeThreshold 67 = 6 := by
  unfold Erdos151.GeneralContactEstimates.highDegreeThreshold
  omega

example {n : Nat} {G : SimpleGraph (Fin n)}
    (a : ∀ v : Fin n, active G v → ¬ Erdos151.GeneralContactEstimates.graphHigh G v) :
    supportSize G + graphHighCount G ≤ n :=
  supportSize_add_highCount_le a

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) {v y : Fin n} (hy : Q.Adj v y) :
    8 ≤ graphDegree Q v :=
  witnessDegree h4 w hy

example {n : Nat} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap n)) :
    supportSize G + graphHighCount G ≤ n := by
  apply supportSize_add_highCount_le
  intro v hv
  exact active_not_high_of_cap h4 cap hv

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLower.Lower n :=
  Erdos151.GeneralIntegration.lower n inputs

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLocal.Local n :=
  Erdos151.GeneralIntegration.localData n inputs

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLocal.Obligations n :=
  Erdos151.General.Inputs.local_obligations inputs

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLocal28.Local28 n :=
  Erdos151.GeneralIntegration.local28Data n inputs

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.GeneralLocal28.Obligations n :=
  Erdos151.General.Inputs.local28_obligations inputs

example {n : Nat} {G : SimpleGraph (Fin n)}
    (inputs : Erdos151.General.Inputs n)
    (b : Bad G) (stop : NoSigning G) (done : Complete G)
    (lo : Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralContactEstimates.highCountThreshold n ≤
      Erdos151.GeneralContactEstimates.graphHighCount G :=
  Erdos151.GeneralIntegration.inputs_lower33_bridge inputs b stop done lo

example (l : Erdos151.GeneralLower.Lower 67)
    (e : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67) :
    Erdos151.GeneralHypothesisEquivalence67.ofMasterLower
        (Erdos151.GeneralHypothesisEquivalence67.toMasterLower l) e =
      Erdos151.GeneralLower.Endpoints.withFloors e
        (fun _ => l.order67Floors rfl) :=
  rfl

example (a : Erdos151.GeneralLocal.Local 67) :
    Erdos151.GeneralLocal.ofMasterLocal
        (Erdos151.GeneralLocal.toMasterLocal a) a.toDensity a.prices = a :=
  Erdos151.GeneralLocal.ofMasterLocal_toMasterLocal a

example (a : Erdos151.Order67.Master.Local)
    (d : Erdos151.GeneralLocal.Obligations 67)
    (price : Erdos151.GeneralLocal.LocalPriceTests 67) :
    Erdos151.GeneralLocal.toMasterLocal
        (Erdos151.GeneralLocal.ofMasterLocal a d price) = a :=
  Erdos151.GeneralLocal.toMasterLocal_ofMasterLocal a d price

example (o : Erdos151.GeneralLocal28.Obligations 67)
    (family : ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a)
    (a : Erdos151.Order67.Master.Local) :
    Erdos151.GeneralLocal28.toMasterLocal28
        (Erdos151.GeneralLocal28.ofMasterLocal28 o family) a = family a :=
  Erdos151.GeneralLocal28.toMasterLocal28_ofMasterLocal28 o family a

example (l : Erdos151.GeneralLocal28.Local28 67) :
    Erdos151.GeneralLocal28.ofMasterLocal28 l.toObligations
        (Erdos151.GeneralLocal28.toMasterLocal28Family l) = l :=
  Erdos151.GeneralLocal28.ofMasterLocal28_toMasterLocal28 l

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Erdos151.GeneralLower.Witness G Q) :
    Erdos151.GeneralLower.exc Q ≤ Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.exc_le h4 w

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (w : Erdos151.GeneralLower.Witness G Q)
    (small : Erdos151.GeneralLower.order Q ≤ 31) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.pathFloor fl rank w small

example {n : Nat} (Q : SimpleGraph (Fin n))
    (strict : (Erdos151.GeneralLower.order Q : Int) <
      2 * Erdos151.GeneralLower.exc Q)
    (lo : 24 ≤ Erdos151.GeneralLower.order Q) :
    14 ≤ Erdos151.GeneralLower.exc Q ∧
      (28 ≤ Erdos151.GeneralLower.order Q → 16 ≤ Erdos151.GeneralLower.exc Q) ∧
      (32 ≤ Erdos151.GeneralLower.order Q → 18 ≤ Erdos151.GeneralLower.exc Q) ∧
      (36 ≤ Erdos151.GeneralLower.order Q → 20 ≤ Erdos151.GeneralLower.exc Q) :=
  Erdos151.GeneralLocal.densityFloors Q strict lo

example {G Q : SimpleGraph (Fin 67)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (w : Erdos151.GeneralLower.Witness G Q)
    (small : Erdos151.GeneralLower.order Q ≤ 31) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.pathFloor_at_67 fl rank w small

example {n : Nat} (G : SimpleGraph (Fin n)) :
    Erdos151.GeneralLower.order (Erdos151.GeneralLower.J G) =
      Erdos151.GeneralLower.supportSize G :=
  Erdos151.GeneralLocal.order_J G

example {n : Nat} {G : SimpleGraph (Fin n)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (strict : ∀ Q : SimpleGraph (Fin n), Erdos151.GeneralLower.Witness G Q →
      (Erdos151.GeneralLower.order Q : Int) < 2 * Erdos151.GeneralLower.exc Q) :
    ∀ Q : SimpleGraph (Fin n), Erdos151.GeneralLower.Witness G Q →
      14 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual14 fl strict

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (w : Erdos151.GeneralLower.Witness G Q)
    (strict : (Erdos151.GeneralLower.supportSize G : Int) <
      2 * Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G)) :
    18 ≤ Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.atLeast18 h4 fl rank w strict

example {G Q : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (w : Erdos151.GeneralLower.Witness G Q)
    (strict : (Erdos151.GeneralLower.supportSize G : Int) <
      2 * Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G)) :
    18 ≤ Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.atLeast18_at_67 h4 fl rank w strict

example {G : SimpleGraph (Fin 67)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (strict : ∀ Q : SimpleGraph (Fin 67), Erdos151.GeneralLower.Witness G Q →
      (Erdos151.GeneralLower.order Q : Int) < 2 * Erdos151.GeneralLower.exc Q) :
    ∀ Q : SimpleGraph (Fin 67), Erdos151.GeneralLower.Witness G Q →
      14 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual14_at_67 fl strict

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (large : Erdos151.GeneralLocal.LargeTests G)
    (w : Erdos151.GeneralLower.Witness G Q) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual18 fl rank large w

example {G Q : SimpleGraph (Fin 67)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (large : Erdos151.GeneralLocal.LargeTests G)
    (w : Erdos151.GeneralLower.Witness G Q) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual18_at_67 fl rank large w

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (w : Erdos151.GeneralLower.Witness G Q)
    (tests : Erdos151.GeneralLocal.PriceTests Q) :
    760 * (Erdos151.GeneralLower.order Q : Int) ≤
      1524 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.weakPrice w tests

example {G Q : SimpleGraph (Fin 67)}
    (w : Erdos151.GeneralLower.Witness G Q)
    (tests : Erdos151.GeneralLocal.PriceTests Q) :
    760 * (Erdos151.GeneralLower.order Q : Int) ≤
      1524 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.weakPrice_at_67 w tests

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (w : Erdos151.GeneralLower.Witness G Q)
    (tests : Erdos151.GeneralLocal.PriceTests Q)
    (small : Erdos151.GeneralLower.order Q ≤ 37) :
    (Erdos151.GeneralLower.order Q : Int) <
      2 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual w tests small

example {G Q : SimpleGraph (Fin 67)}
    (w : Erdos151.GeneralLower.Witness G Q)
    (tests : Erdos151.GeneralLocal.PriceTests Q)
    (small : Erdos151.GeneralLower.order Q ≤ 37) :
    (Erdos151.GeneralLower.order Q : Int) <
      2 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual_at_67 w tests small

example {n : Nat} {G : SimpleGraph (Fin n)}
    (small : Erdos151.GeneralLower.supportSize G ≤ 37)
    (tests : Erdos151.GeneralLocal.LocalTests G) :
    Erdos151.GeneralLocal.Strict G :=
  Erdos151.GeneralLocal.strict small tests

example {G : SimpleGraph (Fin 67)}
    (small : Erdos151.GeneralLower.supportSize G ≤ 37)
    (tests : Erdos151.GeneralLocal.LocalTests G) :
    Erdos151.GeneralLocal.Strict G :=
  Erdos151.GeneralLocal.strict_at_67 small tests

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (w : Erdos151.GeneralLower.Witness G Q)
    (proper : Erdos151.GeneralLower.order Q <
      Erdos151.GeneralLower.supportSize G)
    (gain : Erdos151.GeneralLocal.ProperGain G) :
    Erdos151.GeneralLower.exc Q + 8 ≤
      Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.proper_gain w proper gain

example {G Q : SimpleGraph (Fin 67)}
    (w : Erdos151.GeneralLower.Witness G Q)
    (proper : Erdos151.GeneralLower.order Q <
      Erdos151.GeneralLower.supportSize G)
    (gain : Erdos151.GeneralLocal.ProperGain G) :
    Erdos151.GeneralLower.exc Q + 8 ≤
      Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.proper_gain_at_67 w proper gain

example {n : Nat} {G : SimpleGraph (Fin n)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (small : Erdos151.GeneralLower.supportSize G ≤ 37)
    (tests : Erdos151.GeneralLocal.LocalTests G) :
    ∀ Q : SimpleGraph (Fin n), Erdos151.GeneralLower.Witness G Q →
      14 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual14_of_localTests fl small tests

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (small : Erdos151.GeneralLower.supportSize G ≤ 37)
    (tests : Erdos151.GeneralLocal.LocalTests G)
    (w : Erdos151.GeneralLower.Witness G Q) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.individual18_of_localTests fl rank small tests w

example {n : Nat} {G : SimpleGraph (Fin n)} {P : Erdos151.GeneralLower.FactsParams n}
    (a : Erdos151.GeneralLower.Local P)
    (free : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (fl : Erdos151.GeneralLower.OrderFloor G P.orderFloor) :
    Erdos151.GeneralLocal.ProperGain G :=
  Erdos151.GeneralLocal.properGain_of_local a free cap fl

example : Erdos151.GeneralLocal.Obligations 67 =
    Erdos151.GeneralLower.Local Erdos151.GeneralLower.factsParams67 :=
  Erdos151.GeneralLocal.obligations_at_67

example {n : Nat} {G : SimpleGraph (Fin n)}
    (cat : Erdos151.GeneralLocal.PathRankCatalogue n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n)) :
    Erdos151.GeneralLower.RankBound G 26 31 18 64 102 :=
  Erdos151.GeneralLocal.pathRank cat h4 cap

example {n : Nat} {G : SimpleGraph (Fin n)}
    (cat : Erdos151.GeneralLocal.PathRankCatalogue n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n)) :
    Erdos151.GeneralLower.RankBound G 26 31 18 64 102 :=
  Erdos151.GeneralLocal.rank cat h4 cap

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (price : Erdos151.GeneralLocal.LocalPriceTests n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (w : Erdos151.GeneralLower.Witness G Q)
    (big : 31 < Erdos151.GeneralLower.order Q) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.largeFloor price h4 cap w big

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (price : Erdos151.GeneralLocal.LocalPriceTests n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (w : Erdos151.GeneralLower.Witness G Q)
    (proper : Erdos151.GeneralLower.order Q <
      Erdos151.GeneralLower.supportSize G) :
    Erdos151.GeneralLower.exc Q + 8 ≤
      Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.omittedGain price h4 cap fl w proper

example {n : Nat} {G : SimpleGraph (Fin n)}
    (price : Erdos151.GeneralLocal.LocalPriceTests n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (bad : ¬ Erdos151.General.Colourable G)
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (small : Erdos151.GeneralLower.supportSize G ≤ 37) :
    (Erdos151.GeneralLower.supportSize G : Int) <
      2 * Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.transfer price h4 cap bad fl small

example {n : Nat} {G : SimpleGraph (Fin n)}
    (cat : Erdos151.GeneralLocal.RoomCatalogue n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (hhi : Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.roomFloor cat h4 cap hhi

example {n : Nat} {G : SimpleGraph (Fin n)}
    (cat : Erdos151.GeneralLocal.RoomCatalogue n)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (hhi : Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.fixedFloor cat h4 cap hhi

example {G : SimpleGraph (Fin 67)}
    (cat : Erdos151.GeneralLocal.PathRankCatalogue 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67)) :
    Erdos151.GeneralLower.RankBound G 26 31 18 64 102 :=
  Erdos151.GeneralLocal.pathRank_at_67 cat h4 cap

example {G : SimpleGraph (Fin 67)}
    (cat : Erdos151.GeneralLocal.PathRankCatalogue 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67)) :
    Erdos151.GeneralLower.RankBound G 26 31 18 64 102 :=
  Erdos151.GeneralLocal.rank_at_67 cat h4 cap

example {G Q : SimpleGraph (Fin 67)}
    (price : Erdos151.GeneralLocal.LocalPriceTests 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (w : Erdos151.GeneralLower.Witness G Q)
    (big : 31 < Erdos151.GeneralLower.order Q) :
    18 ≤ Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.largeFloor_at_67 price h4 cap w big

example {G Q : SimpleGraph (Fin 67)}
    (price : Erdos151.GeneralLocal.LocalPriceTests 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (w : Erdos151.GeneralLower.Witness G Q)
    (proper : Erdos151.GeneralLower.order Q <
      Erdos151.GeneralLower.supportSize G) :
    Erdos151.GeneralLower.exc Q + 8 ≤
      Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.omittedGain_at_67 price h4 cap fl w proper

example {G : SimpleGraph (Fin 67)}
    (price : Erdos151.GeneralLocal.LocalPriceTests 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (bad : ¬ Erdos151.General.Colourable G)
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (small : Erdos151.GeneralLower.supportSize G ≤ 37) :
    (Erdos151.GeneralLower.supportSize G : Int) <
      2 * Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) :=
  Erdos151.GeneralLocal.transfer_at_67 price h4 cap bad fl small

example {G : SimpleGraph (Fin 67)}
    (cat : Erdos151.GeneralLocal.RoomCatalogue 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (hhi : Erdos151.GeneralContactEstimates.highCountThreshold 67 - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.roomFloor_at_67 cat h4 cap hhi

example {G : SimpleGraph (Fin 67)}
    (cat : Erdos151.GeneralLocal.RoomCatalogue 67)
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (hhi : Erdos151.GeneralContactEstimates.highCountThreshold 67 - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.fixedFloor_at_67 cat h4 cap hhi

/- ### Graph-level contact data and derived catalogues -/

example {n : Nat} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (rank : ∀ Q : SimpleGraph (Fin n), Erdos151.GeneralLower.Witness G Q →
      26 ≤ Erdos151.GeneralLower.order Q →
        Erdos151.GeneralLower.order Q ≤ 31 →
        Erdos151.GeneralLower.exc Q ≤ 18 →
      64 * (Erdos151.GeneralLower.order Q : Int) ≤
        102 * Erdos151.GeneralLower.exc Q) :
    Erdos151.GeneralLocal.PathRankContact n G :=
  Erdos151.GeneralLocal.PathRankContact.ofRank h4 cap rank

example {n : Nat} {G : SimpleGraph (Fin n)}
    (c : Erdos151.GeneralLocal.PathRankContact n G) :
    Erdos151.GeneralLower.RankBound G 26 31 18 64 102 :=
  c.toRankBound

example {n : Nat} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (floor : Erdos151.GeneralLower.OrderFloor G 27) :
    Erdos151.GeneralLocal.RoomContact n G :=
  Erdos151.GeneralLocal.RoomContact.ofFloor h4 floor

example {n : Nat} {G : SimpleGraph (Fin n)}
    (c : Erdos151.GeneralLocal.RoomContact n G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  c.toOrderFloor

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (c : Erdos151.GeneralLocal.PathRankContact n G)
    (w : Erdos151.GeneralLower.Witness G Q)
    (lo : 26 ≤ Erdos151.GeneralLower.order Q)
    (hi : Erdos151.GeneralLower.order Q ≤ 31)
    (he : Erdos151.GeneralLower.exc Q ≤ 18) :
    64 * (Erdos151.GeneralLower.order Q : Int) ≤
      102 * Erdos151.GeneralLower.exc Q :=
  c.rank Q w lo hi he

example {n : Nat} {Q : SimpleGraph (Fin n)} {co ec : Nat}
    (p : Erdos151.GeneralLocal.PathRankPriceData n Q co ec) :
    (co : Int) * Erdos151.GeneralLower.order Q ≤
      (ec : Int) * Erdos151.GeneralLower.exc Q :=
  p.rankBound

example {n : Nat} {Q : SimpleGraph (Fin n)} {co ec : Nat}
    (c : Erdos151.GeneralLocal.PathRankChargeContact n Q co ec) :
    (co : Int) * Erdos151.GeneralLower.order Q ≤
      (ec : Int) * Erdos151.GeneralLower.exc Q :=
  c.rankBound

example {n : Nat} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap n))
    (contact : ∀ Q : SimpleGraph (Fin n),
      Erdos151.GeneralLower.Witness G Q →
      26 ≤ Erdos151.GeneralLower.order Q →
      Erdos151.GeneralLower.order Q ≤ 31 →
      Erdos151.GeneralLower.exc Q ≤ 18 →
      Erdos151.GeneralLocal.PathRankChargeContact n Q 64 102) :
    Erdos151.GeneralLocal.PathRankContact n G :=
  Erdos151.GeneralLocal.PathRankContact.ofContact h4 cap contact

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (c : Erdos151.GeneralLocal.RoomContact n G)
    (w : Erdos151.GeneralLower.Witness G Q) :
    27 ≤ Erdos151.GeneralLower.order Q :=
  c.floor Q w

example {n : Nat} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (data : Erdos151.GeneralLocal.RoomFloorContact n G) :
    Erdos151.GeneralLocal.RoomContact n G :=
  Erdos151.GeneralLocal.RoomContact.ofContact h4 data

noncomputable example {n : Nat} {G : SimpleGraph (Fin n)}
    (floor : Erdos151.GeneralLower.OrderFloor G 27) :
    Erdos151.GeneralLocal.RoomFloorContact n G :=
  Erdos151.GeneralLocal.RoomFloorContact.ofFloor floor

example {n : Nat} {G : SimpleGraph (Fin n)}
    (data : Erdos151.GeneralLocal.RoomFloorContact n G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.RoomFloorContact.floor data

example {n : Nat} {Q : SimpleGraph (Fin n)}
    (rank : 3 * Erdos151.GeneralLower.twice Q ≤
      Erdos151.GeneralLocal.roomSixT Q)
    (cert : Erdos151.GeneralLocal.RoomScoreContact n Q) : False :=
  Erdos151.GeneralLocal.roomScore_contradiction rank cert

example {n : Nat} {G : SimpleGraph (Fin n)}
    (data : Erdos151.GeneralLocal.RoomFloorContact n G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.roomFloor_of_contact data

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (contact : Erdos151.GeneralLocal.PathRankContact n G)
    (w : Erdos151.GeneralLower.Witness G Q)
    (lo : 26 ≤ Erdos151.GeneralLower.order Q)
    (hi : Erdos151.GeneralLower.order Q ≤ 31)
    (he : Erdos151.GeneralLower.exc Q ≤ 18) :
    64 * (Erdos151.GeneralLower.order Q : Int) ≤
      102 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.pathRankInequality contact w lo hi he

example {G Q : SimpleGraph (Fin 67)}
    (contact : Erdos151.GeneralLocal.PathRankContact 67 G)
    (w : Erdos151.GeneralLower.Witness G Q)
    (lo : 26 ≤ Erdos151.GeneralLower.order Q)
    (hi : Erdos151.GeneralLower.order Q ≤ 31)
    (he : Erdos151.GeneralLower.exc Q ≤ 18) :
    64 * (Erdos151.GeneralLower.order Q : Int) ≤
      102 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.pathRankInequality_at_67 contact w lo hi he

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (contact : Erdos151.GeneralLocal.RoomContact n G)
    (w : Erdos151.GeneralLower.Witness G Q) :
    27 ≤ Erdos151.GeneralLower.order Q :=
  Erdos151.GeneralLocal.roomFloorInequality contact w

example {n : Nat}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      Erdos151.GeneralContactEstimates.graphCap G
        (Erdos151.GeneralContactEstimates.degreeCap n) →
      Erdos151.GeneralLocal.PathRankContact n G) :
    Erdos151.GeneralLocal.PathRankCatalogue n :=
  Erdos151.GeneralLocal.PathRankCatalogue.ofGraphContacts data

example {n : Nat}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      Erdos151.GeneralContactEstimates.graphCap G
        (Erdos151.GeneralContactEstimates.degreeCap n) →
      Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
        Erdos151.GeneralContactEstimates.graphHighCount G →
      Erdos151.GeneralLocal.RoomContact n G) :
    Erdos151.GeneralLocal.RoomCatalogue n :=
  Erdos151.GeneralLocal.RoomCatalogue.ofGraphContacts data

example {n : Nat} (a : Erdos151.GeneralLocal.Local n) :
    Erdos151.GeneralLocal.PathRankCatalogue n :=
  a.pathCertificate

example {n : Nat} (a : Erdos151.GeneralLocal.Local n) :
    Erdos151.GeneralLocal.RoomCatalogue n :=
  a.roomCertificate

noncomputable example {n : Nat}
    (pc : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      Erdos151.GeneralContactEstimates.graphCap G
        (Erdos151.GeneralContactEstimates.degreeCap n) →
      Erdos151.GeneralLocal.PathRankContact n G)
    (rc : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      Erdos151.GeneralContactEstimates.graphCap G
        (Erdos151.GeneralContactEstimates.degreeCap n) →
      Erdos151.GeneralContactEstimates.highCountThreshold n - 7 ≤
        Erdos151.GeneralContactEstimates.graphHighCount G →
      Erdos151.GeneralLocal.RoomContact n G)
    (prices : Erdos151.GeneralLocal.LocalPriceTests n)
    (o67 : n = 67 → Erdos151.Order67.Master.Local) :
    Erdos151.GeneralLocal.Local n :=
  Erdos151.GeneralLocal.Local.ofGraphContacts pc rc prices o67

example (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) :
    Erdos151.GeneralLocal.PathRankCatalogue 67 :=
  Erdos151.GeneralLocal.pathRankCatalogue_at_67 hH a

example (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) :
    Erdos151.GeneralLocal.RoomCatalogue 67 :=
  Erdos151.GeneralLocal.roomCatalogue_at_67 hH a

noncomputable example (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local)
    (price : Erdos151.GeneralLocal.LocalPriceTests 67) :
    Erdos151.GeneralLocal.Local 67 :=
  Erdos151.GeneralLocal.local_at_67_ofMaster hH a price

example (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67)) :
    Erdos151.GeneralLower.RankBound G 26 31 18 64 102 :=
  Erdos151.GeneralLocal.pathRank_at_67
    (Erdos151.GeneralLocal.pathRankCatalogue_at_67 hH a) h4 cap

example (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (hhi : Erdos151.GeneralContactEstimates.highCountThreshold 67 - 7 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralLower.OrderFloor G 27 :=
  Erdos151.GeneralLocal.roomFloor_at_67
    (Erdos151.GeneralLocal.roomCatalogue_at_67 hH a) h4 cap hhi

/- ### Cap-corrected debt, width incidence, and crossing-mark smoke tests -/

example (N : Nat) : contactCoeffD N = safeSetCap N + 4 :=
  contactCoeffD_eq_safeSetCap_add_four N

example (N : Nat) : degreeCap N = safeSetCap N := rfl

example (hH : Erdos151.H 67 = 14) (G : SimpleGraph (Fin 67))
    (active : Fin 67 → Prop) :
    graphDebt G active =
      5 * activeCount 67 active -
        ∑ v : Fin 67, if active v then (graphBareDegree G v : ℤ) else 0 :=
  graphDebt_at_67 hH G active

example (hH : Erdos151.H 67 = 14) (G : SimpleGraph (Fin 67))
    (active : Fin 67 → Prop) (v : Fin 67) :
    graphContactDebtAt G active v =
      if active v then 5 - (graphBareDegree G v : ℤ) else 0 :=
  graphContactDebtAt_at_67 hH G active v

example (N : Nat) (G : SimpleGraph (Fin N)) (active : Fin N → Prop) :
    graphMarkedExcess G active =
      graphInducedExcess G active + graphCrossingMarks G active :=
  graphMarkedExcess_eq_induced_add_crossing G active

example (hH : Erdos151.H 67 = 14) (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (active : Fin 67 → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      1206 + graphInducedExcess G active + graphCrossingMarks G active +
        2 * (∑ v : Fin 67, graphPureExcess G active v) :=
  graph_width_contact_inequality_induced_at_67 hH G h4 active

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.General.NoObstruction n :=
  inputs.noObstruction

example {n : Nat} (inputs : Erdos151.General.Inputs n) :
    Erdos151.General.NoObstruction n :=
  Erdos151.GeneralIntegration.noObstruction n inputs

example {n : Nat}
    (locData : Erdos151.GeneralLocal.Local n)
    (lower : Erdos151.GeneralLower.Lower n)
    (local28 : Erdos151.GeneralLocal28.Local28 n) :
    Erdos151.General.NoObstruction n :=
  Erdos151.GeneralNoObstruction.coreReduced n locData lower local28

example {n : Nat} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap n))
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ F : SimpleGraph (Fin n),
      Erdos151.GeneralNoObstruction.ReductionOutput G F :=
  Erdos151.GeneralNoObstruction.reduction_exists G h4 cap bad

example (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.highCountThreshold 67 - 8 = 25 ∧
      Erdos151.GeneralContactEstimates.highCountThreshold 67 + 6 = 39 ∧
      (Erdos151.GeneralLower.defaultParams 67).orderFloor + 1 = 28 ∧
      Erdos151.GeneralContactEstimates.individualWitnessFloor 67 = 28 ∧
      Erdos151.GeneralLocal28.lateFloorOrder 67 = 28 :=
  Erdos151.GeneralSpecialization67.core_bounds_at_67 hH

example (options : Erdos151.General.Inputs 67) :
    Erdos151.General.NoObstruction 67 :=
  Erdos151.GeneralSpecialization67.noObstruction67 options

example {n : Nat} {P : Erdos151.GeneralLower.FactsParams n}
    {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Erdos151.GeneralLower.Links G r}
    (sd : Erdos151.GeneralLower.StageData (P := P) L) (hn : 67 ≤ n) :
    (Erdos151.GeneralContactEstimates.contactCoeffX n : ℤ) *
        (∑ v : Fin n,
          Erdos151.GeneralContactEstimates.graphPureExcess G
            (Erdos151.GeneralLower.active G) v) +
      (Erdos151.GeneralContactEstimates.contactCoeffD n : ℤ) *
        (∑ v : Fin n,
          Erdos151.GeneralContactEstimates.graphContactDebtAt G
            (Erdos151.GeneralLower.active G) v) ≤
      (Erdos151.GeneralContactEstimates.contactRhs n : ℤ) :=
  Erdos151.GeneralNoObstruction.core_stage_contact_estimate sd hn

example {n : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    (src : Erdos151.GeneralLower.ContactSources n G r) :
    src.active = Erdos151.GeneralLower.active G :=
  src.active_eq

example (_hH : Erdos151.H 67 = 14)
    (l : Erdos151.GeneralLocal28.Local28 67)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap 67))
    (stop : Erdos151.GeneralLower.NoSigning G)
    (done : Erdos151.GeneralLower.Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : Erdos151.GeneralContactEstimates.highCountThreshold 67 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G)
    (hw : ∃ Q : SimpleGraph (Fin 67),
      Erdos151.GeneralLower.Witness G Q) :
    Erdos151.GeneralContactEstimates.graphHighCount G ≤
      Erdos151.GeneralContactEstimates.highCountThreshold 67 + 6 :=
  l.toObligations.upper h4 cap stop done bad hge hw

example (hH : Erdos151.H 67 = 14) (X D : ℤ) :
    ((contactCoeffX 67 : ℤ) * X + (contactCoeffD 67 : ℤ) * D ≤
        (contactRhs 67 : ℤ)) ↔
      (26 * X + 17 * D ≤ 2856) :=
  contact_inequality_reduces hH X D

example (hH : Erdos151.H 67 = 14) (X D : ℤ)
    (h : 26 * X + 17 * D ≤ 2856) :
    (contactCoeffX 67 : ℤ) * X + (contactCoeffD 67 : ℤ) * D ≤
      (contactRhs 67 : ℤ) :=
  contact_inequality_at_67 hH X D h

example {n : Nat} {G Q : SimpleGraph (Fin n)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (gain : Erdos151.GeneralLocal.ProperGain G)
    (low : Erdos151.GeneralLocal.Individual14 G)
    (e : Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) ≤ 20)
    (w : Erdos151.GeneralLower.Witness G Q) :
    Erdos151.GeneralLower.order Q = Erdos151.GeneralLower.supportSize G :=
  Erdos151.GeneralLocal.span fl gain low e Q w

example {G Q : SimpleGraph (Fin 67)}
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (gain : Erdos151.GeneralLocal.ProperGain G)
    (low : Erdos151.GeneralLocal.Individual14 G)
    (e : Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) ≤ 20)
    (w : Erdos151.GeneralLower.Witness G Q) :
    Erdos151.GeneralLower.order Q = Erdos151.GeneralLower.supportSize G :=
  Erdos151.GeneralLocal.span_at_67 fl gain low e Q w

example {n : Nat} {G Q : SimpleGraph (Fin n)} {Y : Fin n → Prop}
    (w : Erdos151.GeneralLower.Witness G Q)
    (s : Erdos151.GeneralLocal.Supported Q Y) :
    Erdos151.GeneralLocal.Sub Q (Erdos151.GeneralLocal.liveJ G Y) :=
  Erdos151.GeneralLocal.liveInside w s

example {G Q : SimpleGraph (Fin 67)} {Y : Fin 67 → Prop}
    (w : Erdos151.GeneralLower.Witness G Q)
    (s : Erdos151.GeneralLocal.Supported Q Y) :
    Erdos151.GeneralLocal.Sub Q (Erdos151.GeneralLocal.liveJ G Y) :=
  Erdos151.GeneralLocal.liveInside_at_67 w s

example {n : Nat} {G Q : SimpleGraph (Fin n)} {Y : Fin n → Prop}
    (h4 : G.CliqueFree 4)
    (fl : Erdos151.GeneralLower.OrderFloor G 24)
    (small : Erdos151.GeneralContactEstimates.gcount
      (Erdos151.GeneralLocal.live G Y) ≤ 37)
    (w : Erdos151.GeneralLower.Witness G Q)
    (s : Erdos151.GeneralLocal.Supported Q Y) :
    ((Erdos151.GeneralContactEstimates.gcount
        (Erdos151.GeneralLocal.live G Y) ≤
        Erdos151.GeneralLower.order Q) ∧
      Erdos151.GeneralLower.exc Q ≤
        Erdos151.GeneralLower.exc (Erdos151.GeneralLocal.liveJ G Y)) ∨
    (24 ≤ Erdos151.GeneralLower.order Q ∧
      Erdos151.GeneralLower.exc Q + 8 ≤
        Erdos151.GeneralLower.exc (Erdos151.GeneralLocal.liveJ G Y)) :=
  Erdos151.GeneralLocal.liveAlternatives h4 Y fl small w s

example {H Q R : SimpleGraph (Fin 67)}
    (floor : Erdos151.GeneralLocal.MinEight H)
    (q : Erdos151.GeneralLocal.Sub Q H)
    (r : Erdos151.GeneralLocal.Sub R H) :
    Erdos151.GeneralLocal.mass R
        (Erdos151.GeneralLocal.support Q)
        (Erdos151.GeneralLocal.complement
          (Erdos151.GeneralLocal.support Q)) ≤
      Erdos151.GeneralLower.exc H - Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.crossingCharge_at_67 floor q r

example {Q : SimpleGraph (Fin 67)} (a : Erdos151.GeneralLocal.Arrows Q)
    (k : Q.CliqueFree 4) (x : Fin 67)
    (hx : Erdos151.GeneralLocal.support Q x) :
    ∃ S : Fin 67 → Prop, Erdos151.GeneralLocal.Ring a x S :=
  Erdos151.GeneralLocal.ring_at_67 a k x hx

example {Q : SimpleGraph (Fin 67)}
    (obs : Erdos151.GeneralLocal.OrientationAtEquality Q)
    (m : Erdos151.GeneralLower.Minimal Q)
    (eq : Erdos151.GeneralLocal.triangles Q =
      Erdos151.GeneralLocal.edges Q) :
    Nonempty (Erdos151.GeneralLocal.Arrows Q) :=
  Erdos151.GeneralLocal.orientation_at_67 obs m eq

example {Q : SimpleGraph (Fin 67)} {a : Erdos151.GeneralLocal.Arrows Q}
    {x y j : Fin 67} {S B : Fin 67 → Prop}
    (r : Erdos151.GeneralLocal.Ring a x S) (hy : S y) (hj : S j)
    (fj : a.f x j = y) (bj : B j) :
    Erdos151.GeneralLocal.Shade a x y B (a.f x y) false :=
  Erdos151.GeneralLocal.shade_next_at_67 r hy hj fj bj

example {Q : SimpleGraph (Fin 67)} {a : Erdos151.GeneralLocal.Arrows Q}
    {x y z : Fin 67} {S : Fin 67 → Prop}
    (h : Erdos151.GeneralLocal.Feeds a x S y z) :
    Q.Adj x z ∧ ¬ S z :=
  Erdos151.GeneralLocal.Feeds.pos_at_67 h

example {G Q : SimpleGraph (Fin 67)}
    (t : Erdos151.GeneralLocal.Tables) (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.degreeCap 67))
    (w : Erdos151.GeneralLower.Witness G Q)
    (small : Erdos151.GeneralLower.order Q ≤ 37) :
    760 * (Erdos151.GeneralLower.order Q : Int) ≤
        1524 * Erdos151.GeneralLower.exc Q ∧
      (Erdos151.GeneralLower.order Q : Int) <
        2 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.Tables.density_at_67 t h4 cap w small

example {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (fl : Erdos151.GeneralLower.OrderFloor G 27)
    (small : Erdos151.GeneralLower.supportSize G ≤ 37)
    (t : Erdos151.GeneralLocal.Tables)
    (rank : Erdos151.GeneralLower.RankBound G 26 31 18 64 102)
    (gain : Erdos151.GeneralLocal.ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G) :
    (Erdos151.GeneralLower.supportSize G : Int) <
        2 * Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) ∧
      18 ≤ Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) ∧
      (Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) ≤ 20 →
        (∀ Q : SimpleGraph (Fin 67), Erdos151.GeneralLower.Witness G Q →
          Erdos151.GeneralLower.order Q =
            Erdos151.GeneralLower.supportSize G) ∧
        (∀ x : Fin 67, Erdos151.GeneralLower.active G x →
          Erdos151.GeneralLower.GraphColourable
            (Erdos151.GeneralLocal.inherited G (fun y => y ≠ x)))) ∧
      (Erdos151.GeneralLower.exc (Erdos151.GeneralLower.J G) ≤ 18 →
        Erdos151.GeneralLower.supportSize G ≤ 28 ∨
          32 ≤ Erdos151.GeneralLower.supportSize G) :=
  Erdos151.GeneralLocal.original_at_67 h4 fl small t rank gain bad

/- ### Generic witness-existence, cut, and ring-count discharges -/

example {n : Nat} {G : SimpleGraph (Fin n)}
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ Q : SimpleGraph (Fin n), Erdos151.GeneralLower.Witness G Q :=
  Erdos151.GeneralLower.noncolourable_iff_witness.mp bad

example {n : Nat} {G : SimpleGraph (Fin n)}
    (w : ∃ Q : SimpleGraph (Fin n), Erdos151.GeneralLower.Witness G Q) :
    ¬ Erdos151.General.Colourable G :=
  Erdos151.GeneralLower.noncolourable_iff_witness.mpr w

example {n : Nat} {G : SimpleGraph (Fin n)} {S : Fin n → Prop}
    (bad : ¬ Erdos151.GeneralLower.GraphColourable
      (Erdos151.GeneralLocal.inherited G S)) :
    ∃ Q : SimpleGraph (Fin n),
      Erdos151.GeneralLower.Witness G Q ∧
        Erdos151.GeneralLocal.Supported Q S :=
  Erdos151.GeneralLocal.noncolourable_inherited_iff.mp bad

example {G : SimpleGraph (Fin 67)} :
    ¬ Erdos151.General.Colourable G ↔
      ∃ Q : SimpleGraph (Fin 67), Erdos151.GeneralLower.Witness G Q :=
  Erdos151.GeneralLower.noncolourable_iff_witness_at_67

example {G : SimpleGraph (Fin 67)} {S : Fin 67 → Prop} :
    ¬ Erdos151.GeneralLower.GraphColourable
        (Erdos151.GeneralLocal.inherited G S) ↔
      ∃ Q : SimpleGraph (Fin 67),
        Erdos151.GeneralLower.Witness G Q ∧
          Erdos151.GeneralLocal.Supported Q S :=
  Erdos151.GeneralLocal.noncolourable_inherited_iff_at_67

example (G : SimpleGraph (Fin 67)) :
    Erdos151.GeneralLocal.InheritedWitness G :=
  Erdos151.GeneralLocal.inheritedWitness_all_at_67 G

example (G : SimpleGraph (Fin 67)) :
    Erdos151.GeneralLocal.WitnessExistence G :=
  Erdos151.GeneralLocal.witnessExistence_all_at_67 G

example {n : Nat} {G : SimpleGraph (Fin n)} :
    Erdos151.GeneralLocal.InheritedWitness G :=
  Erdos151.GeneralLocal.inheritedWitness_all G

example {n : Nat} {G : SimpleGraph (Fin n)} :
    Erdos151.GeneralLocal.WitnessExistence G :=
  Erdos151.GeneralLocal.witnessExistence_all G

example {n : Nat} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) :
    Erdos151.GeneralLocal.CutEight G :=
  Erdos151.GeneralLocal.cutEight_all h4

example {G R : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (w : Erdos151.GeneralLower.Witness G R)
    (S : Fin 67 → Prop)
    (a : ∃ x : Fin 67, Erdos151.GeneralLocal.support R x ∧ S x)
    (b : ∃ x : Fin 67, Erdos151.GeneralLocal.support R x ∧ ¬ S x) :
    8 ≤ Erdos151.GeneralLocal.mass R S
      (Erdos151.GeneralLocal.complement S) :=
  Erdos151.GeneralLocal.cutEight_free_at_67 h4 w S a b

example {Q : SimpleGraph (Fin 67)} :
    Erdos151.GeneralLocal.RingCountBound Q :=
  Erdos151.GeneralLocal.ringCountBound_all_at_67

example {Q : SimpleGraph (Fin 67)} (a : Erdos151.GeneralLocal.Arrows Q)
    (h4 : Q.CliqueFree 4) (eight : Erdos151.GeneralLocal.MinEight Q)
    (hi : ∀ x : Fin 67, Erdos151.GeneralLocal.support Q x →
      Erdos151.GeneralContactEstimates.graphDegree Q x ≤ 9)
    (both : ∀ (x y : Fin 67) (S T : Fin 67 → Prop),
      Erdos151.GeneralLocal.Ring a x S → Erdos151.GeneralLocal.Ring a y T →
      S y → T x →
        Erdos151.GeneralLocal.Paid a x S y ∨
          Erdos151.GeneralLocal.Paid a y T x) :
    2 * (Erdos151.GeneralLower.order Q : Int) ≤
      3 * Erdos151.GeneralLower.exc Q :=
  Erdos151.GeneralLocal.ring_count_at_67 a h4 eight hi both

/- ### Late-region (`Local28`) parametric smoke tests -/

example (n : Nat) : Erdos151.GeneralLocal28.LateLedger n :=
  Erdos151.GeneralLocal28.lateLedger_all n

example (n : Nat) : Erdos151.GeneralLocal28.LateCensus n :=
  Erdos151.GeneralLocal28.lateCensus_all n

example (n : Nat) : Erdos151.GeneralLocal28.LatePairs n :=
  Erdos151.GeneralLocal28.latePairs_all n

example (n : Nat) (hf : Erdos151.GeneralLocal28.LateFloor n) :
    Erdos151.GeneralLocal28.Obligations n :=
  Erdos151.GeneralLocal28.obligationsOfFloor hf

example {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap 67)) :
    Erdos151.GeneralLower.supportSize G +
      Erdos151.GeneralContactEstimates.graphHighCount G ≤ 67 :=
  Erdos151.GeneralLocal28.latePairs_at_67 h4 cap

example (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralLocal28.lateRegionSize 67 = 14 ∧
      Erdos151.GeneralLocal28.lateRegionCap 67 = 7 ∧
      Erdos151.GeneralLocal28.lateDeepCap 67 = 8 ∧
      Erdos151.GeneralLocal28.lateLinkMax 67 = 12 ∧
      Erdos151.GeneralLocal28.lateScoreLimit 67 = 28 :=
  ⟨Erdos151.GeneralLocal28.lateRegionSize_at_67 hH,
    Erdos151.GeneralLocal28.lateRegionCap_at_67 hH,
    Erdos151.GeneralLocal28.lateDeepCap_at_67 hH,
    Erdos151.GeneralLocal28.lateLinkMax_at_67 hH,
    Erdos151.GeneralLocal28.lateScoreLimit_at_67 hH⟩

example {n : Nat} {S T : Fin n → Prop} (sub : ∀ x, T x → S x) :
    Erdos151.GeneralContactEstimates.gcount
        (Erdos151.GeneralLocal28.lateDiff S T) +
      Erdos151.GeneralContactEstimates.gcount T =
    Erdos151.GeneralContactEstimates.gcount S :=
  Erdos151.GeneralLocal28.lateDiff_split sub

example {n : Nat} {Z : Fin n → Prop} {v : Fin n} (hv : Z v) :
    Erdos151.GeneralContactEstimates.gcount
        (Erdos151.GeneralLocal28.lateErase Z v) + 1 =
      Erdos151.GeneralContactEstimates.gcount Z :=
  Erdos151.GeneralLocal28.lateErase_count hv

example {G : SimpleGraph (Fin 67)} {Z W : Fin 67 → Prop}
    (sub : ∀ x, Z x → W x) :
    Erdos151.GeneralLocal28.lateBareEdges G Z ≤
      Erdos151.GeneralLocal28.lateBareEdges G W :=
  Erdos151.GeneralLocal28.lateBareEdges_mono_at_67 sub

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop} {v : Fin 67}
    (f : ¬ Erdos151.GeneralLocal28.LateBareFree G
      (Erdos151.GeneralLocal28.lateErase Z v)) :
    ∃ i j, Erdos151.GeneralLocal28.LateJointlyBare G Z i j ∧
      i ≠ v ∧ j ≠ v :=
  Erdos151.GeneralLocal28.lateAfter_at_67 f

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    (few : Erdos151.GeneralLocal28.lateBareEdges G Z ≤ 2)
    (nc : ∀ i, Z i → ¬ Erdos151.GeneralLocal28.LateBareFree G
      (Erdos151.GeneralLocal28.lateErase Z i)) :
    Erdos151.GeneralLocal28.LateMatching G Z :=
  Erdos151.GeneralLocal28.lateMatching_at_67 few nc

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    {x y z w : Fin 67}
    (d : Erdos151.GeneralContactEstimates.gcount Z =
      Erdos151.GeneralLocal28.lateRegionSize 67 + 1)
    (l : Erdos151.GeneralLocal28.lateBareEdges G Z ≤ 2)
    (c : Erdos151.GeneralLocal28.LateRegionSafeCap G Z
      (Erdos151.GeneralLocal28.lateRegionCap 67))
    (e : Erdos151.GeneralLocal28.LateJointlyBare G Z x y)
    (f : Erdos151.GeneralLocal28.LateJointlyBare G Z z w)
    (zx : z ≠ x) (wx : w ≠ x) :
    Erdos151.GeneralLocal28.LateProjection G Z x z :=
  Erdos151.GeneralLocal28.lateProject_at_67 d l c e f zx wx

example (n : Nat) (h : Erdos151.GeneralLocal28.LateLedgerTests n)
    {d : Nat} (lo : Erdos151.GeneralLocal28.lateLinkMin ≤ d)
    (hi : d ≤ Erdos151.GeneralLocal28.lateLinkMax n)
    (r : List Erdos151.GeneralLocal28.LateTicket) :
    Erdos151.GeneralLocal28.lateLocalOK h.rows h.coveredPred d r :=
  Erdos151.GeneralLocal28.LateLedgerTests.local h lo hi r

example (n : Nat) (h : Erdos151.GeneralLocal28.LateLedgerTests n)
    {d : Nat} (lo : Erdos151.GeneralLocal28.lateLinkMin ≤ d)
    (hi : d ≤ Erdos151.GeneralLocal28.lateLinkMax n)
    (r : List Erdos151.GeneralLocal28.LateTicket)
    (hs : Erdos151.GeneralLocal28.lateSmallOK h.rows.small d r)
    (h1 : Erdos151.GeneralLocal28.latePass h.rows.one d r)
    (h2 : Erdos151.GeneralLocal28.latePass h.rows.two d r)
    (h3 : Erdos151.GeneralLocal28.latePass h.rows.three d r) :
    h.coveredPred d r :=
  Erdos151.GeneralLocal28.LateLedgerTests.covered h lo hi r hs h1 h2 h3

example (c : Erdos151.GeneralLocal28.LateCensusData 67) :
    ∀ {G : SimpleGraph (Fin 67)},
      Erdos151.GeneralLocal28.LateFourteen 67 G :=
  fun {_} => Erdos151.GeneralLocal28.LateCensusData.fourteen_at_67 c

example (c : Erdos151.GeneralLocal28.LateCensusData 67)
    (p : Erdos151.GeneralLocal28.LatePairCensus 67) :
    ∀ {G : SimpleGraph (Fin 67)},
      Erdos151.GeneralLocal28.LateRegionCaps 67 G :=
  fun {_} => Erdos151.GeneralLocal28.fromTests_at_67 c p

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    (h : Erdos151.GeneralLocal28.LateFifteen 67 G)
    (h4 : G.CliqueFree 4)
    (free : Erdos151.GeneralLocal28.LateBareFree G Z)
    (cap : Erdos151.GeneralLocal28.LateRegionSafeCap G Z
      (Erdos151.GeneralLocal28.lateRegionCap 67)) :
    Erdos151.GeneralContactEstimates.gcount Z ≤
      Erdos151.GeneralLocal28.lateRegionSize 67 :=
  Erdos151.GeneralLocal28.LateFifteen.missing_at_67 h h4 free cap

example (hH : Erdos151.H 67 = 14) {G : SimpleGraph (Fin 67)} {w : Fin 67}
    (h : Erdos151.GeneralLocal28.LatePivotWindow 67 G w) :
    0 < Erdos151.GeneralLocal28.lateResidual G w :=
  Erdos151.GeneralLocal28.LatePivotWindow.residual_pos_at_67 hH h

example (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralLocal28.LateLargePivots 67 :=
  Erdos151.GeneralLocal28.lateLargePivots_at_67 hH

example (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (w : Fin 67) :
    Erdos151.GeneralLocal28.LatePivotWindow 67 G w ↔
      (Erdos151.GeneralLower.order G = 18 ∧
          Erdos151.GeneralContactEstimates.graphDegree G w = 9 ∧
          Erdos151.GeneralLocal28.lateResidual G w = 8) ∨
        (Erdos151.GeneralLower.order G = 19 ∧
          Erdos151.GeneralContactEstimates.graphDegree G w = 10 ∧
          Erdos151.GeneralLocal28.lateResidual G w = 8) ∨
        (Erdos151.GeneralLower.order G = 19 ∧
          Erdos151.GeneralContactEstimates.graphDegree G w = 9 ∧
          Erdos151.GeneralLocal28.lateResidual G w = 9) :=
  Erdos151.GeneralLocal28.latePivotWindow_at_67 hH G w

example (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (active : Fin 67 → Prop) :
    Erdos151.GeneralContactEstimates.graphWidth G +
        2 * Erdos151.GeneralContactEstimates.graphDebt G active ≤
      1206 + Erdos151.GeneralContactEstimates.graphMarkedExcess G active +
        2 * (∑ v : Fin 67,
          Erdos151.GeneralContactEstimates.graphPureExcess G active v) :=
  Erdos151.GeneralLocal28.lateWidth_bound_at_67 hH G h4 active

example (hH : Erdos151.H 67 = 14) :
    Erdos151.GeneralContactEstimates.capWidthCoeff 67 = 18 ∧
      Erdos151.GeneralContactEstimates.widthBase 67 = 1206 :=
  ⟨Erdos151.GeneralLocal28.lateWidthCoeff_at_67 hH,
    Erdos151.GeneralLocal28.lateWidthBase_at_67 hH⟩

example (hH : Erdos151.H 67 = 14)
    (hf : Erdos151.GeneralLocal28.LateFloor 67)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap 67))
    (stop : Erdos151.GeneralLower.NoSigning G)
    (done : Erdos151.GeneralLower.Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : Erdos151.GeneralContactEstimates.highCountThreshold 67 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    Erdos151.GeneralLower.OrderFloor G 28 :=
  Erdos151.GeneralLocal28.LateFloor.order_at_67 hH hf h4 cap stop done bad hge

example (hH : Erdos151.H 67 = 14)
    (hf : Erdos151.GeneralLocal28.LateFloor 67)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap 67))
    (stop : Erdos151.GeneralLower.NoSigning G)
    (done : Erdos151.GeneralLower.Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : Erdos151.GeneralContactEstimates.highCountThreshold 67 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G)
    (hw : ∃ Q : SimpleGraph (Fin 67),
      Erdos151.GeneralLower.Witness G Q) :
    Erdos151.GeneralContactEstimates.graphHighCount G ≤ 39 :=
  Erdos151.GeneralLocal28.lateUpper_at_67 hH hf h4 cap stop done bad hge hw

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    (h : Erdos151.GeneralLocal28.LateBareFree G Z) :
    Erdos151.GeneralLocal28.lateBareEdges G Z = 0 :=
  Erdos151.GeneralLocal28.lateBareEdges_eq_zero_of_bareFree_at_67 h

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop} {x y : Fin 67}
    (hx : Z x) (hy : Z y) (b : Erdos151.GeneralContactEstimates.graphBare G x y) :
    Erdos151.GeneralLocal28.lateBareEdges G
        (Erdos151.GeneralLocal28.lateErase Z x) <
      Erdos151.GeneralLocal28.lateBareEdges G Z :=
  Erdos151.GeneralLocal28.lateBareEdges_erase_lt_at_67 hx hy b

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop} {k : Nat}
    (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralLocal28.LateRegionSafeCap G Z k) (v : Fin 67) :
    Erdos151.GeneralLocal.into G Z v ≤ k :=
  Erdos151.GeneralLocal28.LateRegionSafeCap.position_at_67 h4 cap v

example (h : Erdos151.GeneralLocal28.LateLedgerTests 67) {d : Nat}
    (lo : Erdos151.GeneralLocal28.lateLinkMin ≤ d)
    (hi : d ≤ Erdos151.GeneralLocal28.lateLinkMax 67)
    (r : List Erdos151.GeneralLocal28.LateTicket)
    (hd : d ≤ 9) :
    Erdos151.GeneralLocal28.latePublish h.rows.small d r :=
  h.publish_small_at_67 lo hi r hd

example (h : Erdos151.GeneralLocal28.LateLedgerTests 67) {d : Nat}
    (lo : Erdos151.GeneralLocal28.lateLinkMin ≤ d)
    (hi : d ≤ Erdos151.GeneralLocal28.lateLinkMax 67)
    (r : List Erdos151.GeneralLocal28.LateTicket)
    (hs : Erdos151.GeneralLocal28.lateSmallOK h.rows.small d r) :
    Erdos151.GeneralLocal28.latePublish h.rows.one d r :=
  h.publish_one_at_67 lo hi r hs

example (c : Erdos151.GeneralLocal28.LateCensusData 67)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    {D : Fin 67 → Prop}
    (hD : Erdos151.GeneralContactEstimates.gcount D =
      Erdos151.GeneralLocal28.lateRegionSize 67)
    (hf : Erdos151.GeneralLocal28.LateBareFree G D)
    (hc : Erdos151.GeneralLocal28.LateRegionSafeCap G D
      (Erdos151.GeneralLocal28.lateRegionCap 67)) :
    ∃ R ∈ c.catalogue,
      Nonempty (Erdos151.GeneralLocal28.LatePanel G D R) :=
  Erdos151.GeneralLocal28.catalogue_of_census_at_67 c h4 D hD hf hc

example (c : Erdos151.GeneralLocal28.LateCensusData 67)
    {G : SimpleGraph (Fin 67)} :
    Erdos151.GeneralLocal28.LateFifteen 67 G :=
  Erdos151.GeneralLocal28.LateCensusData.fifteen_exclusion_at_67 c

example {G : SimpleGraph (Fin 67)} {w : Fin 67}
    (p : Erdos151.GeneralLocal28.LatePivotPlacement G w) :
    Erdos151.GeneralLocal28.lateRegionCap 67 + 2 ≤
      Erdos151.GeneralContactEstimates.graphDegree G w :=
  Erdos151.GeneralLocal28.LatePivotPlacement.degree_at_67 p

example (hH : Erdos151.H 67 = 14)
    (h : Erdos151.GeneralLocal28.LateScoreBound 67)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (cap : Erdos151.GeneralContactEstimates.graphCap G
      (Erdos151.GeneralContactEstimates.safeSetCap 67))
    (stop : Erdos151.GeneralLower.NoSigning G)
    (done : Erdos151.GeneralLower.Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : Erdos151.GeneralContactEstimates.highCountThreshold 67 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G)
    (Q : SimpleGraph (Fin 67)) (w : Erdos151.GeneralLower.Witness G Q) :
    28 ≤ Erdos151.GeneralLower.order Q :=
  Erdos151.GeneralLocal28.LateScoreBound.order_le_at_67 hH h h4 cap stop done
    bad hge Q w

example {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    {x y : Fin 67} (b : Erdos151.GeneralLocal28.LateJointlyBare G Z x y) :
    Erdos151.GeneralLocal28.LateJointlyBare G Z y x :=
  Erdos151.GeneralLocal28.lateTurn_at_67 b

example (hH : Erdos151.H 67 = 14)
    (k : Nat) (g : Int) (hk : k ≤ 10) (lo : 0 ≤ g) (hi : g ≤ 215) :
    (7 * (Erdos151.GeneralAllowance.massConstant 67 -
        4 * (Erdos151.GeneralAllowance.strong13Floor 13 (67 - (k + 1)) : Int)
        - Erdos151.GeneralAllowance.payPerDeletion 67 * ((k : Int) + 1) +
        2 * Erdos151.GeneralAllowance.allowance 67 k g) ≤
      3 * (Erdos151.GeneralAllowance.activeBase 67 + (k : Int)) +
        Erdos151.GeneralAllowance.widthScale 67 *
          (Erdos151.GeneralAllowance.deletionDepthBase 67 + 8 * (k : Int)) +
        7 * g -
        (if k < Erdos151.GeneralAllowance.maxDeletionDepth 67 then
            Erdos151.GeneralAllowance.cutoffHigh 67
          else Erdos151.GeneralAllowance.cutoffLow 67)) := by
  exact Erdos151.GeneralAllowance.allowance_bound_at_67 hH k g
    (by simpa [Erdos151.GeneralAllowance.maxDeletionDepth,
      Erdos151.GeneralAllowance.slackIncrement,
      Erdos151.GeneralAllowance.safeCap_at_67 hH] using hk)
    lo (by simpa [Erdos151.GeneralAllowance.maxDebt,
      Erdos151.GeneralAllowance.baseAllowance,
      Erdos151.GeneralAllowance.baseAllowanceNat,
      Erdos151.GeneralAllowance.liveSupportReserve,
      Erdos151.GeneralAllowance.safeCap_at_67 hH] using hi)

example {W U e0 e1 p : Int}
    (terminal_width : Erdos151.GeneralAllowance.TerminalWidth W e0 e1 p)
    (endpoint_price : Erdos151.GeneralAllowance.EndpointPrice W U)
    (required_payment :
      Erdos151.GeneralAllowance.RequiredPayment U e0 e1 p) : False :=
  Erdos151.GeneralAllowance.same_walk_contradiction terminal_width
    endpoint_price required_payment

example (L floor e0 e1 p : Int)
    (paid : 1336 - L ≤ 4 * floor + p)
    (floor_le : 2 * floor ≤ e0 + e1) :
    Erdos151.GeneralAllowance.RequiredPayment
      (Erdos151.GeneralAllowance.endpointUpper L) e0 e1 p :=
  Erdos151.GeneralAllowance.requiredPayment_endpointUpper_of_floor
    paid floor_le

#print axioms Erdos151.GeneralAllowance.comparison_domain_regression
#print axioms Erdos151.GeneralLower.PaidDeletion.accounting
#print axioms Erdos151.GeneralLower.PaidDeletion.conservation
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_mono
#print axioms Erdos151.GeneralLower.PaidDeletion.payment_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.stop_exists
#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_comparisons
#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_width
#print axioms Erdos151.GeneralLower.PaidDeletion.endpoint_exclusion
#print axioms Erdos151.GeneralLower.PaidDeletion.walk_at_67

#print axioms Erdos151.GeneralLower.CriticalCut.cut_eight
#print axioms Erdos151.GeneralLower.PaidDeletion.saving_zero
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_terminal_width
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_terminal_walk
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_drop_degrees
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_erase
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_accounting
#print axioms Erdos151.GeneralLower.PaidDeletion.depth_bound
#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_energy_zero
#print axioms Erdos151.GeneralLower.PaidDeletion.liveDebt_root
#print axioms Erdos151.GeneralLower.PaidDeletion.choose_min_slack
#print axioms Erdos151.GeneralLower.PaidDeletion.witnessExcessFloor_at_67
#print axioms Erdos151.GeneralLower.PaidDeletion.saving_zero_at_67
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_erase_with_extra
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_accounting_at_67
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_terminal_width_at_67

#print axioms Erdos151.GeneralLower.PaidDeletion.lost_witness_except
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_erase_of_degree_price
#print axioms Erdos151.GeneralLower.PaidDeletion.energy_erase_of_cap_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.liveDebt_erase
#print axioms Erdos151.GeneralLower.PaidDeletion.LeastSlackWalk.walk
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_paid_suffix
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_paid_walk

#print axioms Erdos151.GeneralAllowance.allowanceAt_activeBase
#print axioms Erdos151.GeneralAllowance.allowanceAt_mono
#print axioms Erdos151.GeneralAllowance.allowanceAt_step
#print axioms Erdos151.GeneralAllowance.comparisonEdgeFloor_sub
#print axioms Erdos151.GeneralAllowance.TerminalComparisonGraphs.edge_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.localDegreePrice_of_defaultFacts
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_paid_walk_at_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_widthScore_eq
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_endpoint_of_floors
#print axioms Erdos151.GeneralLower.reduced_endpoint_price_of_contact
#print axioms Erdos151.GeneralLower.PaidDeletion.comparisonTable13_at_67
#print axioms Erdos151.GeneralAllowance.endpointPrice_of_affine


#print axioms Erdos151.GeneralAllowance.ComparisonEdgeFloor.relabel
#print axioms Erdos151.GeneralLower.PaidDeletion.comparisonEdgeFloor_step
#print axioms Erdos151.GeneralLower.PaidDeletion.comparisonEdgeFloor_impossible
#print axioms Erdos151.GeneralLower.PaidDeletion.minDegreeFloor_valid
#print axioms Erdos151.GeneralLower.PaidDeletion.minDegreeFloor_reducedSeed_valid
#print axioms Erdos151.GeneralContactEstimates.graph_width_contact_identity
#print axioms Erdos151.GeneralLower.reduced_endpoint_price_widthContact
#print axioms Erdos151.GeneralLower.reduced_widthContact_identity
#print axioms Erdos151.GeneralLower.reduced_endpoint_price_of_widthSlack
#print axioms Erdos151.GeneralContactEstimates.graphCrossingMarks_le_widthSlack
#print axioms Erdos151.GeneralLower.reduced_endpoint_price_induced
#print axioms Erdos151.GeneralLower.PaidDeletion.comparison_closed_charge
#print axioms Erdos151.GeneralLower.PaidDeletion.comparison_supporting_line
#print axioms Erdos151.GeneralLower.PaidDeletion.comparisonEdgeFloor_supportingLine
#print axioms Erdos151.GeneralLower.PaidDeletion.comparisonFloor14_73

#print axioms Erdos151.GeneralAllowance.allowanceAt_le_envelope
#print axioms Erdos151.GeneralLower.graphInducedExcess_active_eq
#print axioms Erdos151.GeneralLower.contact_endpoint_of_envelope
#print axioms Erdos151.GeneralLower.PaidDeletion.cap14At85_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_small_support
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count

#print axioms Erdos151.GeneralLower.PaidDeletion.energy_erase_singleton
#print axioms Erdos151.GeneralLower.PaidDeletion.Walk.live_depth_bound
#print axioms Erdos151.GeneralLower.PaidDeletion.Walk.saturated_energy
#print axioms Erdos151.GeneralLower.PaidDeletion.Walk.saturated_witness_order
#print axioms Erdos151.GeneralLower.PaidDeletion.LeastSlackWalk.saturated_allowance
#print axioms Erdos151.GeneralLower.PaidDeletion.LeastSlackWalk.saturated_final_payment
#print axioms Erdos151.GeneralLower.PaidDeletion.comparisonFloor14_68
#print axioms Erdos151.GeneralLower.PaidDeletion.saturated85_debt_budget

#print axioms Erdos151.GeneralLower.PaidDeletion.crossing_marks_le_initial_gap
#print axioms Erdos151.GeneralLower.PaidDeletion.Walk.inactive_bare_budget
#print axioms Erdos151.GeneralLower.PaidDeletion.inactive_bare_degree_bound
#print axioms Erdos151.GeneralLower.PaidDeletion.comparison_supporting_line_with_bonus
#print axioms Erdos151.GeneralLower.PaidDeletion.comparison14_68_of_inactive_bare
#print axioms Erdos151.GeneralLower.PaidDeletion.saturated85_excluded
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_42

#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_41

#print axioms Erdos151.GeneralLower.PaidDeletion.Walk.saturated_gap_erase
#print axioms Erdos151.GeneralLower.PaidDeletion.inactiveBareLoss_erase
#print axioms Erdos151.GeneralLower.PaidDeletion.LeastSlackWalk.coupled_prefix
#print axioms Erdos151.GeneralLower.PaidDeletion.LeastSlackWalk.coupled_payment
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_40

#print axioms Erdos151.GeneralLower.PaidDeletion.Walk.liveDebt_erase_inactive
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_coupled_suffix_at_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_coupled_walk_at_floor
#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_coupled_comparison
#print axioms Erdos151.GeneralLower.PaidDeletion.coupled_relaxed_endpoint
#print axioms Erdos151.GeneralLower.PaidDeletion.coupled85_lines_valid
#print axioms Erdos151.GeneralLower.PaidDeletion.coupledPotentialRow_correct
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_27_of_scan
#print axioms Order85Numerics.Depth16.certificate
#print axioms Order85Numerics.Depth17.certificate
#print axioms Order85Numerics.Depth18.certificate
#print axioms Order85Numerics.Depth19.certificate
#print axioms Order85Numerics.Depth20.certificate
#print axioms Order85Numerics.Depth21.certificate
#print axioms Order85Numerics.Depth22.certificate
#print axioms Order85Numerics.Depth23.certificate
#print axioms Order85Numerics.Depth24.certificate
#print axioms Order85Numerics.Depth25.certificate
#print axioms Order85Numerics.Depth26.certificate
#print axioms Order85Numerics.Depth27.certificate
#print axioms Order85Numerics.Depth28.certificate
#print axioms Order85Numerics.Depth29.certificate
#print axioms Order85Numerics.Depth30.certificate
#print axioms Order85Numerics.Depth31.certificate
#print axioms Erdos151.GeneralLower.PaidDeletion.coupled85Arithmetic_of_literal
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_27

#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_coupled_comparison_sides
#print axioms Order85Numerics.High26.Depth16.certificate
#print axioms Order85Numerics.High26.Depth17.certificate
#print axioms Order85Numerics.High26.Depth18.certificate
#print axioms Order85Numerics.High26.Depth19.certificate
#print axioms Order85Numerics.High26.Depth20.certificate
#print axioms Order85Numerics.High26.Depth21.certificate
#print axioms Order85Numerics.High26.Depth22.certificate
#print axioms Order85Numerics.High26.Depth23.certificate
#print axioms Order85Numerics.High26.Depth24.certificate
#print axioms Order85Numerics.High26.Depth25.certificate
#print axioms Order85Numerics.High26.Depth26.certificate
#print axioms Order85Numerics.High26.Depth27.certificate
#print axioms Order85Numerics.High26.Depth28.certificate
#print axioms Order85Numerics.High26.Depth29.certificate
#print axioms Order85Numerics.High26.Depth30.certificate
#print axioms Order85Numerics.High26.Depth31.certificate
#print axioms Order85Numerics.High26.Depth32.certificate
#print axioms Order85Numerics.High26.Extra25.potential
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_26

#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_base_rigidity
#print axioms Erdos151.GeneralLower.PaidDeletion.terminal_base_slack

#print axioms Erdos151.GeneralLower.PaidDeletion.least_slack_le_five
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_coupled_walk_at_limit
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_24

#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_coupled_walk_with_residue
#print axioms Erdos151.GeneralLower.PaidDeletion.inactive_exact_budget
#print axioms Erdos151.GeneralLower.PaidDeletion.inactive_marked_gap
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_23
#print axioms Order85Numerics.High23.EvenTerminal.Extra22.potential

#print axioms Order85Feasibility.feasible_mono
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_coupled_walk_with_feasibility
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_high_count_19

#print axioms Order85EnergyEnvelope.allows_of_sample
#print axioms Erdos151.GeneralLower.PaidDeletion.leastSlack_priced_walk
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced85_excluded

#print axioms Order85Numerics.Cap14Band.excess_mem
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_cap14_band_excluded

#print axioms Erdos151.GeneralLower.PaidDeletion.raw_terminal_width
#print axioms Erdos151.GeneralLower.PaidDeletion.raw_width_contact_eq
#print axioms Erdos151.GeneralLower.PaidDeletion.raw_terminal_coupled_comparison_sides
#print axioms Erdos151.GeneralLower.PaidDeletion.CoreBand.core13Floor_valid
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_cap14_band_excluded_core
#print axioms Erdos151.GeneralLower.PaidDeletion.reduced_cap14_band_excluded_of_sources

#check Erdos151.GeneralLower.PaidDeletion.reduced_cap14_band_excluded_core

example {n : Nat} (lo : 85 ≤ n) (hi : n ≤ 97) (cap14 : safeSetCap n = 14) :
    Erdos151.General.NoObstruction n :=
  PaidDeletion.noObstruction_cap14_band lo hi cap14

-- Pin the quantities in the two public conclusions to their original definitions.
example (n : ℕ) : Erdos151.H n =
    sSup {k : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := rfl

example {n : ℕ} (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber =
    sInf {k : ℕ | ∃ T : Finset (Fin n),
      (∀ S : Finset (Fin n), Maximal (fun A : Finset (Fin n) => G.IsClique (A : Set (Fin n))) S ∧
        2 ≤ S.card → ∃ v ∈ S, v ∈ T) ∧ T.card = k} := rfl

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (limit : Erdos151.H n ≤ 15) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  simpa only [min_eq_right limit] using PaidDeletion.transversal_min_fifteen lo h4

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap14 : safeSetCap n = 14) (cap : graphCap G (safeSetCap n)) :
    28 * (∑ v : Fin n, graphPureExcess G (active G) v) + 18 * graphDebt G (active G) ≤
      (((n+1)*(n-27) : ℕ) : ℤ) :=
  PaidDeletion.scalar_contact_of_actual_cap lo h4 cap14 cap

example {n : ℕ} {G Q : SimpleGraph (Fin n)} (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q) :
    27 ≤ order Q ∧ 16 ≤ twice Q - 8 * (order Q : ℤ) := by
  obtain ⟨size, excess⟩ := cap14_witness_floors lo h4 cap
  exact ⟨size Q w, excess Q w⟩

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 101 ≤ n) (h4 : G.CliqueFree 4) :
    ¬ graphCap G 15 :=
  PaidDeletion.no_cap15_of_101_le lo h4

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 100 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 :=
  PaidDeletion.transversal_sixteen_of_100_le lo h4

-- The literal-cap result is independent of the unknown Ramsey number.
example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 95 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 15) : Erdos151.General.Colourable G :=
  PaidDeletion.colourable_of_cap15 lo h4 cap

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 95 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 16 (Erdos151.H n) :=
  PaidDeletion.transversal_min_sixteen lo h4

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 99 ≤ n) (tf : G.CliqueFree 3) :
    ∃ S, G.IsNIndepSet 16 S :=
  PaidDeletion.indep_sixteen_of_99_le lo tf

example {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 99 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 :=
  PaidDeletion.transversal_sixteen_of_99_le lo h4

#check PaidDeletion.Deficiency.floor49
#check PaidDeletion.sixteen_le_H_of_99_le
#print axioms PaidDeletion.Deficiency.regular40
#print axioms PaidDeletion.Deficiency.floor49
#print axioms PaidDeletion.Deficiency.floor59
#print axioms PaidDeletion.Deficiency.floor70
#print axioms PaidDeletion.Deficiency.floor84
#print axioms PaidDeletion.Deficiency.odd_impossible
#print axioms PaidDeletion.Deficiency.impossible99
#print axioms PaidDeletion.indep_sixteen_of_99_le
#print axioms PaidDeletion.sixteen_le_H_of_99_le
#print axioms PaidDeletion.no_cap15_of_99_le
#print axioms PaidDeletion.safe_sixteen_of_99_le
#print axioms PaidDeletion.transversal_sixteen_of_99_le

#check PaidDeletion.colourable_of_cap15
#check PaidDeletion.transversal_of_H_le_sixteen
#print axioms PaidDeletion.NonNeighbours.width_sum_le
#print axioms PaidDeletion.NonNeighbours.cap14_width
#print axioms PaidDeletion.NonNeighbours.impossible101
#print axioms PaidDeletion.no_cap15_of_101_le
#print axioms PaidDeletion.safe_sixteen_of_101_le
#print axioms PaidDeletion.transversal_sixteen_of_101_le
#print axioms PaidDeletion.no_cap15_of_100_le
#print axioms PaidDeletion.safe_sixteen_of_100_le
#print axioms PaidDeletion.transversal_sixteen_of_100_le
#print axioms minimal_excess_fourteen
#print axioms excess_floor_cap15
#print axioms Order27.seven_checked
#print axioms PaidDeletion.DirectBand.walk_triangle_rank
#print axioms PaidDeletion.DirectBand.walk_active_load
#print axioms PaidDeletion.DirectBand.mixed_terminal
#print axioms PaidDeletion.DirectBand.hit_at_sum
#print axioms PaidDeletion.Direct15.mix_checked
#print axioms PaidDeletion.Direct15.length_bound
#print axioms order_floor_cap15
#print axioms PaidDeletion.DirectBand.directional_repair_of
#print axioms PaidDeletion.DirectBand.reserve_erase
#print axioms PaidDeletion.DirectBand.weighted_walk
#print axioms PaidDeletion.DirectBand.WalkPrice.bound
#print axioms PaidDeletion.Direct15.price_checked
#print axioms PaidDeletion.Direct15.terminal_floor
#print axioms PaidDeletion.Direct15.endpoint_lower
#print axioms PaidDeletion.Direct15.margins_checked
#print axioms PaidDeletion.Direct15.width_upper
#print axioms PaidDeletion.colourable_of_cap15
#print axioms PaidDeletion.no_witness_of_cap15
#print axioms PaidDeletion.noObstruction_of_cap_le_fifteen
#print axioms PaidDeletion.safe_min_sixteen
#print axioms PaidDeletion.transversal_min_sixteen
#print axioms PaidDeletion.transversal_of_H_le_sixteen

#print axioms PaidDeletion.DirectBand.incidenceTest_checked
#print axioms PaidDeletion.DirectBand.scalar33_checked
#print axioms PaidDeletion.DirectBand.scalar34_checked
#print axioms PaidDeletion.DirectBand.scalar36_checked
#print axioms PaidDeletion.DirectBand.energyPrice_checked
#print axioms PaidDeletion.DirectBand.orderPrice_checked
#print axioms PaidDeletion.DirectBand.width21_checked
#print axioms PaidDeletion.DirectBand.width22_checked
#print axioms PaidDeletion.DirectBand.width23_checked
#print axioms PaidDeletion.DirectBand.width24_checked
#print axioms PaidDeletion.DirectBand.width25_checked
#print axioms PaidDeletion.DirectBand.width26_checked
#print axioms PaidDeletion.DirectBand.width28_checked
#print axioms PaidDeletion.DirectBand.edgeTest_checked
#print axioms PaidDeletion.DirectBand.endpoints_checked
#print axioms PaidDeletion.DirectBand.intrinsic_floors
#print axioms PaidDeletion.DirectBand.meeting_bound
#print axioms PaidDeletion.DirectBand.repairBill_eq
#print axioms PaidDeletion.DirectBand.directional_repair
#print axioms PaidDeletion.DirectBand.active_triangle_sum
#print axioms PaidDeletion.DirectBand.active_reserve_sum
#print axioms PaidDeletion.DirectBand.inactive_reserve_sum
#print axioms PaidDeletion.DirectBand.hit_sum
#print axioms PaidDeletion.DirectBand.debt_eq_B
#print axioms PaidDeletion.DirectBand.active_bare_lower
#print axioms PaidDeletion.DirectBand.active_bare_lower_reduced
#print axioms PaidDeletion.DirectBand.CutPrice.bound
#print axioms PaidDeletion.DirectBand.scalar_large
#print axioms PaidDeletion.DirectBand.bare_target_large
#print axioms PaidDeletion.DirectBand.scalar_contact_large
#print axioms PaidDeletion.DirectBand.energy_upper
#print axioms PaidDeletion.DirectBand.order_upper
#print axioms PaidDeletion.DirectBand.width_upper
#print axioms PaidDeletion.DirectBand.debt_erase
#print axioms PaidDeletion.DirectBand.paid_walk
#print axioms PaidDeletion.DirectBand.endpoint_lower
#print axioms PaidDeletion.DirectBand.colourable_scalar_fails
#print axioms PaidDeletion.DirectBand.exclude

#print axioms PaidDeletion.colourable_of_cap14
#print axioms PaidDeletion.no_witness_of_cap14
#print axioms PaidDeletion.reduced_cap14_band_excluded_direct
#print axioms PaidDeletion.scalar_contact_of_actual_cap
#print axioms PaidDeletion.noObstruction_of_cap_le_fourteen
#print axioms PaidDeletion.noObstruction_cap14_band
#print axioms PaidDeletion.safe_min_fifteen
#print axioms PaidDeletion.transversal_min_fifteen
#print axioms PaidDeletion.safe_cap14_band
#print axioms PaidDeletion.transversal_cap14_band

#check PaidDeletion.DirectBand.scalar_contact_large
#check PaidDeletion.colourable_of_cap14
#check PaidDeletion.noObstruction_cap14_band
#check PaidDeletion.transversal_min_fifteen
#check PaidDeletion.transversal_cap14_band
-- The intrinsic witness argument is independent of the cap-14 endpoint.
#print axioms Erdos151.Witness16.light_checked
#print axioms Erdos151.Witness16.pairs_checked
#print axioms Erdos151.Witness16.programs_checked
#print axioms Erdos151.Witness16.newClauses
#print axioms Erdos151.Witness16.screen_data
#print axioms Erdos151.Witness16.priceTests
#print axioms Erdos151.Witness16.price_reduction
#print axioms Erdos151.Witness16.light_covered
#print axioms Erdos151.Witness16.second_density
#print axioms Erdos151.Witness16.excess_sixteen
#print axioms Relabel.room
#print axioms Relabel.Labels.minimal
#print axioms Relabel.Labels.exc_eq
#print axioms Relabel.exists_copy
#print axioms minimal_excess_sixteen
#print axioms witness_excess_sixteen
#print axioms excess_sixteen_of_order_floor

#check minimal_excess_sixteen
#check witness_excess_sixteen
#check excess_sixteen_of_order_floor

-- The clipped supply already exceeds the proposed raw contact budget.
#print axioms ContactRouting.feasible_iff
#print axioms ContactRouting.sources_iff
#print axioms PaidDeletion.SafeDensity.density
#print axioms PaidDeletion.SafeDensity.degree_sum14
#print axioms PaidDeletion.DirectBand.clipped_floor
#print axioms PaidDeletion.DirectBand.floor_degree
#print axioms PaidDeletion.DirectBand.floor_over_budget
#print axioms PaidDeletion.DirectBand.raw_budget_impossible
#print axioms no_contact_sources_cap14

#check ContactRouting.sources_iff
#check PaidDeletion.DirectBand.floor_over_budget
#check no_contact_sources_cap14

-- The prescription and small-support proof have no input from the cap-14 endpoint.
#print axioms Erdos151.Prescription.node_sound
#print axioms Erdos151.Prescription.covered_all
#print axioms Erdos151.Prescription.ten_positions
#print axioms Erdos151.Prescription.sixty
#print axioms Order27.firm_mass
#print axioms Order27.no_eleven
#print axioms Order27.no_ten
#print axioms Order27.drop_all
#print axioms Order27.order_from_outcomes
#print axioms Order27.bill_of_missing
#print axioms Order27.order_of_limits
#print axioms Order27.local_comparison
#print axioms Order27.exterior_family
#print axioms Order27.Family.total
#print axioms Order27.exterior_ceiling
#print axioms Order27.limits_of_exterior
#print axioms minimal_order_or_exterior
#print axioms minimal_order_twenty_seven
#print axioms order_floor_twenty_seven
#print axioms cap14_witness_floors

#check Erdos151.Prescription.sixty
#check Order27.order_of_limits
#check Order27.limits_of_exterior
#check minimal_order_or_exterior
#check cap14_witness_floors

-- The scalar inequality now follows before applying any exclusion theorem.
#print axioms PaidDeletion.DirectBand.restrict_average
#print axioms PaidDeletion.DirectBand.single_deletion_price
#print axioms PaidDeletion.DirectBand.survives_max_weight
#print axioms PaidDeletion.DirectBand.active_energy_sixteen
#print axioms PaidDeletion.DirectBand.support_comparison
#print axioms PaidDeletion.DirectBand.supportFloor_valid
#print axioms PaidDeletion.DirectBand.supportPrice_checked
#print axioms PaidDeletion.DirectBand.support_checked
#print axioms PaidDeletion.DirectBand.price_to_scalar
#print axioms PaidDeletion.DirectBand.joint_price
#print axioms PaidDeletion.DirectBand.scalar_of_order
#print axioms PaidDeletion.DirectBand.scalar_of_energy
#print axioms PaidDeletion.DirectBand.scalar_small
#print axioms PaidDeletion.DirectBand.scalar_of_witness
#print axioms PaidDeletion.DirectBand.bare_target_of_witness
#print axioms PaidDeletion.DirectBand.scalar_iff_noncolourable

#check PaidDeletion.DirectBand.survives_max_weight
#check PaidDeletion.DirectBand.active_energy_sixteen
#check PaidDeletion.DirectBand.scalar_of_order
#check PaidDeletion.DirectBand.support_comparison
#check PaidDeletion.DirectBand.scalar_of_witness
#check PaidDeletion.DirectBand.bare_target_of_witness
#check PaidDeletion.DirectBand.scalar_iff_noncolourable
#check PaidDeletion.scalar_contact_of_actual_cap

-- Sharpness of literal-cap quantification with optional completion and retention.
#print axioms PaidDeletion.DirectBand.complete_at_H
#print axioms PaidDeletion.DirectBand.empty_retention
#print axioms PaidDeletion.DirectBand.literal_failure_iff
#print axioms PaidDeletion.DirectBand.literal_universal_iff
#check PaidDeletion.DirectBand.literal_failure_iff
#check PaidDeletion.DirectBand.literal_universal_iff

-- Literal cap fifteen at order 94 and the uniform consequence.
#check PaidDeletion.colourable_of_cap15_94
#check PaidDeletion.colourable_of_cap15_from_94
#check PaidDeletion.transversal_min_sixteen_from_94
#check PaidDeletion.transversal_of_H_le_sixteen_from_94
#print axioms PaidDeletion.DirectBand.inactive_incidence
#print axioms PaidDeletion.DirectBand.histogram94_impossible
#print axioms Order27.witness_profile
#print axioms PaidDeletion.DirectBand.profiled_walk
#print axioms PaidDeletion.Tagged.comparison_94
#print axioms PaidDeletion.DirectBand.At94.price_bound
#print axioms PaidDeletion.DirectBand.At94.margins_checked
#print axioms PaidDeletion.DirectBand.At94.exclude
#print axioms PaidDeletion.colourable_of_cap15_94
#print axioms PaidDeletion.colourable_of_cap15_from_94
#print axioms PaidDeletion.noObstruction_of_cap_le_fifteen_from_94
#print axioms PaidDeletion.safe_min_sixteen_from_94
#print axioms PaidDeletion.transversal_min_sixteen_from_94
#print axioms PaidDeletion.transversal_of_H_le_sixteen_from_94

-- Support order at host order 93, without a colourability assumption.
example {G Q : SimpleGraph (Fin 93)} (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) : 23 ≤ Erdos151.GeneralLower.order Q :=
  Order27.floor23_of_cap15 le_rfl k cap Q w

#check Order27.floor23_of_cap15
#print axioms Order27.envelope_sum
#print axioms Order27.order22_profiles
#print axioms Order27.ten_no_ten
#print axioms Order27.ten_cut_bound
#print axioms Order27.excludes_22
#print axioms Order27.floor23_of_cap15

example {G Q : SimpleGraph (Fin 93)} (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) : 24 ≤ Erdos151.GeneralLower.order Q :=
  Order27.floor24_of_cap15_from_93 le_rfl k cap Q w

#check Order27.floor24_of_cap15_from_93
#print axioms Order27.eleven_cap93
#print axioms Order27.top23_of_cap15
#print axioms Order27.Link93.verify_valid
#print axioms Order27.Link93.smallCases
#print axioms Order27.Link93.tenCases
#print axioms Order27.Link93.actual_row
#print axioms Order27.sum_links_93
#print axioms Order27.Link93.links23
#print axioms Order27.floor24_of_cap15_from_93
