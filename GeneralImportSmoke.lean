import GeneralN
import GeneralRecurrence
import GeneralAllowance
import GeneralContactEstimates
import GeneralIntegration
import GeneralSpecialization67
import GeneralLower
import GeneralLocal
import GeneralLocal28
import GeneralHypothesisEquivalence67

/-! Import smoke test for the general layer after the price/construction,
lower-facts, structured local, late-region, and local-density passes,
including the `GeneralLower.Lower n`, `GeneralLocal.Local n`, and
`GeneralLocal28.Local28 n` interfaces, together with the discharged
`GeneralLocal.exc_le`, `GeneralLocal.pathFloor`, and
`GeneralLocal.densityFloors` sub-obligations. -/

open Erdos151.GeneralLower
open Erdos151.GeneralContactEstimates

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
        (Erdos151.GeneralLocal.toMasterLocal a) a.density = a :=
  Erdos151.GeneralLocal.ofMasterLocal_toMasterLocal a

example (a : Erdos151.Order67.Master.Local)
    (d : Erdos151.GeneralLocal.Obligations 67) :
    Erdos151.GeneralLocal.toMasterLocal
        (Erdos151.GeneralLocal.ofMasterLocal a d) = a :=
  Erdos151.GeneralLocal.toMasterLocal_ofMasterLocal a d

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

example : Erdos151.GeneralLocal.Obligations 67 =
    Erdos151.GeneralLower.Local Erdos151.GeneralLower.factsParams67 :=
  Erdos151.GeneralLocal.obligations_at_67
