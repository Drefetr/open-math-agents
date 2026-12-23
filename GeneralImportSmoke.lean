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
lower-facts, structured local, and structured late-region generalization
passes, including the `GeneralLower.Lower n`, `GeneralLocal.Local n`, and
`GeneralLocal28.Local28 n` interfaces. -/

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
    (lo : P.orderFloor - 1 ≤ graphHighCount G) :
    P.supportFloor + 6 ≤ graphHighCount G :=
  lower33 a l b stop done lo

example {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (l : Lower 67)
    (b : Bad G) (stop : NoSigning G) (done : Complete G)
    (lo : 26 ≤ graphHighCount G) :
    33 ≤ graphHighCount G :=
  lower33_at_67 a l b stop done lo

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
    (lo : (defaultParams n).orderFloor - 1 ≤
      Erdos151.GeneralContactEstimates.graphHighCount G) :
    (defaultParams n).supportFloor + 6 ≤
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
