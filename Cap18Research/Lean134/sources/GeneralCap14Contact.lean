import HostBasics
import GeneralWitnessDegree
import GeneralCap14Prices
import Order67G11CoreCharge

/-!
Ambient degree partition, safety and the marked-degree dichotomy.
Only the optional reduced-host incidence estimate uses the dichotomy.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G : SimpleGraph (Fin n)} {v x y : Fin n}

def pures (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => graphMarkedDegree G v = 0)

@[simp] theorem mem_pures : v ∈ pures G ↔ graphMarkedDegree G v = 0 := by
  simp [pures]

theorem bare_flip (h : Bare G v x) : Bare G x v := graphBare_symm G h

theorem pure_bare (hv : v ∈ pures G) (e : G.Adj v x) : Bare G v x := by
  refine ⟨e,fun h => ?_⟩
  have pos : 0 < graphMarkedDegree G v := by
    unfold graphMarkedDegree gcount graphSupport
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e,h⟩⟩
  exact pos.ne' (mem_pures.mp hv)

theorem split (G : SimpleGraph (Fin n)) (v : Fin n) :
    graphMarkedDegree G v + bareDegree G v = G.degree v := by
  rw [← degree_eq]
  exact graphDegree_split G v

theorem cap_finset {C : Nat} (cap : graphCap G C) (T : Finset (Fin n))
    (hs : Safe G T) : T.card ≤ C := by
  have safe : graphSafe G (· ∈ T) :=
    ⟨fun a ha b hb c hc e => hs.1 a ha b hb c hc ⟨e.1,e.2.2.symm,e.2.1⟩,hs.2⟩
  have h := cap _ safe
  simpa [gcount,graphSupport] using h

theorem degree_cap {C : Nat} (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin n) :
    G.degree v ≤ C := by
  rw [← degree_eq]
  exact graphDegree_le_of_cap h4 cap v


end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
