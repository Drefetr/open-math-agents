import Order67PEmptyEightZeroPairCentres
import Order67PEmptyEightZeroPairK6NonbareDE
import Order67PEmptyEightZeroPairK6ParentExtract

/-! Final composition for the nonbare singleton-center case. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_single_centers_finish
    {G : SimpleGraph (Fin 67)} {H Jd L : Finset (Fin 67)}
    {d a e x A : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hU : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ z ∈ L, z ≠ d ∧ z ≠ a ∧ z ≠ e ∧ z ≠ x)
    (hShape : bareRemainingExcess G H Jd d = 0 ∧ e ∈ Jd ∧ x ∈ Jd ∧
      L ⊆ Jd)
    (hdH : d ∈ H) (hdOmit : d ∉ Jd) (hJd : G.IsIndepSet Jd)
    (hAx : Bare G A x) (hAa : Bare G A a) (hAH : A ∈ H)
    (hAoutside : A ∉ H.filter (fun z => spokes G H z = 8))
    (hNoK5 : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J →
      A ∈ J → x ∉ J → J.card = 12 → (J ∩ H).card = 7 →
      bareContacts G (J \ H) x = 5 →
      (J ∩ H.filter (fun z => spokes G H z = 8)).card ≠ 5) : False := by
  have hxa : x ≠ a := Ne.symm haNeX
  exact zero_pair_nonbare_single_centers_second_terminal_contradiction
    hG hNo14 hH hLow hSpokes hAlpha hP hU hUcard
    hdNeA hdNeE hdNeX haNeE haNeX heNeX
    hLavoid
    hShape hdH hdOmit hJd hAx hAa hxa hAH hAoutside hNoK5

#print axioms zero_pair_nonbare_single_centers_finish
end Erdos151.Order67.ThirteenHighThirteen
