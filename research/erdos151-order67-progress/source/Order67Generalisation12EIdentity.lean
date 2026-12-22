import Order67BarePacking

/-! The oriented high-incidence identity `∑ E_v = 0` used by the G12 weighted count.

Write `high v` for `6 ≤ bareDegree G v`, let `t_v` be the number of high bare
neighbours of `v`, and set `E_v = t_v - (if high v then bareDegree G v else 0)`.
Counting the ordered bare incidences with a high endpoint from either end gives
`∑_v t_v = ∑_{high v} bareDegree G v`, hence `∑_v E_v = 0`. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The set of high vertices, i.e. vertices of bare degree at least six. -/
noncomputable def highSet (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => 6 ≤ bareDegree G v

/-- The number of high bare neighbours of a vertex. -/
noncomputable def highBareContacts (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact ((highSet G).filter (Bare G v)).card

/-- The indicator-weighted bare degree: `bareDegree v` at a high vertex and `0` at a low one. -/
noncomputable def highDegreeIndicator (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  if 6 ≤ bareDegree G v then bareDegree G v else 0

/-- The high-incidence imbalance `E_v = t_v - i_v b_v`. -/
noncomputable def highIncidence (G : SimpleGraph (Fin n)) (v : Fin n) : Int :=
  (highBareContacts G v : Int) - (highDegreeIndicator G v : Int)

theorem sum_highBareContacts_eq_sum_highDegreeIndicator :
    (∑ v, highBareContacts G v) = ∑ v, highDegreeIndicator G v := by
  classical
  have hleft : (∑ v, highBareContacts G v) =
      ∑ v ∈ (univ : Finset (Fin n)), bareContacts G (highSet G) v := by
    apply sum_congr rfl
    intro v _
    rfl
  have hright : (∑ v, highDegreeIndicator G v) =
      ∑ v ∈ highSet G, bareDegree G v := by
    rw [show (∑ v, highDegreeIndicator G v) =
        ∑ v ∈ (univ : Finset (Fin n)),
          (if 6 ≤ bareDegree G v then bareDegree G v else 0) by
      apply sum_congr rfl
      intro v _
      rfl]
    rw [← sum_filter]
    rfl
  have hcomm := sum_bareContacts_comm (G := G) (univ : Finset (Fin n)) (highSet G)
  rw [hleft, hcomm, hright]
  apply sum_congr rfl
  intro y _
  rfl

/-- The G12 oriented high-incidence identity. -/
theorem sum_highIncidence_eq_zero :
    (∑ v, highIncidence G v) = 0 := by
  classical
  have h := sum_highBareContacts_eq_sum_highDegreeIndicator (G := G)
  have hcast : (∑ v, (highBareContacts G v : Int)) =
      ∑ v, (highDegreeIndicator G v : Int) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, h]
  have hsplit : (∑ v, highIncidence G v) =
      (∑ v, (highBareContacts G v : Int)) -
        ∑ v, (highDegreeIndicator G v : Int) := by
    unfold highIncidence
    rw [Finset.sum_sub_distrib]
  rw [hsplit, hcast, sub_self]

#print axioms sum_highBareContacts_eq_sum_highDegreeIndicator
#print axioms sum_highIncidence_eq_zero
end Erdos151.Order67.G12
