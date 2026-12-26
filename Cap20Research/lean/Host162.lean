import LoadLedger
import HostBound
import WitnessProject

/-!
The host side of the cap-20 calculation at order 162. A row of
cert.terms is (live, m, b, a, q) in the field names of CutRow.
The last field q here counts marks into the active set. The witness
order floor is a separate parameter of the ledger.
-/
namespace Erdos151.Cap20
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical

/-- Closed form of the maximum in cert.bill at C=20. The first branch
uses only one repair group. The remaining branches combine the one-
and two-group bounds with those for three, four or five groups. -/
def bill20 (d b : ℕ) : ℕ :=
  if d == 20 then 40 else
    max (880 - 42*d + (d-b-6))
      (if d == 18 then 144-2*b else if d == 17 then 221-5*b
        else if d ≤ 16 then 736-28*d-8*b else 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Check the full envelope on all 231 pairs with b ≤ d ≤ 20. -/
theorem bill20_eq {d b : ℕ} (hd : d ≤ 20) (hb : b ≤ d) :
    repairEnvelopeAt 20 d b = bill20 d b := by
  have tab : ((List.range 21).all fun i => (List.range (i+1)).all fun j =>
      decide (repairEnvelopeAt 20 i j = bill20 i j)) = true := by decide +kernel
  have row := List.all_eq_true.mp tab d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega)))

theorem covers20 : Covers 20 bill20 :=
  fun _ _ hd hb => (bill20_eq hd hb).le

noncomputable section
variable {G : SimpleGraph (Fin 162)} {F : Finset (Fin 162)}
  {k s₀ : ℕ} {p a U : ℤ}

/-- The width, reserve, excess, three contact bounds and two cancelling
flows used by cert.terms. The two inactive bounds can be priced at
a common lower bound s₀ across a block of support sizes. -/
structure Host162 (G : SimpleGraph (Fin 162)) (k s₀ : ℕ) : Prop where
  count : ∑ x, (cutRow G x).count = (supportSize G : ℤ)
  width : ∑ x, (cutRow G x).width = graphWidth G
  reserve_eq : ∑ x, (cutRow G x).reserve 20 = reserve 20 G univ
  excess : ∑ x, (cutRow G x).excess = exc (J G)
  energy : 16+8*(k:ℤ) ≤ exc (J G)
  roots : 3*(16+8*(k:ℤ)) ≤ ∑ x, (cutRow G x).activeAt bill20 162
  reverse : 0 ≤ ∑ x, (cutRow G x).inactiveAt bill20 s₀
  hits : 0 ≤ ∑ x, (cutRow G x).hitAt bill20 20 s₀
  bare : ∑ x, (cutRow G x).bareFlow = 0
  mark : ∑ x, (cutRow G x).markFlow = 0

/-- The triangle bound comes from this ledger's walk and the intrinsic
witness excess theorem. No hypothesis on the number of triangles is needed. -/
theorem host162 (l : Ledger 20 20 16 G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 20)
    (en : 16+8*(k:ℤ) ≤ exc (J G)) (low : s₀ ≤ supportSize G) :
    Host162 G k s₀ := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have tri := walk_triangle_rank (β := 16) h4 l.walk (by decide) floor
  refine ⟨count_live G, width_sum G, reserve_root 20 G, excess_live G, en,
    active_reserve_sum_rank covers20 h4 cap tri, ?_, hit_at_sum covers20 h4 cap low,
    bareFlow_zero G, markFlow_zero G⟩
  apply (inactive_reserve_sum_of covers20 h4 cap).trans
  apply sum_le_sum
  intro x _
  unfold CutRow.inactiveAt CutRow.inactiveCharge
  split <;> omega

/-- Exact support size and energy floor read directly from a ledger. -/
theorem host162_actual (l : Ledger 20 20 16 G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 20) :
    Host162 G k (supportSize G) := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have en := (l.route.paid.trace.floors h4 (by decide) floor).2
  rw [energy_root] at en
  exact host162 l h4 cap en le_rfl

#print axioms covers20
#print axioms host162
#print axioms host162_actual
end
end Erdos151.Cap20
