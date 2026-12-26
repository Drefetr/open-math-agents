import LoadLedger
import HostBound
import WitnessProject

/-!
The host side of the cap-21 calculation at order 179. A row of
cert.terms is (live, m, b, a, q) in the field names of CutRow.
The last field q here counts marks into the active set. The witness
order floor is a separate parameter of the ledger.
-/
namespace Erdos151.Cap21
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical

/-- Closed form of the maximum in cert.bill at C=21. The first branch
uses only one repair group. The remaining branches combine the one-
and two-group bounds with those for three, four or five groups. -/
def bill21 (d b : ℕ) : ℕ :=
  if d == 21 then 42 else
    max (966 - 44*d + (d-b-6))
      (if d == 19 then 152-2*b else if d == 18 then 234-5*b
        else if d ≤ 17 then 816-30*d-8*b else 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Check the full envelope on all 253 pairs with b ≤ d ≤ 21. -/
theorem bill21_eq {d b : ℕ} (hd : d ≤ 21) (hb : b ≤ d) :
    repairEnvelopeAt 21 d b = bill21 d b := by
  have tab : ((List.range 22).all fun i => (List.range (i+1)).all fun j =>
      decide (repairEnvelopeAt 21 i j = bill21 i j)) = true := by decide +kernel
  have row := List.all_eq_true.mp tab d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega)))

theorem covers21 : Covers 21 bill21 :=
  fun _ _ hd hb => (bill21_eq hd hb).le

noncomputable section
variable {G : SimpleGraph (Fin 179)} {F : Finset (Fin 179)}
  {k s₀ : ℕ} {p a U : ℤ}

/-- The width, reserve, excess, three contact bounds and two cancelling
flows used by cert.terms. The two inactive bounds can be priced at
a common lower bound s₀ across a block of support sizes. -/
structure Host179 (G : SimpleGraph (Fin 179)) (k s₀ : ℕ) : Prop where
  count : ∑ x, (cutRow G x).count = (supportSize G : ℤ)
  width : ∑ x, (cutRow G x).width = graphWidth G
  reserve_eq : ∑ x, (cutRow G x).reserve 21 = reserve 21 G univ
  excess : ∑ x, (cutRow G x).excess = exc (J G)
  energy : 16+8*(k:ℤ) ≤ exc (J G)
  roots : 3*(16+8*(k:ℤ)) ≤ ∑ x, (cutRow G x).activeAt bill21 179
  reverse : 0 ≤ ∑ x, (cutRow G x).inactiveAt bill21 s₀
  hits : 0 ≤ ∑ x, (cutRow G x).hitAt bill21 21 s₀
  bare : ∑ x, (cutRow G x).bareFlow = 0
  mark : ∑ x, (cutRow G x).markFlow = 0

/-- The triangle bound comes from this ledger's walk and the intrinsic
witness excess theorem. No hypothesis on the number of triangles is needed. -/
theorem host179 (l : Ledger 21 20 16 G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (en : 16+8*(k:ℤ) ≤ exc (J G)) (low : s₀ ≤ supportSize G) :
    Host179 G k s₀ := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have tri := walk_triangle_rank (β := 16) h4 l.walk (by decide) floor
  refine ⟨count_live G, width_sum G, reserve_root 21 G, excess_live G, en,
    active_reserve_sum_rank covers21 h4 cap tri, ?_, hit_at_sum covers21 h4 cap low,
    bareFlow_zero G, markFlow_zero G⟩
  apply (inactive_reserve_sum_of covers21 h4 cap).trans
  apply sum_le_sum
  intro x _
  unfold CutRow.inactiveAt CutRow.inactiveCharge
  split <;> omega

/-- Exact support size and energy floor read directly from a ledger. -/
theorem host179_actual (l : Ledger 21 20 16 G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    Host179 G k (supportSize G) := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have en := (l.route.paid.trace.floors h4 (by decide) floor).2
  rw [energy_root] at en
  exact host179 l h4 cap en le_rfl

#print axioms covers21
#print axioms host179
#print axioms host179_actual
end
end Erdos151.Cap21
