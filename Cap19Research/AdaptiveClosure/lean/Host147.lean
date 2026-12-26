import LoadLedger
import HostBound
import WitnessProject

/-!
The host side of the cap-19 calculation at order 147. A row of
cert.terms is (live, m, b, a, q) in the field names of CutRow.
The last field q here counts marks into the active set. The witness
order floor is a separate parameter of the ledger.
-/
namespace Erdos151.Cap19
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical

/-- Closed form of the maximum in cert.bill at C=19. The first branch
uses only one repair group. The remaining branches combine the one-
and two-group bounds with those for three, four or five groups. -/
def bill19 (d b : ℕ) : ℕ :=
  if d == 19 then 38 else
    max (798 - 40*d + (d-b-6))
      (if d == 17 then 136-2*b else if d == 16 then 208-5*b
        else if d ≤ 15 then 660-27*d-7*b else 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Check the full envelope on all 210 pairs with b ≤ d ≤ 19. -/
theorem bill19_eq {d b : ℕ} (hd : d ≤ 19) (hb : b ≤ d) :
    repairEnvelopeAt 19 d b = bill19 d b := by
  have tab : ((List.range 20).all fun i => (List.range (i+1)).all fun j =>
      decide (repairEnvelopeAt 19 i j = bill19 i j)) = true := by decide +kernel
  have row := List.all_eq_true.mp tab d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega)))

theorem covers19 : Covers 19 bill19 :=
  fun _ _ hd hb => (bill19_eq hd hb).le

noncomputable section
variable {G : SimpleGraph (Fin 147)} {F : Finset (Fin 147)}
  {k s₀ : ℕ} {p a U : ℤ}

/-- The width, reserve, excess, three contact bounds and two cancelling
flows used by cert.terms. The two inactive bounds can be priced at
a common lower bound s₀ across a block of support sizes. -/
structure Host147 (G : SimpleGraph (Fin 147)) (k s₀ : ℕ) : Prop where
  count : ∑ x, (cutRow G x).count = (supportSize G : ℤ)
  width : ∑ x, (cutRow G x).width = graphWidth G
  reserve_eq : ∑ x, (cutRow G x).reserve 19 = reserve 19 G univ
  excess : ∑ x, (cutRow G x).excess = exc (J G)
  energy : 16+8*(k:ℤ) ≤ exc (J G)
  roots : 3*(16+8*(k:ℤ)) ≤ ∑ x, (cutRow G x).activeAt bill19 147
  reverse : 0 ≤ ∑ x, (cutRow G x).inactiveAt bill19 s₀
  hits : 0 ≤ ∑ x, (cutRow G x).hitAt bill19 19 s₀
  bare : ∑ x, (cutRow G x).bareFlow = 0
  mark : ∑ x, (cutRow G x).markFlow = 0

/-- The triangle bound comes from this ledger's walk and the intrinsic
witness excess theorem. No hypothesis on the number of triangles is needed. -/
theorem host147 (l : Ledger 19 20 16 G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 19)
    (en : 16+8*(k:ℤ) ≤ exc (J G)) (low : s₀ ≤ supportSize G) :
    Host147 G k s₀ := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have tri := walk_triangle_rank (β := 16) h4 l.walk (by decide) floor
  refine ⟨count_live G, width_sum G, reserve_root 19 G, excess_live G, en,
    active_reserve_sum_rank covers19 h4 cap tri, ?_, hit_at_sum covers19 h4 cap low,
    bareFlow_zero G, markFlow_zero G⟩
  apply (inactive_reserve_sum_of covers19 h4 cap).trans
  apply sum_le_sum
  intro x _
  unfold CutRow.inactiveAt CutRow.inactiveCharge
  split <;> omega

/-- Exact support size and energy floor read directly from a ledger. -/
theorem host147_actual (l : Ledger 19 20 16 G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 19) :
    Host147 G k (supportSize G) := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have en := (l.route.paid.trace.floors h4 (by decide) floor).2
  rw [energy_root] at en
  exact host147 l h4 cap en le_rfl

#print axioms covers19
#print axioms host147
#print axioms host147_actual
end
end Erdos151.Cap19
