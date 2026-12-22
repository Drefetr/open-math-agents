import Order67ThirteenHighTenNinePivotWidth

/-! A joint score with three copies of grade bonus and two copies of ordinary low contacts. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem nine_complement_double_score {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10)
    (hb : 6 ≤ bareDegree G x) (hTop : bareDegree G x ≤ 9)
    (hPos : 1 ≤ bareContacts G H x) (hThree : bareContacts G H x ≤ 3)
    (hStrong : bareContacts G H x ≤ 2 → ∀ T ⊆ nonbareOrdinary G x ∩ lows H,
      G.IsIndepSet T → bareDegree G x + T.card ≤ 8) :
    3*(bareDegree G x-5) + 2*(ordinaryContacts G (lows H) x-purity G x) ≤
      23 + (if 3 ≤ bareContacts G H x then 1 else 0) := by
  let b := bareDegree G x
  let a := bareContacts G H x
  let k := if a ≤ 2 then 8 else 9
  have hD := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) x
  have hA (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x) (hi : G.IsIndepSet T) : T.card ≤ 10-b := by
    have := independent_extras_grade_budget ha hi hT
    dsimp [b]
    omega
  have hBudget (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x ∩ lows H) (hi : G.IsIndepSet T) :
      b + T.card ≤ k := by
    by_cases hh : a ≤ 2
    · simpa [k,hh,b] using hStrong hh T hT hi
    · simpa [k,hh,b] using thin_nonbare_low_extra_budget ctx ha hb hThree hi hT
  have hL (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x ∩ lows H) (hi : G.IsIndepSet T) :
      T.card ≤ k-b := by have := hBudget T hT hi; omega
  have hK : k ≤ 9 := by dsimp [k]; split <;> decide
  have hMax : b ≤ k := by simpa using hBudget ∅ (empty_subset _) (by simp)
  change 6 ≤ b at hb
  change b ≤ 9 at hTop
  change 1 ≤ a at hPos
  change a ≤ 3 at hThree
  have hSc := (degree_refinement ctx.fourFree hD (by omega : 10-b ≤ 4)
    (by omega : k-b ≤ 4) hA hL).2
  change ordinaryContacts G (lows H) x-purity G x ≤ min
    (min 13 (b+nonbareRamseyCap (10-b))-(if 10-b=0 then 1 else 0)) (b+nonbareRamseyCap (k-b))-a at hSc
  change 3*(b-5)+2*(ordinaryContacts G (lows H) x-purity G x) ≤ 23+(if 3≤a then 1 else 0)
  have hCasesA : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hCasesB : b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases hCasesA with h|h|h <;> rcases hCasesB with g|g|g|g <;>
    simp [k,h,g,nonbareRamseyCap] at hSc hMax ⊢ <;> omega

#print axioms nine_complement_double_score
end Erdos151.Order67.RankTenJoint
