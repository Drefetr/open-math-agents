import Order67ThirteenHighTenSelectedMateDeltaFiveRootSevenSuccessorRound4
/-! The width-seven successor has only two excess units beyond four forced outsiders. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I S : Finset (Fin 67)} {y : Fin 67}
open Classical in
theorem thirteen_ten_raw73_four_forced_excess_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ A, Safe G A → A.card ≤ 13)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hLocal : OrdinaryLocal G I)
    (hRaw : (∑ t ∈ I, bareDegree G t) = 73)
    (hS3 : S.card = 3) (hSout : S ⊆ univ \ I)
    (hyI : y ∉ I) (hyS : y ∉ S) (hy7 : 7 ≤ bareContacts G I y)
    (hS3contact : ∀ t ∈ S, 3 ≤ bareContacts G I t) :
    (∑ t ∈ (univ \ I) \ insert y S, (bareContacts G I t - 2)) ≤ 2 ∧
      (∀ t ∈ (univ \ I) \ insert y S, bareContacts G I t ≤ 4) := by
  let E := univ \ I
  let D := insert y S
  let f : Fin 67 → Nat := fun t => bareContacts G I t - 2
  have hD : D ⊆ E := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact mem_sdiff.mpr ⟨ mem_univ _,hyI⟩
    · exact hSout ht
  have hFloor := effective_floor_at_local_ten hG hNo14 hI hLocal hI10
  have hRawEq := bareDegree_sum_eq_effective_add_excess hI
  change 63 ≤ ∑ t ∈ E, min (bareContacts G I t) 2 at hFloor
  change (∑ t ∈ I, bareDegree G t) = (∑ t ∈ E, min (bareContacts G I t) 2) +
    (∑ t ∈ E, f t) at hRawEq
  have hEx : (∑ t ∈ E, f t) ≤ 10 := by omega
  have hEach : ∀ t ∈ S, 1 ≤ f t := by intro t ht; have hh := hS3contact t ht; dsimp [f]; omega
  have hSumS : 3 ≤ ∑ t ∈ S, f t := by
    have hh := sum_le_sum hEach
    simpa [hS3] using hh
  have hy5 : 5 ≤ f y := by dsimp [f]; omega
  have hSumD : 8 ≤ ∑ t ∈ D, f t := by
    change 8 ≤ ∑ t ∈ insert y S, f t
    rw [sum_insert hyS]
    omega
  have hPart := sum_sdiff (f := f) hD
  have hRemain : (∑ t ∈ E \ D, f t) ≤ 2 := by omega
  refine ⟨ hRemain,?_⟩
  intro t ht
  have hh := single_le_sum (s := E \ D) (f := f) (fun _ _ => Nat.zero_le _) ht
  dsimp [f] at hh hRemain
  omega
#print axioms thirteen_ten_raw73_four_forced_excess_round4
end
end Erdos151.Order67.ElevenHighThirteen
