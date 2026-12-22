import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkLowSupportRound4
/-! A width-six raw-72 swap with a full-column new mate leaves three excess units. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {v m : Fin 67}
open Classical in
theorem thirteen_ten_raw72_root_and_full_column_excess_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ A, Safe G A → A.card ≤ 13)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hLocal : OrdinaryLocal G I)
    (hRaw : (∑ t ∈ I, bareDegree G t) = 72)
    (hvI : v ∉ I) (hmI : m ∉ I) (hvm : v ≠ m)
    (hv7 : 7 ≤ bareContacts G I v) (hm3 : 3 ≤ bareContacts G I m) :
    (∑ t ∈ (univ \ I) \ ({v,m} : Finset (Fin 67)), (bareContacts G I t - 2)) ≤ 3 := by
  let E := univ \ I
  let B := ({v,m} : Finset (Fin 67))
  let f : Fin 67 → Nat := fun t => bareContacts G I t - 2
  have hSub : B ⊆ E := by
    intro t ht
    simp only [B,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _,hvI⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,hmI⟩
  have hFloor := effective_floor_at_local_ten hG hNo14 hI hLocal hI10
  have hRawEq := bareDegree_sum_eq_effective_add_excess hI
  change 63 ≤ ∑ t ∈ E, min (bareContacts G I t) 2 at hFloor
  change (∑ t ∈ I, bareDegree G t) =
    (∑ t ∈ E, min (bareContacts G I t) 2) + (∑ t ∈ E, f t) at hRawEq
  have hEx : (∑ t ∈ E, f t) ≤ 9 := by omega
  have hPair : (∑ t ∈ B, f t) = f v + f m := by
    change (∑ t ∈ insert v {m}, f t) = _
    rw [sum_insert (by simp [hvm]),sum_singleton]
  have hPart := sum_sdiff (f := f) hSub
  have hv5 : 5 ≤ f v := by dsimp [f]; omega
  have hm1 : 1 ≤ f m := by dsimp [f]; omega
  change (∑ t ∈ E \ B, f t) ≤ 3
  omega
#print axioms thirteen_ten_raw72_root_and_full_column_excess_round4
end
end Erdos151.Order67.ElevenHighThirteen
