import Order67IsolatedLargeHighLowGood
import Order67IntersectingLowMasks

/-! Low adjacency at a narrow grade-nine or grade-ten bare neighborhood. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A low outside the bare neighborhood which misses all its old highs must
meet one of its old lows. The adjacent lows have disjoint bare-high masks. -/
theorem isolated_large_high_old_low_disjoint_mask {I H : Finset (Fin n)} {x y : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hSize : (I.card = 9 ∧ (I ∩ H).card ≤ 3) ∨ (I.card = 10 ∧ (I ∩ H).card ≤ 5))
    (hOld : ∀ z, z ∈ I ↔ Bare G x z)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hGradeDeficit : ∀ z ∈ H, bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z))
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), OrdinaryLocal G S →
      let effective := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective))
    (hyH : y ∉ H) (hyI : y ∉ I) (hMissHigh : ∀ z ∈ I ∩ H, ¬ G.Adj y z) :
    ∃ a ∈ I \ H, G.Adj y a ∧ Disjoint (bareHighMask G H y) (bareHighMask G H a) := by
  classical
  by_contra hNo
  have hMiss : ∀ v ∈ I, ¬ G.Adj y v := by
    intro v hv hAdj
    by_cases hvH : v ∈ H
    · exact hMissHigh v (mem_inter.mpr ⟨hv, hvH⟩) hAdj
    · exact hNo ⟨v, mem_sdiff.mpr ⟨hv, hvH⟩, hAdj, disjoint_bare_high_masks_of_adj hAdj⟩
  apply isolated_large_high_no_low_append
    hH hx hSize hOld hHigh hLow hSpokes hGradeDeficit hMax hFloor hyH hyI
  intro u hu v hv hne huv
  change u ∈ insert y I at hu
  change v ∈ insert y I at hv
  rcases mem_insert.mp hu with hEq | hu
  · subst u
    rcases mem_insert.mp hv with hEq | hv
    · exact hne hEq.symm
    · exact hMiss v hv huv
  · rcases mem_insert.mp hv with hEq | hv
    · subst v
      exact hMiss u hu huv.symm
    · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩

end Erdos151.Order67
