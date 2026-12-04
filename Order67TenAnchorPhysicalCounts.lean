import Mathlib.Algebra.BigOperators.Fin
import Order67TenAnchorResidueBudget

/-! Convert numerical profile counts back into physical private-group sizes. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem ten_anchor_group_count_eq_physical {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (j : Fin 5) :
    tenAnchorGroupCount I (tenAnchorPrivateSize G I) j =
      (I.filter fun a => (privateGroup (G := G) I a).card = j.val).card := by
  unfold tenAnchorGroupCount
  congr 1
  ext a
  simp only [mem_filter, Fin.ext_iff]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, (ten_anchor_private_size_eq hNo14 hI hSize ha).symm.trans h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, (ten_anchor_private_size_eq hNo14 hI hSize ha).trans h⟩

theorem ten_anchor_group_size_from_nonzero_counts {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (allowed : Finset (Fin 5)) (hNonzero : ∀ j ∉ allowed, tenAnchorGroupCount I (tenAnchorPrivateSize G I) j = 0)
    {a : Fin 67} (ha : a ∈ I) : tenAnchorPrivateSize G I a ∈ allowed := by
  by_contra hNot
  have hCount := hNonzero _ hNot
  have hPos : 0 < tenAnchorGroupCount I (tenAnchorPrivateSize G I) (tenAnchorPrivateSize G I a) :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  omega

theorem ten_anchor_sum_private_size_weights {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (weight : Nat → Nat) :
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      weight 0 * c 0 + weight 1 * c 1 + weight 2 * c 2 + weight 3 * c 3 + weight 4 * c 4 := by
  have hSum : (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      ∑ a ∈ I, weight (tenAnchorPrivateSize G I a).val := by
    apply sum_congr rfl
    intro a ha
    rw [ten_anchor_private_size_eq hNo14 hI hSize ha]
  rw [hSum, ← sum_fiberwise' I (tenAnchorPrivateSize G I) (fun j => weight j.val)]
  simp [tenAnchorGroupCount, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

end Erdos151.Order67
