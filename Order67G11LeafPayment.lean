import Order67G11LeafBase
import Order67G11LivePool

/-! Changes in the live pool's bare-degree shortfall and in the
comparison bound when one live vertex is removed. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R A : Finset (Fin n)} {x : Fin n} {k : Nat}

noncomputable def liveDebt (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  ∑ y ∈ live G R, (5 - residualBare G R y)

theorem liveDebt_univ (G : SimpleGraph (Fin n)) :
    liveDebt G univ = poolShortfall G := rfl

theorem live_cost_le (hd : ∀ v, G.degree v ≤ 13) (_hx : x ∈ live G R) :
    insideMarked G (live G R) x - 8 ≤ 5 - residualBare G R x ∧
    5 - residualBare G R x ≤ 5 := by
  have h := insideMarked_mono G (subset_univ (live G R)) x
  rw [insideMarked_univ] at h
  have := bare_partition G R x
  have := hd x
  omega

theorem liveDebt_step (hd : ∀ v, G.degree v ≤ 13) (hx : x ∈ live G R) :
    liveDebt G (R.erase x) + 2*(5-residualBare G R x) ≤ liveDebt G R + 5 := by
  let f := fun y => 5 - residualBare G R y
  have kept : live G (R.erase x) ⊆ (live G R).erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp (live_subset G _ hy)).1,
      live_mono G (erase_subset _ _) hy⟩
  have le (y) : 5-residualBare G (R.erase x) y ≤ f y + if Bare G x y then 1 else 0 := by
    have diff : residualBare G R y =
        residualBare G (R.erase x) y + if Bare G x y then 1 else 0 := by
      have sym : Bare G x y ↔ Bare G y x :=
        ⟨fun h => ⟨h.1.symm,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩,
         fun h => ⟨h.1.symm,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩⟩
      unfold residualBare
      rw [card_filter,card_filter,← add_sum_erase _ _ (live_subset G R hx),sym,add_comm]
    unfold f
    omega
  have h := sum_le_sum (s:=live G (R.erase x)) (fun y _ => le y)
  rw [sum_add_distrib,← card_filter] at h
  have prior := sum_le_sum_of_subset_of_nonneg (f:=f) kept (fun _ _ _ => Nat.zero_le _)
  have loss : ((live G (R.erase x)).filter (Bare G x)).card ≤ residualBare G R x :=
    card_le_card (filter_subset_filter _ ((live_subset G _).trans (erase_subset _ _)))
  have part := add_sum_erase (live G R) f hx
  change f x + _ = liveDebt G R at part
  have paid := h.trans (Nat.add_le_add prior loss)
  change liveDebt G (R.erase x) ≤ _ at paid
  change 5-residualBare G R x + _ = _ at part
  have := live_low hd hx
  have := bare_partition G R x
  omega

theorem leafPrice_step (hx : x ∈ live G R) (sub : quiet G ⊆ R) :
    3*residualW G (R.erase x) + leafWidth G R +
        3*(36-4*(5-residualBare G R x)+(insideMarked G (live G R) x-8)) ≤
      3*residualW G R + leafWidth G (R.erase x) := by
  have marked := leafWidth_erase_live hx sub
  have ord := insideMarked_mono G (live_subset G R) x
  have lower := live_degree hx
  have step := residualW_step G R (live_subset G R hx)
  rw [induced_partition] at step
  unfold residualBare at *
  omega

#print axioms liveDebt_step
#print axioms leafPrice_step
end Erdos151.Order67.G11Core
