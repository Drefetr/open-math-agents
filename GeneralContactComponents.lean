import GeneralLower

/-!
# Eliminating transfers in the contact source interface

The local price constraints allow unrestricted signed transfers on bare
edges. They are feasible exactly when demand does not exceed supply in
any component of the bare graph. This holds at any order and for integer
charges. The separate upper bound on the supply is unchanged.
-/
namespace Erdos151.GeneralLower.ContactRouting

open Finset SimpleGraph Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}

def ComponentBudget (G : SimpleGraph (Fin n)) (d : Fin n → ℤ) : Prop :=
  ∀ z, (∑ x, if (PaidDeletion.bare G).Reachable x z then d x else 0) ≤ 0

def Feasible (G : SimpleGraph (Fin n)) (d : Fin n → ℤ) : Prop :=
  ∃ q : Fin n → Fin n → ℤ, (∀ x y, q x y + q y x ≤ 0) ∧
    ∀ x, d x ≤ ∑ y, if graphBare G x y then q x y else 0

theorem necessary {d : Fin n → ℤ} (h : Feasible G d) : ComponentBudget G d := by
  obtain ⟨q,anti,localBound⟩ := h
  intro z
  let C := fun x => (PaidDeletion.bare G).Reachable x z
  let p := fun x y => if C x ∧ C y then q x y else 0
  have skew (x y) : p x y + p y x ≤ 0 := by
    unfold p
    by_cases hx : C x <;> by_cases hy : C y <;> simp [hx,hy,anti]
  refine le_trans (sum_le_sum ?_) (sum_bare_charge_nonpos G p skew)
  intro x _
  change (if C x then d x else 0) ≤ _
  by_cases hx : C x
  · rw [if_pos hx]
    apply (localBound x).trans_eq
    apply sum_congr rfl
    intro y _
    by_cases e : graphBare G x y
    · have a : (PaidDeletion.bare G).Adj x y := e
      have hy : C y := a.reachable.symm.trans hx
      simp [e,p,hx,hy]
    simp [e]
  simp [hx,p]

/-- Send an integer along a bare path. Every intermediate vertex has
zero net change. -/
private theorem route (reach : (PaidDeletion.bare G).Reachable x y) (d : ℤ) :
    ∃ q : Fin n → Fin n → ℤ, (∀ i j, q i j + q j i = 0) ∧
      (∀ i j, ¬ graphBare G i j → q i j = 0) ∧
      (∀ i, (∑ j, q i j) = (if i = x then d else 0) - (if i = y then d else 0)) := by
  rw [reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact ⟨fun _ _ => 0,by simp⟩
  | @tail u v _ edge ih =>
    obtain ⟨q,skew,off,row⟩ := ih
    let t := fun i j => if i = u then (if j = v then d else 0) else 0
    refine ⟨fun i j => q i j + t i j - t j i,?_,?_,?_⟩
    · intro i j
      dsimp only
      have := skew i j
      omega
    · intro i j none
      have h : i = u → j ≠ v := by rintro rfl rfl; exact none edge
      have g : j = u → i ≠ v := by rintro rfl rfl; exact none edge.symm
      dsimp only
      rw [off i j none]
      unfold t
      split_ifs <;> omega
    · intro i
      rw [sum_sub_distrib,sum_add_distrib,row]
      have f : (∑ j, t i j) = if i = u then d else 0 := by
        by_cases eq : i = u <;> simp [t,eq]
      have g : (∑ j, t j i) = if i = v then d else 0 := by simp [t]
      rw [f,g]
      omega

/-- Choose one representative per component and sum the routes from
all vertices to their representatives. The extra supply, if any, is
left at the representative. -/
theorem sufficient {d : Fin n → ℤ} (h : ComponentBudget G d) :
    ∃ q : Fin n → Fin n → ℤ, (∀ i j, q i j + q j i = 0) ∧
      ∀ i, d i ≤ ∑ j, if graphBare G i j then q i j else 0 := by
  let H := PaidDeletion.bare G
  let root (x) := Quot.out (H.connectedComponentMk x)
  have path (x) : H.Reachable x (root x) :=
    ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk x)).symm
  have hold (z) : (∑ x, if root x = z then d x else 0) ≤ 0 := by
    by_cases used : ∃ i, root i = z
    · obtain ⟨i,rfl⟩ := used
      have eq (x) : root x = root i ↔ H.Reachable x i := by
        constructor
        · intro e
          have p := path x
          rw [e] at p
          exact p.trans (path i).symm
        exact fun p => congrArg Quot.out (ConnectedComponent.sound p)
      simpa only [eq,H] using h i
    push Not at used
    simp [used]
  choose q skew off row using fun x => route (G := G) (path x) (d x)
  refine ⟨fun i j => ∑ x, q x i j,?_,?_⟩
  · intro i j
    rw [← sum_add_distrib]
    simp [skew]
  intro i
  have hide (j) : (if graphBare G i j then ∑ x, q x i j else 0) = ∑ x, q x i j := by
    by_cases e : graphBare G i j
    · simp [e]
    simp [e,fun x => off x i j e]
  simp_rw [hide]
  rw [sum_comm]
  simp_rw [row]
  rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_univ i)]
  have sign := hold i
  simp_rw [eq_comm (a := i)]
  omega

theorem feasible_iff {d : Fin n → ℤ} : Feasible G d ↔ ComponentBudget G d := by
  refine ⟨necessary,fun h => ?_⟩
  obtain ⟨q,eq,price⟩ := sufficient h
  exact ⟨q,fun i j => le_of_eq (eq i j),price⟩


noncomputable def residual (G : SimpleGraph (Fin n)) (x : Fin n) : ℤ :=
  (contactCoeffX n : ℤ) * graphPureExcess G (active G) x +
  (contactCoeffD n : ℤ) * graphContactDebtAt G (active G) x -
    (graphContactFloorSum G x + graphContactFuelSum G x)

/-- With the cap and K₄-freeness fixed, these are exactly the two
inequalities left by the original ContactSources structure. Neither the
choice of retained links nor completion enters the equivalence. -/
theorem sources_iff (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n))
    (r : Fin n → ℕ) :
    Nonempty (ContactSources n G r) ↔
      ComponentBudget G (residual G) ∧
        (∑ x, (graphContactFloorSum G x + graphContactFuelSum G x)) ≤ (contactRhs n : ℤ) := by
  constructor
  · rintro ⟨data⟩
    refine ⟨necessary ⟨data.charge,data.charge_antisymm,?_⟩,data.total_budget⟩
    intro x
    have h := data.local_price x
    rw [data.active_eq] at h
    unfold residual
    exact sub_le_iff_le_add'.mpr h
  rintro ⟨budget,total⟩
  obtain ⟨q,eq,h⟩ := sufficient budget
  refine ⟨⟨active G,rfl,q,cap,?_,?_,fun i j => le_of_eq (eq i j),total⟩⟩
  · intro v hv
    apply (active_degree_J h4 hv).trans
    unfold graphDegree graphMarkedDegree gcount graphSupport
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  · exact fun x => sub_le_iff_le_add'.mp (h x)

end Erdos151.GeneralLower.ContactRouting
