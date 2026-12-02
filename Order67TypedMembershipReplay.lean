import Order67MembershipReplay
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Defs

/-! Completeness of the outer type loop in the membership-column replay. -/

namespace Erdos151.Order67

/-- Later types reserve one slot per occurrence in their largest row. -/
def reservedColumnSlots {I K : Type*} [Fintype I]
    (quota : K → I → ℕ) (kinds : List K) : ℕ :=
  (kinds.map fun k => Finset.univ.sup (quota k)).sum

def typedColumnSlots {C K : Type*} (cols : K → List C) (kinds : List K) : ℕ :=
  (kinds.map fun k => (cols k).length).sum

def typedColumnSpending {C J K : Type*} (spend : K → C → J → Bool)
    (cols : K → List C) (kinds : List K) (j : J) : ℕ :=
  (kinds.map fun k => columnCount (fun c => spend k c j) (cols k)).sum

private theorem reservedColumnSlots_le {C I K : Type*} [Fintype I]
    {hit : C → I → Bool} {quota : K → I → ℕ} {cols : K → List C} {kinds : List K}
    (rows : ∀ k ∈ kinds, ∀ i, columnCount (fun c => hit c i) (cols k) = quota k i) :
    reservedColumnSlots quota kinds ≤ typedColumnSlots cols kinds := by
  induction kinds with
  | nil => simp [reservedColumnSlots, typedColumnSlots]
  | cons k ks ih =>
      have head : Finset.univ.sup (quota k) ≤ (cols k).length :=
        Finset.sup_le fun i _ => by
          rw [← rows k (by simp) i]
          exact List.length_filter_le _ _
      have tail : reservedColumnSlots quota ks ≤ typedColumnSlots cols ks :=
        ih (fun q hq => rows q (List.mem_cons_of_mem k hq))
      exact Nat.add_le_add head tail

/-- An outer replay trace with exact final slot and pair budgets. Its input type
order is fixed, and its lists of columns are in that same order. -/
inductive TypedColumnReplay {C I J K : Type*} [LinearOrder C] [Fintype I]
    (valid : K → C → Prop) (hit : C → I → Bool) (spend : K → C → J → Bool)
    (start : C) (quota : K → I → ℕ) :
    List K → ℕ → (J → ℕ) → List (List C) → ℕ → (J → ℕ) → Prop where
  | done {fuel cap} :
      TypedColumnReplay valid hit spend start quota [] fuel cap [] fuel cap
  | step {k ks fuel cap head tail finalFuel finalCap}
      (fits : head.length + reservedColumnSlots quota ks ≤ fuel)
      (headTrace : ColumnReplay (valid k) hit (spend k) start
        (fuel - reservedColumnSlots quota ks) (quota k) cap head)
      (tailTrace : TypedColumnReplay valid hit spend start quota ks (fuel - head.length)
        (fun j => cap j - columnCount (fun c => spend k c j) head) tail finalFuel finalCap) :
      TypedColumnReplay valid hit spend start quota (k :: ks) fuel cap (head :: tail)
        finalFuel finalCap

/-- Feasible per-type column lists have an outer replay trace preserving the
multiset of columns at every type and leaving the exact unused budgets. -/
theorem exists_typed_column_replay {C I J K : Type*} [LinearOrder C] [Fintype I]
    {valid : K → C → Prop} {hit : C → I → Bool} {spend : K → C → J → Bool}
    {start : C} {quota : K → I → ℕ} {cols : K → List C} {kinds : List K}
    {fuel : ℕ} {cap : J → ℕ}
    (legal : ∀ k ∈ kinds, ∀ c ∈ cols k, valid k c ∧ start ≤ c ∧ ∃ i, hit c i = true)
    (rows : ∀ k ∈ kinds, ∀ i, columnCount (fun c => hit c i) (cols k) = quota k i)
    (fits : typedColumnSlots cols kinds ≤ fuel)
    (pairs : ∀ j, typedColumnSpending spend cols kinds j ≤ cap j) :
    ∃ out : List (List C),
      List.Forall₂ (fun ran original => ran.Perm original ∧ ran.Pairwise (· ≤ ·))
        out (kinds.map cols) ∧
      TypedColumnReplay valid hit spend start quota kinds fuel cap out
        (fuel - typedColumnSlots cols kinds)
        (fun j => cap j - typedColumnSpending spend cols kinds j) := by
  induction kinds generalizing fuel cap with
  | nil =>
      exact ⟨[], .nil, by simpa [typedColumnSlots, typedColumnSpending] using
        (TypedColumnReplay.done (valid := valid) (hit := hit) (spend := spend)
          (start := start) (quota := quota) (fuel := fuel) (cap := cap))⟩
  | cons k ks ih =>
      have tailRows : ∀ q ∈ ks, ∀ i, columnCount (fun c => hit c i) (cols q) = quota q i :=
        fun q hq => rows q (List.mem_cons_of_mem k hq)
      have reserve := reservedColumnSlots_le tailRows
      change (cols k).length + typedColumnSlots cols ks ≤ fuel at fits
      have headFits : (cols k).length ≤ fuel - reservedColumnSlots quota ks := by omega
      have spendSum (j : J) :
          columnCount (fun c => spend k c j) (cols k) + typedColumnSpending spend cols ks j ≤
            cap j := pairs j
      have headPairs (j : J) : columnCount (fun c => spend k c j) (cols k) ≤ cap j := by
        have h := spendSum j
        omega
      obtain ⟨head, hperm, hsorted, hhead⟩ :=
        exists_canonical_column_replay (legal k (by simp)) headFits (rows k (by simp)) headPairs
      have used (j : J) : columnCount (fun c => spend k c j) head =
          columnCount (fun c => spend k c j) (cols k) :=
        (hperm.filter _).length_eq
      have tailFits : typedColumnSlots cols ks ≤ fuel - head.length := by
        rw [hperm.length_eq]
        omega
      have tailPairs (j : J) : typedColumnSpending spend cols ks j ≤
          cap j - columnCount (fun c => spend k c j) head := by
        rw [used]
        have h := spendSum j
        omega
      obtain ⟨tail, hpermTail, htail⟩ :=
        ih (fun q hq => legal q (List.mem_cons_of_mem k hq)) tailRows tailFits tailPairs
      have stepFits : head.length + reservedColumnSlots quota ks ≤ fuel := by
        rw [hperm.length_eq]
        omega
      refine ⟨head :: tail, .cons ⟨hperm, hsorted⟩ hpermTail, ?_⟩
      simpa only [typedColumnSlots, typedColumnSpending, List.map_cons, List.sum_cons,
        hperm.length_eq, used, Nat.sub_sub] using TypedColumnReplay.step stepFits hhead htail

end Erdos151.Order67
