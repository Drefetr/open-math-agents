import Order67G11Check
import Order67G11Transport

/-! Extend a row-by-row theorem over ordinary graphs to the entire hereditary family. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

def Table.Sound (T : Table) (H D s : Nat) : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj],
    L.graph.CliqueFree 4 → (∀ S, Generalisation12.Luna.Safe L S → S.card ≤ s) →
    Generalisation12.Luna.highCount L ≤ H → (∀ v, L.forbidden.degree v ≤ D) →
    T.supports (Fintype.card V) = true ∧
      T.price (Fintype.card V) ≤ scaledPotential 100 T.j L

/-- The empty initial table imposes just nonnegativity. -/
theorem empty_table_sound {H D s : Nat} : Table.Sound ⟨0,0,[],false⟩ H D s := by
  intro V _ _ L _ _ _ _ _ _
  refine ⟨rfl, ?_⟩
  simpa [Table.price,Table.stop] using scaledPotential_nonneg_100 L (by decide : 0 ≤ 100)

/-- The extra index of a closed table is a genuine exclusion. For an open
table, restriction carries its final floor to every order beyond the table. -/
theorem table_of_rows {T : Table} {H D s : Nat}
    (hj : T.j ≤ 50) (len : 0 < T.values.length)
    (rows : ∀ i : Nat, i < T.values.length + (if T.closed then 1 else 0) →
      ∀ G : SimpleGraph (Fin (T.first+i)), G.CliqueFree 4 →
      (∀ S, Erdos151.Order67.Safe G S → S.card ≤ s) →
      Erdos151.Order67.highCount G ≤ H → (∀ v, bareDegree G v ≤ D) →
      ∃ r, T.values[i]? = some r ∧ (r : Int) ≤ scaledPotential 100 T.j (labelOriginal G)) : T.Sound H D s := by
  intro V _ _ L _ _ h4 cap hH hD
  have hu : T.j ≤ 100 := by omega
  constructor
  · unfold Table.supports
    by_cases hclosed : T.closed = true
    · have last := rows T.values.length (by simp [hclosed])
      have hlt : Fintype.card V < T.stop := by
        refine labelled_card_lt_of_original_exclusion ?_ L h4 cap hH hD
        intro G hG hcap hhigh hdegree
        obtain ⟨t,ht,_⟩ := last G hG hcap hhigh hdegree
        simp at ht
      simp [hlt]
    · simp [hclosed]
  · let q := min (Fintype.card V) (T.stop - 1)
    change (if q < T.first then (0 : Int) else (((T.values[q-T.first]?).getD 0 : Nat) : Int)) ≤ _
    by_cases hsmall : q < T.first
    · rw [if_pos hsmall]
      exact scaledPotential_nonneg_100 L hu
    rw [if_neg hsmall]
    let i := q - T.first
    have hi : i < T.values.length := by unfold i q Table.stop; omega
    have hq : T.first + i ≤ Fintype.card V := by unfold i q; omega
    refine weighted_of_original_caps L h4 cap hH hD hq hu ?_
    intro G hG hcap hhigh hdegree
    obtain ⟨t,ht,h⟩ := rows i (by omega) G hG hcap hhigh hdegree
    change (((T.values[i]?).getD 0 : Nat) : Int) ≤ _
    rw [ht]
    exact h

#print axioms empty_table_sound
#print axioms table_of_rows
end Erdos151.Order67.G11
