import LowerTrace

/-!
Two sufficient obstructions for any anchor union loss budget. The second
uses a different top and lower trace for different colourings if needed.
The host existence arguments supplying the hypotheses are separate.
-/

namespace Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components Site

variable {α : Type} {J : α → α → Prop} {d : Enumeration α}
    {P X X' B I M : α → Prop} {R : Rows α} {C k : Nat}

/-- Count a label only if it disappeared from both anchors. -/
def lost (B X X' : α → Prop) (i : α) : Prop := B i ∧ ¬ X i ∧ ¬ X' i

theorem no_budget_extension
    (robust : ∀ L, Support d J P P C L → d.card (fun i => B i ∧ L i) ≤ k →
      2 * (C - 3) ≤ d.card L)
    (cost : d.card (lost B X X') ≤ k) : ¬ Extension d J P C X X' := by
  apply no_extension
  intro L h
  apply robust L ⟨fun i hi => (h.sub i hi).1, h.bip, h.hit⟩
  exact Nat.le_trans (d.mono _ _ (fun i hi => ⟨hi.1, (h.sub i hi.2).2⟩)) cost

/-- The two independent site pairs yu and yw. -/
theorem y_pair_forces (h : Fits d J P C R) (s : Site) (hs : s = u ∨ s = w)
    (ip : Inside I P) (ii : Independent J I) (it : d.card I = C - 1)
    (miss : ∀ i, I i → ¬ R y i) : ∃ i, I i ∧ R s i ∧ ¬ R v i := by
  have sv : Adj s v := by rcases hs with rfl | rfl <;> rfl
  let pair : Site → Prop := fun a => a = y ∨ a = s
  have ind : Independent Adj pair := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hs with rfl | rfl <;> decide
  have two : sites.card pair = 2 := by
    rcases hs with rfl | rfl <;> simp [pair, sites, Enumeration.card]
  apply Classical.byContradiction
  intro no
  have avoid : Avoids R pair I := by
    intro a ha i hi ri
    rcases ha with rfl | rfl
    · exact miss i hi ri
    · exact no ⟨i, hi, ri, h.legal.sep _ v sv i ri⟩
  have bound := h.occ pair I ind ip ii avoid
  rw [two, it] at bound
  omega

/-- Neither U nor W can simultaneously hit its two obligations off V. -/
theorem incompatible_traces (h : Fits d J P C R)
    (ip : Inside I P) (ii : Independent J I) (it : d.card I = C - 1)
    (miss : ∀ i, I i → ¬ R y i)
    (mp : Inside M (outside P (R x) (R z))) (mi : Independent J M)
    (ml : d.card M = C - 3)
    (cross : ∀ i j, I i → ¬ R v i → M j → ¬ R v j → J i j) : False := by
  obtain ⟨j, mj, uj | wj⟩ := lower_hit h M mp mi ml
  · obtain ⟨i, hi, ui, nv⟩ := y_pair_forces h u (Or.inl rfl) ip ii it miss
    exact h.legal.free u i j ui uj (cross i j hi nv mj (h.legal.sep u v rfl j uj))
  · obtain ⟨i, hi, wi, nv⟩ := y_pair_forces h w (Or.inr rfl) ip ii it miss
    exact h.legal.free w i j wi wj (cross i j hi nv mj (h.legal.sep w v rfl j wj))

/-- The two rows may overlap. No minimum size or minimality is assumed. -/
theorem no_extension_of_flips
    (force : ∀ Y V, Independent J Y → Independent J V →
      Support d J P (outside P X X') C (BothRows Y V) →
      ∃ I M, Inside I P ∧ Independent J I ∧ d.card I = C - 1 ∧
        (∀ i, I i → ¬ Y i) ∧ Inside M (outside P X X') ∧
        Independent J M ∧ d.card M = C - 3 ∧
        (∀ i j, I i → ¬ V i → M j → ¬ V j → J i j)) :
    ¬ Extension d J P C X X' := by
  rintro ⟨R, rfl, rfl, sub, tf, cap⟩
  have h := fits_of_graph sub tf cap
  obtain ⟨I, M, ip, ii, it, miss, mp, mi, ml, cross⟩ :=
    force _ _ (h.legal.free y) (h.legal.free v) (rows_support h)
  exact incompatible_traces h ip ii it miss mp mi ml cross

#print axioms no_budget_extension
#print axioms y_pair_forces
#print axioms incompatible_traces
#print axioms no_extension_of_flips

end Erdos151.RamseyRelative.Direct
