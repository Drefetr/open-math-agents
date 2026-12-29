import CubeBase

namespace Price58
open Finset

/-- A one-point exchange has a common disjoint k-set. Consequently the
disjointness graph of k-subsets is connected in dimension at least 2k+1. -/
theorem disjoint_constant {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}
    {P : Finset α → Prop} (hn : 2*k + 1 ≤ s.card)
    (h : ∀ x ⊆ s, x.card = k → ∀ y ⊆ s, y.card = k → Disjoint x y → P x → P y) :
    ∀ x ⊆ s, x.card = k → ∀ y ⊆ s, y.card = k → P x → P y := by
  intro x hx cx y hy cy px
  suffices aux : ∀ n : ℕ, ∀ u ⊆ s, u.card = k → P u → (y \ u).card = n → P y from
    aux _ x hx cx px rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu cu pu eq
    by_cases sub : y ⊆ u
    · rwa [eq_of_subset_of_card_le sub (by omega)]
    obtain ⟨b, by', bu⟩ := not_subset.mp sub
    obtain ⟨a, au, ay⟩ := not_subset.mp (show ¬ u ⊆ y from fun he =>
      sub (eq_of_subset_of_card_le he (by omega)).symm.subset)
    let z := insert b (u.erase a)
    have cz : z.card = k := by
      unfold z
      rw [card_insert_of_notMem (fun hb => bu (mem_of_mem_erase hb)), card_erase_of_mem au]
      have := card_pos.mpr ⟨a, au⟩
      omega
    have zz : z ⊆ insert b u := insert_subset_insert b (erase_subset _ _)
    have zu : insert b u ⊆ s := insert_subset (hy by') hu
    have zs := zz.trans zu
    have room : k ≤ (s \ insert b u).card := by
      have := card_sdiff_add_card_eq_card zu
      rw [card_insert_of_notMem bu] at this
      omega
    obtain ⟨w, _, hw, cw⟩ := exists_subsuperset_card_eq
      (empty_subset (s \ insert b u)) (by simp : (∅ : Finset α).card ≤ k) room
    have ws := hw.trans sdiff_subset
    have dw : Disjoint w (insert b u) := disjoint_left.mpr fun _ q => (mem_sdiff.mp (hw q)).2
    have pw := h u hu cu w ws cw (dw.mono_right (subset_insert _ _)).symm pu
    have pz := h w ws cw z zs cz (dw.mono_right zz) pw
    have ss : y \ z ⊂ y \ u := by
      constructor
      · intro i hi
        obtain ⟨iy, iz⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨iy, fun iu => iz (mem_insert_of_mem (mem_erase.mpr
          ⟨fun e => ay (e ▸ iy), iu⟩))⟩
      · exact fun inc => (mem_sdiff.mp (inc (mem_sdiff.mpr ⟨by', bu⟩))).2 (mem_insert_self _ _)
    exact ih _ (eq ▸ card_lt_card ss) z zs cz pz rfl

end Price58
