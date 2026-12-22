import Order67TenAnchorOneCase
import Order67TenAnchorOrderTenCases
import Order67TenAnchorPhysicalCounts
import Order67TenAnchorTightCase

/-! The remaining order-nine and order-eleven profiles at ten-anchor budget sixty-two. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor Std.Tactic.BVDecide.LRAT

def TenAnchorNineOrElevenProfile (z e c0 c1 c2 c3 c4 : Nat) : Prop :=
  (z = 9 ∧ e = 9 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 8) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 3 ∧ c3 = 4 ∧ c4 = 3) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 2 ∧ c3 = 6 ∧ c4 = 2)

private theorem ten_anchor_only_size_pair {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (u v : Fin 5) (hZero : ∀ j ∉ ({u, v} : Finset (Fin 5)), tenAnchorGroupCount I (tenAnchorPrivateSize G I) j = 0)
    {a : Fin 67} (ha : a ∈ I) :
    (privateGroup (G := G) I a).card = u.val ∨ (privateGroup (G := G) I a).card = v.val := by
  have h := ten_anchor_group_size_from_nonzero_counts {u, v} hZero ha
  simp only [mem_insert, mem_singleton] at h
  rw [← ten_anchor_private_size_eq hNo14 hI hSize ha]
  exact h.imp (congrArg Fin.val) (congrArg Fin.val)

open Classical in
theorem ten_anchor_remaining_profiles_of_bare_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 62)
    (hDensity : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hBound : TenResidueBareBound) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62 ∧
      TenAnchorNineOrElevenProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
        (c 0) (c 1) (c 2) (c 3) (c 4) := by
  classical
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let p := fun a => (privateGroup (G := G) I a).card
  obtain ⟨hExact, hProfile⟩ := ten_anchor_actual_profiles_at_most_of_residue_density hG hNo14 hI hLocal hSize hPack hDensity
  refine ⟨hExact, ?_⟩
  change TenAnchorTightProfile R.card e (c 0) (c 1) (c 2) (c 3) (c 4) at hProfile
  unfold TenAnchorTightProfile at hProfile
  rcases hProfile with h9 | h10 | h11a | h11b | h12a | h12b
  · exact Or.inl h9
  · obtain ⟨hOrder, hEdges, h0, h1, h2, h3, h4⟩ := h10
    have hOnly : ∀ j ∉ ({2, 4} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj (by decide)).elim
      · exact h3
      · exact (hj (by decide)).elim
    have hGroups (a : Fin 67) (ha : a ∈ I) : p a = 2 ∨ p a = 4 :=
      ten_anchor_only_size_pair hNo14 hI hSize 2 4 hOnly ha
    have hTwo : (I.filter fun a => p a = 2).card = 4 :=
      (ten_anchor_group_count_eq_physical hNo14 hI hSize (2 : Fin 5)).symm.trans h2
    exact (ten_anchor_order_ten_profiles_excluded hG hNo14 hI hLocal hSize hOrder
      (show 14 ≤ e by omega) (show e ≤ 15 by omega) hGroups hTwo).elim
  · exact Or.inr (Or.inl h11a)
  · exact Or.inr (Or.inr h11b)
  · obtain ⟨hOrder, hEdges, h0, h1, h2, h3, h4⟩ := h12a
    have hOnly : ∀ j ∉ ({1, 3} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact (hj (by decide)).elim
      · exact h2
      · exact (hj (by decide)).elim
      · exact h4
    have hOne : (I.filter fun a => p a = 1).card = 1 :=
      (ten_anchor_group_count_eq_physical hNo14 hI hSize (1 : Fin 5)).symm.trans h1
    obtain ⟨a, hA⟩ := card_eq_one.mp hOne
    have ha : a ∈ I.filter (fun a => p a = 1) := by rw [hA]; simp
    have hOther (j : Fin 67) (hj : j ∈ I.erase a) : p j = 3 := by
      have hGroup : p j = 1 ∨ p j = 3 := ten_anchor_only_size_pair hNo14 hI hSize 1 3 hOnly (mem_of_mem_erase hj)
      exact hGroup.resolve_left (fun he => (mem_erase.mp hj).1 (by
        have hJ : j ∈ I.filter (fun a => p a = 1) := mem_filter.mpr ⟨mem_of_mem_erase hj, he⟩
        simpa only [hA, mem_singleton] using hJ))
    exact (ten_anchor_tight_size_one_profile_excluded hG hNo14 hI hLocal hSize hOrder hEdges
      (mem_filter.mp ha).1 (mem_filter.mp ha).2 hOther).elim
  · obtain ⟨hOrder, hEdges, h0, h1, h2, h3, h4⟩ := h12b
    have hOnly : ∀ j ∉ ({2, 3} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
      · exact h4
    have hGroups (a : Fin 67) (ha : a ∈ I) : p a = 2 ∨ p a = 3 :=
      ten_anchor_only_size_pair hNo14 hI hSize 2 3 hOnly ha
    have hTwo : (I.filter fun a => p a = 2).card = 2 :=
      (ten_anchor_group_count_eq_physical hNo14 hI hSize (2 : Fin 5)).symm.trans h2
    exact (ten_anchor_tight_case_excluded_of_bare_bound hG hNo14 hI hLocal hSize hOrder hEdges
      hGroups hTwo hBound).elim

open Classical in
theorem ten_anchor_budget_at_most_sixty_two_remaining_profiles {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 62)
    (hDensity : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62 ∧
      TenAnchorNineOrElevenProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
        (c 0) (c 1) (c 2) (c 3) (c 4) :=
  ten_anchor_remaining_profiles_of_bare_bound hG hNo14 hI hLocal hSize hPack hDensity
    (ten_residue_bare_bound_of_checked_traces traces hChecked)

end Erdos151.Order67
