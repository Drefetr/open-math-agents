import Order67TenAnchorRemainingProfiles
import Order67TenAnchorNineCase
import Order67TenAnchorElevenCases
import Order67TenAnchorDensity

/-! The ten-anchor packing floor from the residue density bounds and checked traces. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor Std.Tactic.BVDecide.LRAT

open Classical in
/-- The density bound and the restriction on bare endpoints in a tight
residue give an effective floor of 63 at any ordinary local ten-set. -/
theorem effective_floor_at_local_ten_of_residue_bounds {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hDensity : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hBound : TenResidueBareBound) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  by_contra! hSmall
  obtain ⟨_, hProfile⟩ := ten_anchor_remaining_profiles_of_bare_bound
    hG hNo14 hI hLocal hSize (by omega) hDensity hBound
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  change TenAnchorNineOrElevenProfile R.card e (c 0) (c 1) (c 2) (c 3) (c 4) at hProfile
  have eleven (hR : R.card = 11) (hEdges : e = 19) (h0 : c 0 = 0) (h1 : c 1 = 0)
      (hCounts : (c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) : False := by
    have hOnly : ∀ j ∉ ({2, 3, 4} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
    have hGroups (a : Fin 67) (ha : a ∈ I) : (privateGroup (G := G) I a).card = 2 ∨
        (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4 := by
      have hPhys := ten_anchor_private_size_eq hNo14 hI hSize ha
      have hMem := ten_anchor_group_size_from_nonzero_counts {2, 3, 4} hOnly ha
      simp only [mem_insert, mem_singleton] at hMem
      rcases hMem with h2 | h3 | h4
      · exact Or.inl (hPhys.symm.trans (congrArg Fin.val h2))
      · exact Or.inr (Or.inl (hPhys.symm.trans (congrArg Fin.val h3)))
      · exact Or.inr (Or.inr (hPhys.symm.trans (congrArg Fin.val h4)))
    exact ten_anchor_eleven_profiles_excluded hG hNo14 hI hLocal hSize hR hEdges hGroups ⟨h0, h1, hCounts⟩
  rcases hProfile with h9 | h11a | h11b
  · exact ten_anchor_nine_profile_excluded hG hNo14 hI hLocal hSize h9.1 h9.2.1 h9.2.2
  · obtain ⟨hR, hE, h0, h1, h2, h3, h4⟩ := h11a
    exact eleven hR hE h0 h1 (Or.inl ⟨h2, h3, h4⟩)
  · obtain ⟨hR, hE, h0, h1, h2, h3, h4⟩ := h11b
    exact eleven hR hE h0 h1 (Or.inr ⟨h2, h3, h4⟩)

open Classical in
theorem effective_floor_at_local_ten_of_residue_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hDensity : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_ten_of_residue_bounds hG hNo14 hI hLocal hSize hDensity
    (ten_residue_bare_bound_of_checked_traces traces hChecked)

open Classical in
/-- It suffices to prove the density inputs on graphs of orders twelve through fifteen. -/
theorem effective_floor_at_local_ten_of_mid_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hMid : TenAnchorMidDensity)
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_ten_of_residue_density hG hNo14 hI hLocal hSize
    (ten_anchor_actual_density_from_mid_sizes hG hNo14 hI hSize hMid) traces hChecked

end Erdos151.Order67
