import Order67ThirteenHighTwelveTwoMarkBareTenCommonMateOmitted
import Order67ThirteenHighTwelveTwoMarkTenRootSupportProfile

/-! The genuine ten-grade hub row forces the nine-high terminal support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_shape_ten_root_terminal_profile
    {G : SimpleGraph (Fin 67)} {H D C M : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G x)) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx5 : spokes G H x = 5) (hx10 : bareDegree G x = 10) (hxy : x ≠ y)
    (hShape : H = ((({x,y} : Finset (Fin 67)) ∪ D) ∪ C) ∪ M)
    (hD5 : D.card = 5) (hDrow : D ⊆ bareRow G x) (hDH : D ⊆ H)
    (hM2 : M.card ≤ 2) (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hCind : ∀ T : Finset (Fin 67), T ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hCross : ∀ z ∈ D, Bare G y z) :
    e.J.card = 12 ∧ e.width = 9 ∧ ((e.J ∩ H) ∩ D).card = 5 ∧
      ((e.J ∩ H) ∩ C).card = 2 ∧ ((e.J ∩ H) ∩ M).card = 2 ∧ e.lowExcess ≤ 1 ∧ 93 ≤ e.raw ∧
      e.J ∩ H = (((e.J ∩ H) ∩ D) ∪ ((e.J ∩ H) ∩ C)) ∪ ((e.J ∩ H) ∩ M) := by
  obtain ⟨hxOut,hyOut⟩ := bare_ten_root_and_common_mate_omitted ha e hx10 hx5 hD5 hDrow hCross
  let S := e.J ∩ H
  have hWhich (z : Fin 67) (hz : z ∈ S) : z ∈ D ∨ z ∈ C ∨ z ∈ M := by
    have hzH := (mem_inter.mp hz).2
    have hzJ := (mem_inter.mp hz).1
    rw [hShape] at hzH
    simp only [mem_union,mem_insert,mem_singleton] at hzH
    rcases hzH with (((h | h) | h) | h) | h
    · subst z; exact (hxOut hzJ).elim
    · subst z; exact (hyOut hzJ).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hSplit : S = ((S ∩ D) ∪ (S ∩ C)) ∪ (S ∩ M) := by
    ext z
    simp only [mem_union,mem_inter]
    constructor
    · intro hz
      have hh := hWhich z hz
      tauto
    · tauto
  have hC2 : ((e.J ∩ H) ∩ C).card ≤ 2 := by
    apply hCind _ inter_subset_right
    exact e.independent.mono (by intro z hz; exact (mem_inter.mp (mem_inter.mp hz).1).1)
  obtain ⟨hn,hw,hds,hcs,hms,hex,hraw⟩ :=
    two_hub_ten_root_support_terminal_profile ctx ha e hxH hyH hx5 hx10 hxy
      hD5 hDrow hDH hM2 hDC hDM hCM hSplit hC2 hDcap hCcap hMcap hCross
  exact ⟨hn,hw,hds,hcs,hms,hex,hraw,hSplit⟩

#print axioms two_hub_shape_ten_root_terminal_profile
end Erdos151.Order67.AfterIsolation
