import Order67ThirteenHighTenRootedPivotWidth

/-! The actual ten-high row saturates its weight-two score at every spoke. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem ten_high_neighbourhood_saturated_rows {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y) (hx : bareContacts G H x = 10) :
    let P := H.filter (Bare G x)
    (∀ q ∈ H \ insert x P, bareContacts G P q ≤ 2) ∧
    (∀ y ∈ P, bareContacts G H y = 3 ∨ (bareContacts G H y = 1 ∧ bareDegree G y = 8 ∧
      ¬ PureAt G y ∧ ∀ l ∉ H, G.Adj y l → Bare G y l)) := by
  intro P
  obtain ⟨_,hxH,hPc,hInd,_,_,_,_,_,_,_,hRows⟩ := top_high_contact_root_row_profile ctx hH ha hHigh hx
  change P.card = 10 at hPc
  have hPH : P ⊆ H := filter_subset _ _
  let sc (y : Fin 67) := 2*(bareDegree G y-5)+ordinaryContacts G (lows H) y-purity G y
  have hGeom (y : Fin 67) (hy : y ∈ P) (h2 : bareContacts G H y ≤ 2) :=
    pivot_two_high_low_score ctx ha (hPH hy) (hRows y hy).1 hH hxH
      (show Bare G y x from ⟨(mem_filter.mp hy).2.1.symm,fun ⟨w,h₁,h₂⟩ => (mem_filter.mp hy).2.2 ⟨w,h₂,h₁⟩⟩) hx h2
  have hPos (y : Fin 67) (hy : y ∈ P) : 1 ≤ bareContacts G H y := by
    have hxy := (mem_filter.mp hy).2
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,⟨hxy.1.symm,fun ⟨w,h₁,h₂⟩ => hxy.2 ⟨w,h₂,h₁⟩⟩⟩⟩
  have hScore (y : Fin 67) (hy : y ∈ P) : sc y ≤ 13 := by
    have hh := (hRows y hy).2.1
    have h1 := hPos y hy
    by_cases h2 : bareContacts G H y ≤ 2
    · have := (hGeom y hy h2).1
      dsimp [sc]
      omega
    · have := thin_high_low_score ctx ha (hRows y hy).1 (hRows y hy).2.2.2.2.1 hh (hRows y hy).2.2.2.2.2
      dsimp [sc]
      omega
  have hW := (top_high_contact_rooted_joint_score ctx hH ha hHigh hx 2
    (fun y => 2*(bareDegree G y-5)+G.degree y) sc (fun _ _ => Nat.le_add_right _ _)
    (fun y _ => by dsimp [sc]; omega)).2
  change 2*(13+bareHighExcess G H P)+258 ≤ (∑ y ∈ P,sc y)+170 at hW
  let c (z : Fin 67) := bareContacts G P z - 2
  have hxOut : x ∈ H \ P := mem_sdiff.mpr ⟨hxH,fun h => (mem_filter.mp h).2.1.ne rfl⟩
  have hxC : bareContacts G P x = 10 := by
    change (P.filter (Bare G x)).card = 10
    rw [filter_eq_self.mpr (fun y hy => (mem_filter.mp hy).2),hPc]
  have hx8 : c x = 8 := by simp [c,hxC]
  have hB : (∑ y ∈ (H \ P).erase x,c y) + 8 = bareHighExcess G H P := by
    rw [← hx8,sum_erase_add (H \ P) c hxOut]
    simp [bareHighExcess,c,inter_eq_left.mpr hPH]
  have hSum := sum_le_sum hScore
  have hcst : (∑ _y ∈ P, (13 : ℕ)) = 130 := by simp [hPc]
  have hEq : (∑ y ∈ P,sc y) = ∑ _y ∈ P, (13 : ℕ) := by omega
  have hEach := (sum_eq_sum_iff_of_le hScore).mp hEq
  constructor
  · intro q hq
    have hqH := (mem_sdiff.mp hq).1
    have hqP : q ∉ P := fun h => (mem_sdiff.mp hq).2 (mem_insert_of_mem h)
    have hqx : q ≠ x := fun h => (mem_sdiff.mp hq).2 (h ▸ mem_insert_self _ _)
    have hh := single_le_sum (s := (H \ P).erase x) (f := c) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hqx,mem_sdiff.mpr ⟨hqH,hqP⟩⟩)
    change bareContacts G P q-2 ≤ _ at hh
    omega
  · intro y hy
    have hMax := (hRows y hy).2.1
    by_cases h3 : bareContacts G H y = 3
    · exact Or.inl h3
    have h2 : bareContacts G H y ≤ 2 := by omega
    obtain ⟨hFirst,hSeven,hEight,hPure⟩ := hGeom y hy h2
    have h13 := hEach y hy
    change 2*(bareDegree G y-5)+ordinaryContacts G (lows H) y-purity G y=13 at h13
    have ht := hPos y hy
    have h1 : bareContacts G H y = 1 := by omega
    have he : bareDegree G y = 8 := by by_contra! hlt; have := hSeven (by omega); omega
    refine Or.inr ⟨h1,he,?_,hPure he⟩
    intro hp
    have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes hp,show purity G y = 1 by simp [purity,hp]] at h13
    omega

#print axioms ten_high_neighbourhood_saturated_rows
end Erdos151.Order67.RankTenJoint
