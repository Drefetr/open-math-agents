import Order67PEmptyEightFourStarTerminalTransfer

/-! Extract the four double-leaf centers from the exact `1,0,4` profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_four_star_profile_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun x => spokes G H x = 8).card = 8)
    (hOne : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    (hNoPair : ∀ a ∈ H, spokes G H a = 8 → ∀ b ∈ H,
      spokes G H b = 8 → ¬ Bare G a b)
    (hProfile : ∀ x ∈ H \ H.filter (fun z => spokes G H z = 8),
      bareContacts G (H.filter (fun z => spokes G H z = 8)) x = 0 ∨
      bareContacts G (H.filter (fun z => spokes G H z = 8)) x = 2)
    (hFour :
      let U := H.filter (fun x => spokes G H x = 8)
      let X := H \ U
      let N0 := X.filter (fun x => bareContacts G U x = 0)
      let N1 := X.filter (fun x => bareContacts G U x = 1)
      let N2 := X.filter (fun x => bareContacts G U x = 2)
      N0.card = 1 ∧ N1.card = 0 ∧ N2.card = 4)
    {a b : Fin 67} (ha : a ∈ H) (ha8 : spokes G H a = 8)
    (hb : b ∈ H) (hb8 : spokes G H b ≠ 8) (hab : G.Adj a b) : False := by
  let U : Finset (Fin 67) := H.filter (fun x => spokes G H x = 8)
  let X : Finset (Fin 67) := H \ U
  let N0 : Finset (Fin 67) := X.filter (fun x => bareContacts G U x = 0)
  let N1 : Finset (Fin 67) := X.filter (fun x => bareContacts G U x = 1)
  let N2 : Finset (Fin 67) := X.filter (fun x => bareContacts G U x = 2)
  have hN0 : N0.card = 1 := by simpa [U,X,N0] using hFour.1
  have hN1 : N1.card = 0 := by simpa [U,X,N1] using hFour.2.1
  have hN2 : N2.card = 4 := by simpa [U,X,N2] using hFour.2.2
  let e : Fin 4 ≃ {x // x ∈ N2} :=
    (Fintype.equivFinOfCardEq (by simpa using hN2)).symm
  let c : Fin 4 → Fin 67 := fun i => (e i).val
  let P : Fin 4 → Finset (Fin 67) := fun i => U.filter (Bare G (c i))
  obtain ⟨r,hr0⟩ := Finset.card_pos.mp (by rw [hN0]; decide)
  have hrN0 : r ∈ N0 := hr0
  obtain ⟨hrX,hrContacts⟩ := Finset.mem_filter.mp hrN0
  obtain ⟨hrH,hrNotU⟩ := Finset.mem_sdiff.mp hrX
  have hrBareU : bareContacts G U r = 0 := hrContacts
  have hcH (i : Fin 4) : c i ∈ H := by
    have hcN2 : (c i) ∈ N2 := (e i).property
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcN2).1).1
  have hc8 (i : Fin 4) : spokes G H (c i) ≠ 8 := by
    have hcN2 : c i ∈ N2 := (e i).property
    intro heq
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcN2).1).2
      (Finset.mem_filter.mpr ⟨hcH i, heq⟩)
  have hPairEq (i : Fin 4) : P i = U.filter (Bare G (c i)) := rfl
  have hPairCard (i : Fin 4) : (P i).card = 2 := by
    have hcN2 : c i ∈ N2 := (e i).property
    have hcDegree : bareContacts G U (c i) = 2 := (Finset.mem_filter.mp hcN2).2
    change bareContacts G U (c i) = 2
    exact hcDegree
  have hBareSymm {x y : Fin 67} (hxy : Bare G x y) : Bare G y x :=
    ⟨hxy.1.symm, by
      rintro ⟨z,hzy,hzx⟩
      exact hxy.2 ⟨z,hzx,hzy⟩⟩
  have hPairDisjoint (i j : Fin 4) (hij : i ≠ j) : Disjoint (P i) (P j) := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hxU,hxiBare⟩ := Finset.mem_filter.mp hxi
    obtain ⟨_,hxjBare⟩ := Finset.mem_filter.mp hxj
    have hcNe : c i ≠ c j := by
      intro heq
      apply hij
      apply e.injective
      exact Subtype.ext heq
    have hci : c i ∈ H.filter (Bare G x) := by
      exact Finset.mem_filter.mpr ⟨hcH i,hBareSymm hxiBare⟩
    have hcj : c j ∈ H.filter (Bare G x) := by
      exact Finset.mem_filter.mpr ⟨hcH j,hBareSymm hxjBare⟩
    have hPair : ({c i,c j} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hci
      · exact hcj
    have hTwo : 2 ≤ bareContacts G H x := by
      change 2 ≤ (H.filter (Bare G x)).card
      have hle := Finset.card_le_card hPair
      rw [Finset.card_pair hcNe] at hle
      exact hle
    have hxH : x ∈ H := (Finset.mem_filter.mp hxU).1
    have hx8 : spokes G H x = 8 := (Finset.mem_filter.mp hxU).2
    rw [hOne x hxH hx8] at hTwo
    omega
  have hCover : ∀ x ∈ U, ∃! i : Fin 4, x ∈ P i := by
    intro x hxU
    have hxH := (Finset.mem_filter.mp hxU).1
    have hx8 := (Finset.mem_filter.mp hxU).2
    have hUniqueNeighbor : bareContacts G H x = 1 := hOne x hxH hx8
    have hCard : (H.filter (Bare G x)).card = 1 := by
      change bareContacts G H x = 1 at hUniqueNeighbor
      exact hUniqueNeighbor
    obtain ⟨y,hyFilter⟩ := Finset.card_eq_one.mp hCard
    have hy : y ∈ H.filter (Bare G x) := by rw [hyFilter]; simp
    obtain ⟨hyH,hyBare⟩ := Finset.mem_filter.mp hy
    have hyNotU : y ∉ U := by
      intro hyU
      exact hNoPair y (Finset.mem_filter.mp hyU).1 (Finset.mem_filter.mp hyU).2
        x hxH hx8 (hBareSymm hyBare)
    have hyX : y ∈ X := Finset.mem_sdiff.mpr ⟨hyH,hyNotU⟩
    have hyPos : 0 < bareContacts G U y := by
      apply Finset.card_pos.mpr
      exact ⟨x,Finset.mem_filter.mpr ⟨hxU,hBareSymm hyBare⟩⟩
    have hyProfile := hProfile y hyX
    have hyProfileU : bareContacts G U y = 0 ∨ bareContacts G U y = 2 := by
      simpa [U] using hyProfile
    have hyTwo : bareContacts G U y = 2 := by
      rcases hyProfileU with hzero | htwo
      · omega
      · exact htwo
    have hyN2 : y ∈ N2 := Finset.mem_filter.mpr ⟨hyX,hyTwo⟩
    let i : Fin 4 := e.symm ⟨y,hyN2⟩
    have hci : c i = y := by
      change (e (e.symm ⟨y,hyN2⟩)).val = y
      simp
    have hxPi : x ∈ P i := by
      change x ∈ U.filter (Bare G (c i))
      rw [hci]
      exact Finset.mem_filter.mpr ⟨hxU,hBareSymm hyBare⟩
    refine ⟨i,hxPi,?_⟩
    intro j hxPj
    obtain ⟨_,hxj⟩ := Finset.mem_filter.mp hxPj
    have hcy : Bare G (c j) x := hxj
    have hyj : c j = y := by
      have hcMem : c j ∈ H.filter (Bare G x) :=
        Finset.mem_filter.mpr ⟨hcH j,hBareSymm hcy⟩
      rw [hyFilter] at hcMem
      exact Finset.mem_singleton.mp hcMem
    apply e.injective
    exact Subtype.ext (hci.trans hyj.symm).symm
  have hTriple := noP_eight_mixed_edge_forces_low_triple
    hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha8 hb hb8 hab
  exact four_star_mixed_profile_impossible hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hOne hNoPair hProfile P c r hPairEq hPairCard hPairDisjoint hCover
    hcH hc8 hrH (by
      intro hsp
      exact hrNotU (Finset.mem_filter.mpr ⟨hrH,hsp⟩)) hrBareU (by
      intro i
      intro heq
      have hrN2 : r ∈ N2 := by rw [heq]; exact (e i).property
      have h0 := (Finset.mem_filter.mp hrN0).2
      have h2 := (Finset.mem_filter.mp hrN2).2
      omega)
    hTriple

#print axioms noP_eight_four_star_profile_impossible

end Erdos151.Order67.ThirteenHighThirteen
