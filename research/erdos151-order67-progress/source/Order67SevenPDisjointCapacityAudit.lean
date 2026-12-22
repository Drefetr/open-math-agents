import Order67ThirteenHighEightTenDomination

/-! Capacity of selected P vertices with disjoint high bare-neighbour sets. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows)

private theorem reverse_bare_capacity {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩

open Classical in
theorem nonexclusive_spoke_of_disjoint_high_pairs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, ElevenHighThirteen.spokes G H v ≤ 8)
    (hAlpha : G.indepNum ≤ 13)
    {u x : Fin 67} (hu : u ∈ eightTenHighs G H) (hx : x ∈ eightTenHighs G H)
    (hxu : x ≠ u) (hxRow : x ∉ bareRow G u)
    (hDisj : Disjoint (H.filter (Bare G u)) (H.filter (Bare G x))) :
    ∃ y ∈ (bareRow G u \ H) \ exclusiveLows G H u, Bare G x y := by
  obtain ⟨y, hy, hxy⟩ := eight_ten_bare_row_dominates hG hNo14 hH hLow hSpokes hAlpha hu hxRow
  have hux := (mem_filter.mp hy).2
  have hxyBare := eight_ten_pure_direct hG hNo14 hH hLow hSpokes hAlpha hx y hxy
  have hyH : y ∉ H := fun hyH =>
    disjoint_left.mp hDisj (mem_filter.mpr ⟨hyH, hux⟩) (mem_filter.mpr ⟨hyH, hxyBare⟩)
  have hyE : y ∉ exclusiveLows G H u := fun hyE =>
    hxu ((mem_filter.mp hyE).2.2 x (mem_filter.mp hx).1 hxyBare)
  exact ⟨y, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, hyH⟩, hyE⟩, hxyBare⟩

#print axioms nonexclusive_spoke_of_disjoint_high_pairs

open Classical in
/-- Conditional pointwise zero-excess capacity yields the proposed step 5.
`A` may be the filtered set of all selected P vertices whose high bare rows
are disjoint from that of `u`. -/
theorem disjoint_high_pairs_capacity
    {G : SimpleGraph (Fin 67)} {H I A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (huI : u ∈ I) (huP : u ∈ eightTenHighs G H)
    (hA : A ⊆ I ∩ eightTenHighs G H) (hUne : ∀ x ∈ A, x ≠ u)
    (hPairs : ∀ x ∈ A, Disjoint (H.filter (Bare G u)) (H.filter (Bare G x)))
    (hSix : 6 ≤ (exclusiveLows G H u).card)
    (hCap : ∀ y ∉ H, y ∉ I → bareContacts G I y ≤ 2) : A.card ≤ 2 := by
  classical
  let C := bareRow G u \ H
  let E := exclusiveLows G H u
  have hu8 : spokes G H u = 8 := (mem_filter.mp huP).2.1
  have hC : C.card = 8 := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    have hPart := card_sdiff_add_card_inter (bareRow G u) H
    have hRow := TwelveHighUpper.bare_row_card (G := G) u
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (bareRow G u \ H).card = 8
    omega
  have hEC : E ⊆ C := by
    intro y hy
    have hy' := mem_filter.mp hy
    have hyH : y ∉ H := by simpa [lows] using hy'.1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy'.2.1⟩, hyH⟩
  have hWitness : ∀ x ∈ A, ∃ y ∈ C \ E, Bare G x y := by
    intro x hx
    have hxI := (mem_inter.mp (hA hx)).1
    have hxP := (mem_inter.mp (hA hx)).2
    have hxu := hUne x hx
    have hxRow : x ∉ bareRow G u := by
      intro hxrow
      exact hI huI hxI hxu.symm (mem_filter.mp hxrow).2.1
    exact nonexclusive_spoke_of_disjoint_high_pairs hG hNo14 hH hLow hSpokes hAlpha
      huP hxP hxu hxRow (hPairs x hx)
  have hAll : ∀ x, ∃ y, x ∈ A → y ∈ C \ E ∧ Bare G x y := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨y, hy, hb⟩ := hWitness x hx
      exact ⟨y, fun _ => ⟨hy, hb⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose f hf using hAll
  have hInj : ∀ x ∈ A, ∀ z ∈ A, f x = f z → x = z := by
    intro x hx z hz hEq
    by_contra hxz
    let y := f x
    have hyC : y ∈ C := (mem_sdiff.mp (hf x hx).1).1
    have hyRow := (mem_sdiff.mp hyC).1
    have hyH := (mem_sdiff.mp hyC).2
    have huy : Bare G u y := (mem_filter.mp hyRow).2
    have hxy : Bare G x y := (hf x hx).2
    have hzy : Bare G z y := by simpa [y, hEq] using (hf z hz).2
    have hyI : y ∉ I := by
      intro hyI
      exact hI huI hyI huy.1.ne huy.1
    have hxI := (mem_inter.mp (hA hx)).1
    have hzI := (mem_inter.mp (hA hz)).1
    have hSubset : ({u, x, z} : Finset (Fin 67)) ⊆ I.filter (Bare G y) := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨huI, reverse_bare_capacity huy⟩
      · exact mem_filter.mpr ⟨hxI, reverse_bare_capacity hxy⟩
      · exact mem_filter.mpr ⟨hzI, reverse_bare_capacity hzy⟩
    have hCard := card_le_card hSubset
    have hCapY := hCap y hyH hyI
    have h3 : ({u, x, z} : Finset (Fin 67)).card = 3 := by
      simp [hUne x hx, hUne z hz, hxz, Ne.symm]
    change (I.filter (Bare G y)).card ≤ 2 at hCapY
    omega
  have hBound : A.card ≤ (C \ E).card :=
    card_le_card_of_injOn f (fun x hx => (hf x hx).1) hInj
  have hDiff : (C \ E).card = C.card - E.card := card_sdiff_of_subset hEC
  change 6 ≤ E.card at hSix
  omega

#print axioms disjoint_high_pairs_capacity
end Erdos151.Order67.ThirteenHighThirteen