import Order67PEmptyTenLeafMass

/-! A mixed edge forces exactly two leaves at each of the three centres. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_ten_mixed_edge_two_leaves_each
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∀ y ∈ H \ U, (U.filter (Bare G y)).card = 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let leaf (y : Fin 67) := U.filter (Bare G y)
  let L := U.filter fun x => ∃ y ∈ X, Bare G x y
  let m (y : Fin 67) := (leaf y).card
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hCentre := noP_ten_mixed_edge_all_centres_have_leaves
    hG hNo14 hH hLow hSpokes hAlpha hP hTotal hu hu8 hv hv8 huv
  have hX3 : X.card = 3 := by
    change (H \ U).card = 3
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 10 from hTotal]
  obtain ⟨a,b,c,hab,hac,hbc,hX⟩ := card_eq_three.mp hX3
  have ha : a ∈ X := by rw [hX]; simp
  have hb : b ∈ X := by rw [hX]; simp
  have hc : c ∈ X := by rw [hX]; simp
  have hUnion : L = X.biUnion leaf := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,y,hy,hxy⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hxU,hRev hxy⟩⟩
    · intro hx
      obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
      obtain ⟨hxU,hyx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxU,y,hy,hRev hyx⟩
  have hDisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (leaf i) (leaf j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hxU,hix⟩ := mem_filter.mp hxi
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hjx := (mem_filter.mp hxj).2
    exact hij.symm (noP_bare_high_neighbor_is_sole_ordinary_high_neighbor
      hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8 (mem_sdiff.mp hi).1 (hRev hix)
      j (mem_sdiff.mp hj).1 hjx.1.symm)
  have hMass : L.card = m a + m b + m c := by
    rw [hUnion,card_biUnion hDisj,hX]
    simp [m,hab,hac,hbc,Nat.add_assoc]
  obtain ⟨_,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP (by rw [hTotal]; decide)
  have bounds (y : Fin 67) (hy : y ∈ X) : 1 ≤ m y ∧ m y ≤ 3 := by
    obtain ⟨hy7,w,hw,hyw⟩ := hCentre y hy
    have hyH := (mem_sdiff.mp hy).1
    have hp : 0 < (leaf y).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hyw⟩⟩
    have hMono : (leaf y).card ≤ bareContacts G H y :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hSplit := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) y
    have hCap := hNear y hyH (by omega)
    change 1 ≤ (leaf y).card ∧ (leaf y).card ≤ 3
    omega
  have massBound (y : Fin 67) (hy : y ∈ X) : L.card ≤ 2 + 2 * m y := by
    obtain ⟨_,w,hw,hyw⟩ := hCentre y hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
    have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
    have hh := noP_ten_leaf_mass_bound hG hNo14 hH hLow hSpokes hAlpha hP hTotal
      (mem_filter.mp hw).1 (mem_filter.mp hw).2 hyH hy8 (hRev hyw)
    have he : U.filter (fun x => Bare G x y) = leaf y := by
      ext x
      simp only [leaf,mem_filter]
      exact ⟨fun ⟨hU,h⟩ => ⟨hU,hRev h⟩,fun ⟨hU,h⟩ => ⟨hU,hRev h⟩⟩
    change L.card ≤ 2 + 2 * (U.filter (fun x => Bare G x y)).card at hh
    rw [he] at hh
    exact hh
  have pairBound (i j : Fin 67) (hi : i ∈ X) (hj : j ∈ X) (hij : j ≠ i) :
      2 ≤ m j + (if Bare G j i then 1 else 0) := by
    obtain ⟨_,w,hw,hiw⟩ := hCentre i hi
    obtain ⟨hiH,hiU⟩ := mem_sdiff.mp hi
    obtain ⟨hjH,hjU⟩ := mem_sdiff.mp hj
    exact noP_ten_other_centre_leaf_count hG hNo14 hH hLow hSpokes hAlpha hP hTotal
      (mem_filter.mp hw).1 (mem_filter.mp hw).2 hiH
      (fun h => hiU (mem_filter.mpr ⟨hiH,h⟩)) hiw.1.symm hjH
      (fun h => hjU (mem_filter.mpr ⟨hjH,h⟩)) hij
  have twoWay (i j : Fin 67) (hi : i ∈ X) (hj : j ∈ X) (hij : i ≠ j) :
      2 ≤ m i + (decide (Bare G i j)).toNat ∧
      2 ≤ m j + (decide (Bare G i j)).toNat := by
    have h1 := pairBound j i hj hi hij
    have h2 := pairBound i j hi hj hij.symm
    by_cases h : Bare G i j
    · simpa [h,hRev h] using And.intro h1 h2
    · have hn : ¬ Bare G j i := fun e => h (hRev e)
      simpa [h,hn] using And.intro h1 h2
  have hTri : ¬ (decide (Bare G a b) = true ∧ decide (Bare G a c) = true ∧
      decide (Bare G b c) = true) := by
    simp only [decide_eq_true_eq]
    intro ⟨hab',hac',hbc'⟩
    exact hab'.2 ⟨c,hac'.1.symm,hbc'.1.symm⟩
  have result := ten_eight_spoke_three_centre_leaf_arithmetic
    (bounds a ha).1 (bounds b hb).1 (bounds c hc).1
    (bounds a ha).2 (bounds b hb).2 (bounds c hc).2
    (hMass.symm ▸ massBound a ha) (hMass.symm ▸ massBound b hb) (hMass.symm ▸ massBound c hc)
    _ _ _ hTri (twoWay a b ha hb hab) (twoWay a c ha hc hac) (twoWay b c hb hc hbc)
  change ∀ y ∈ X, m y = 2
  intro y hy
  rw [hX] at hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact result.1
  · exact result.2.1
  · exact result.2.2

#print axioms noP_ten_mixed_edge_two_leaves_each

end Erdos151.Order67.ThirteenHighThirteen
