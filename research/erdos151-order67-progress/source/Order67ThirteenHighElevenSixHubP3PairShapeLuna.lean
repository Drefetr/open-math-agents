import Order67ThirteenHighElevenAllNineSixHubLuna
import Order67ThirteenHighElevenExceptionServedFiberCapLuna

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

private theorem bareSymmP3Luna {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

/-- An independent four-set in a six-vertex bare graph whose degrees are all
one or two forces the graph to be two disjoint three-vertex paths. -/
theorem six_vertex_degree_one_two_independent_four_shape_luna
    {G : SimpleGraph (Fin 67)} {P A : Finset (Fin 67)}
    (hP : P.card = 6) (hA : A ⊆ P) (hAcard : A.card = 4)
    (hAind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y)
    (hDeg : ∀ x ∈ P, 1 ≤ (P.filter (Bare G x)).card ∧
      (P.filter (Bare G x)).card ≤ 2) :
    ∃ a b : Fin 67, a ∈ P \ A ∧ b ∈ P \ A ∧ a ≠ b ∧ ¬ Bare G a b ∧
      ∃ X Y : Finset (Fin 67),
        X = A.filter (Bare G a) ∧ Y = A.filter (Bare G b) ∧
        X.card = 2 ∧ Y.card = 2 ∧ Disjoint X Y ∧ X ∪ Y = A := by
  classical
  let E := P \ A
  have hEcard : E.card = 2 := by
    change (P \ A).card = 2
    have hsum := Finset.card_sdiff_add_card_eq_card hA
    omega
  obtain ⟨a,b,hab,hE⟩ := Finset.card_eq_two.mp hEcard
  have haE : a ∈ E := by rw [hE]; simp
  have hbE : b ∈ E := by rw [hE]; simp
  have haP : a ∈ P := (mem_sdiff.mp haE).1
  have hbP : b ∈ P := (mem_sdiff.mp hbE).1
  have haNotA : a ∉ A := (mem_sdiff.mp haE).2
  have hbNotA : b ∉ A := (mem_sdiff.mp hbE).2
  let X := A.filter (Bare G a)
  let Y := A.filter (Bare G b)
  have hCover : X ∪ Y = A := by
    apply Subset.antisymm
    · exact union_subset (filter_subset _ _) (filter_subset _ _)
    · intro x hxA
      have hxP := hA hxA
      have hlow := hDeg x hxP |>.1
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (P.filter (Bare G x)).card)
      have hzP := (mem_filter.mp hz).1
      have hzBare := (mem_filter.mp hz).2
      have hzNotA : z ∉ A := by
        intro hzA
        have hne : x ≠ z := by
          intro he
          subst z
          exact G.irrefl hzBare.1
        exact hAind x hxA z hzA hne hzBare
      have hzE : z ∈ E := mem_sdiff.mpr ⟨hzP,hzNotA⟩
      rw [hE] at hzE
      simp only [mem_insert, mem_singleton] at hzE
      rcases hzE with hzA | hzB
      · subst z
        apply mem_union_left
        exact mem_filter.mpr ⟨hxA,bareSymmP3Luna hzBare⟩
      · subst z
        apply mem_union_right
        exact mem_filter.mpr ⟨hxA,bareSymmP3Luna hzBare⟩
  have hXle : X.card ≤ 2 := by
    have hsub : X ⊆ P.filter (Bare G a) := by
      intro x hx
      exact mem_filter.mpr ⟨hA ((mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
    exact (card_le_card hsub).trans (hDeg a haP).2
  have hYle : Y.card ≤ 2 := by
    have hsub : Y ⊆ P.filter (Bare G b) := by
      intro x hx
      exact mem_filter.mpr ⟨hA ((mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
    exact (card_le_card hsub).trans (hDeg b hbP).2
  have hUnionCard := congrArg Finset.card hCover
  have hCardFormula := card_union_add_card_inter X Y
  rw [hCover, hAcard] at hCardFormula
  have hXYcard : X.card = 2 ∧ Y.card = 2 ∧ (X ∩ Y).card = 0 := by omega
  have hXYdisj : Disjoint X Y := disjoint_left.mpr (by
    intro x hxX hxY
    have hx : x ∈ X ∩ Y := mem_inter.mpr ⟨hxX,hxY⟩
    have hempty : X ∩ Y = ∅ := card_eq_zero.mp hXYcard.2.2
    rw [hempty] at hx
    simpa using hx)
  have hNotAB : ¬ Bare G a b := by
    intro habBare
    have haNbr : a ∈ P.filter (Bare G b) :=
      mem_filter.mpr ⟨haP,bareSymmP3Luna habBare⟩
    have hYsub : Y ⊆ P.filter (Bare G b) := by
      intro x hx
      exact mem_filter.mpr ⟨hA ((mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
    have haNotY : a ∉ Y := fun h => haNotA ((mem_filter.mp h).1)
    have hYplus : Y ∪ {a} ⊆ P.filter (Bare G b) := by
      intro z hz
      simp only [mem_union, mem_singleton] at hz
      rcases hz with hzY | rfl
      · exact hYsub hzY
      · exact haNbr
    have hcard := card_le_card hYplus
    have hthree : (Y ∪ {a}).card = 3 := by
      calc
        (Y ∪ {a}).card = (insert a Y).card := by simp
        _ = Y.card + 1 := card_insert_of_notMem haNotY
        _ = 3 := by omega
    have hdegB := (hDeg b hbP).2
    omega
  exact ⟨a,b,haE,hbE,hab,hNotAB,X,Y,rfl,rfl,
    hXYcard.1,hXYcard.2.1,hXYdisj,hCover⟩

/-- A c=3 exception in the actual exact-six all-grade-nine branch produces
the independent four-set whose complement splits the hub graph into two
three-vertex paths. -/
theorem rank_eleven_exact_six_c3_exception_p3_pair_shape_luna
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6)
    (hp : p ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6))
    (hq : q ∈ bareRow G p ∩ H) (hq3 : spokes G H q = 3) :
    ∃ A : Finset (Fin 67),
      A ⊆ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) ∧
      A.card = 4 ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y) ∧
      ∃ a b : Fin 67, ∃ X Y : Finset (Fin 67),
        a ∈ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)) \ A ∧
        b ∈ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)) \ A ∧
        a ≠ b ∧ ¬ Bare G a b ∧
        X = A.filter (Bare G a) ∧ Y = A.filter (Bare G b) ∧
        X.card = 2 ∧ Y.card = 2 ∧ Disjoint X Y ∧ X ∪ Y = A := by
  classical
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  obtain ⟨J,hJ,_,_,_,_,hqJ,_,_,hThree,_⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade (mem_filter.mp hp).1 (mem_filter.mp hp).2.2
      hq (Or.inl hq3)
  let A := (J ∩ H).filter (fun x => spokes G H x = 6)
  have hAcard : A.card = 4 := by simpa [A] using hThree hq3
  have hAsub : A ⊆ P := by
    intro x hx
    have hxJH := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxJH).2
    have hx6 := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨hxH,⟨hGrade x hxH,hx6⟩⟩
  have hAind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y := by
    intro x hx y hy hxy hBare
    have hxJ := (mem_inter.mp (mem_filter.mp hx).1).1
    have hyJ := (mem_inter.mp (mem_filter.mp hy).1).1
    exact hJ hxJ hyJ hxy hBare.1
  have hDeg := rank_eleven_exact_six_hub_degrees_one_two_luna
    c hH hAlpha hSp hGrade hHub
  obtain ⟨a,b,ha,hb,hab,habare,X,Y,hX,hY,hXcard,hYcard,hDisj,hCover⟩ :=
    six_vertex_degree_one_two_independent_four_shape_luna
      (G := G) (P := P) (A := A) hHub hAsub hAcard hAind hDeg
  exact ⟨A,hAsub,hAcard,hAind,a,b,X,Y,ha,hb,hab,habare,hX,hY,
    hXcard,hYcard,hDisj,hCover⟩

#print axioms six_vertex_degree_one_two_independent_four_shape_luna
#print axioms rank_eleven_exact_six_c3_exception_p3_pair_shape_luna

end Erdos151.Order67
