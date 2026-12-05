import Order67FourFiveRootWidths

/-! The degree-five vertices with three degree-six neighbors form an independent set. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The degree-six neighbors of a vertex in the order-nineteen case. -/
def nineteenSixNeighbors (G : SimpleGraph (Fin 19)) [DecidableRel G.Adj] (x : Fin 19) :
    Finset (Fin 19) :=
  (G.neighborFinset x).filter fun y => G.degree y = 6

/-- An oriented five-cycle in the link of `x`, with low vertices `y,z` followed
around the cycle by the degree-six path `a,p,b` from `y` to `z`. -/
structure NineteenThreeHighCycle (G : SimpleGraph (Fin 19)) [DecidableRel G.Adj]
    (x y z a b p : Fin 19) : Prop where
  otherLowDegree : G.degree z = 5
  otherLowAdj : G.Adj x z
  lowEdge : G.Adj y z
  allLow : ∀ {u}, G.Adj x u → G.degree u = 5 → u = y ∨ u = z
  firstDegree : G.degree a = 6
  secondDegree : G.degree b = 6
  middleDegree : G.degree p = 6
  firstAdj : G.Adj x a
  secondAdj : G.Adj x b
  middleAdj : G.Adj x p
  endpointsNe : a ≠ b
  endpointsNonedge : ¬ G.Adj a b
  firstMiddle : G.Adj a p
  secondMiddle : G.Adj b p
  firstCommon : ∀ {u}, G.Adj x u → G.degree u = 6 → (G.Adj y u ↔ u = a)
  secondCommon : ∀ {u}, G.Adj x u → G.degree u = 6 → (G.Adj z u ↔ u = b)

private theorem degree_five_six_ne {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    {x y : Fin 19} (hx : G.degree x = 5) (hy : G.degree y = 6) : x ≠ y := by
  intro h
  subst y
  omega

private theorem degree_six_outer_width_le_two {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    {F : Finset (Fin 19)} {a x y p q : Fin 19} (ha : G.degree a = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hp : G.degree p = 6) (hq : G.degree q = 6)
    (hxy : x ≠ y) (hpq : p ≠ q) (hIn : ({x, y, p, q} : Finset (Fin 19)) ⊆ F)
    (hax : G.Adj a x) (hay : G.Adj a y) (hap : G.Adj a p) (haq : G.Adj a q) :
    (((univ : Finset (Fin 19)) \ F).filter (G.Adj a)).card ≤ 2 := by
  let A : Finset (Fin 19) := {x, y, p, q}
  let B := ((univ : Finset (Fin 19)) \ F).filter (G.Adj a)
  have hA : A.card = 4 := by
    simp [A, hxy, hpq, degree_five_six_ne hx hp, degree_five_six_ne hx hq,
      degree_five_six_ne hy hp, degree_five_six_ne hy hq]
  have hAB : Disjoint A B := disjoint_left.mpr fun u hu hv =>
    (mem_sdiff.mp (mem_filter.mp hv).1).2 (hIn hu)
  have hAN : A ⊆ G.neighborFinset a := by
    intro u hu
    apply (G.mem_neighborFinset _ _).mpr
    simp only [A, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hax
    · exact hay
    · exact hap
    · exact haq
  have hBN : B ⊆ G.neighborFinset a := fun u hu =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp hu).2
  have h := card_le_card (union_subset hAN hBN)
  rw [card_union_of_disjoint hAB, hA, G.card_neighborFinset_eq_degree, ha] at h
  change B.card ≤ 2
  omega

open Classical in
/-- The five-cycle and star link profiles rule out two adjacent degree-five
vertices each having three degree-six neighbors. The remaining all-cycle
triangle would give three independent degree-six vertices with too few edges
leaving its nine specified vertices. -/
theorem nineteen_three_high_independent {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hCap : ∀ {x}, G.degree x = 5 → (nineteenSixNeighbors G x).card ≤ 3)
    (hCycle : ∀ {x y}, G.degree x = 5 → (nineteenSixNeighbors G x).card = 3 →
      G.Adj x y → G.degree y = 5 → ∃ z a b p, NineteenThreeHighCycle G x y z a b p)
    (hStar : ∀ {z x y}, G.degree z = 5 → (nineteenSixNeighbors G z).card = 2 →
      G.Adj z x → G.Adj z y → G.Adj x y →
        (∀ {u}, G.Adj z u → u ≠ x → G.Adj x u) ∨ (∀ {u}, G.Adj z u → u ≠ y → G.Adj y u)) :
    G.IsIndepSet ((univ : Finset (Fin 19)).filter fun x =>
      G.degree x = 5 ∧ (nineteenSixNeighbors G x).card = 3) := by
  intro x hx y hy hxyN hxy
  obtain ⟨hx5, hx3⟩ := (mem_filter.mp hx).2
  obtain ⟨hy5, hy3⟩ := (mem_filter.mp hy).2
  obtain ⟨z, a, b, p, X⟩ := hCycle hx5 hx3 hxy hy5
  obtain ⟨z', a', c, q, Y⟩ := hCycle hy5 hy3 hxy.symm hx5
  have hyz := X.lowEdge
  have hxz := X.otherLowAdj
  have hz5 := X.otherLowDegree
  have hz' : z = z' := (Y.allLow hyz hz5).resolve_left hxz.ne.symm
  subst z'
  have hya : G.Adj y a := (X.firstCommon X.firstAdj X.firstDegree).2 rfl
  have ha' : a = a' := (Y.firstCommon hya X.firstDegree).1 X.firstAdj
  subst a'
  have hzb : G.Adj z b := (X.secondCommon X.secondAdj X.secondDegree).2 rfl
  have hzc : G.Adj z c := (Y.secondCommon Y.secondAdj Y.secondDegree).2 rfl
  have hynb : ¬ G.Adj y b := fun h => X.endpointsNe ((X.firstCommon X.secondAdj X.secondDegree).1 h).symm
  have hxnc : ¬ G.Adj x c := fun h => Y.endpointsNe ((Y.firstCommon Y.secondAdj Y.secondDegree).1 h).symm
  have hbc : b ≠ c := fun h => hxnc (h ▸ X.secondAdj)
  have hz2 : 2 ≤ (nineteenSixNeighbors G z).card := by
    have hSub : ({b, c} : Finset (Fin 19)) ⊆ nineteenSixNeighbors G z := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzb, X.secondDegree⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzc, Y.secondDegree⟩⟩
    simpa only [card_pair hbc] using card_le_card hSub
  have hz3 : (nineteenSixNeighbors G z).card = 3 := by
    by_contra hNotThree
    have hUpper := hCap hz5
    have hTwo : (nineteenSixNeighbors G z).card = 2 := by omega
    rcases hStar hz5 hTwo hxz.symm hyz.symm hxy with hAll | hAll
    · exact hxnc (hAll hzc (degree_five_six_ne hx5 Y.secondDegree).symm)
    · exact hynb (hAll hzb (degree_five_six_ne hy5 X.secondDegree).symm)
  obtain ⟨y', b', c', r, Z⟩ := hCycle hz5 hz3 hxz.symm hx5
  have hy' : y = y' := (Z.allLow hyz.symm hy5).resolve_left hxyN.symm
  subst y'
  have hb' : b = b' := (Z.firstCommon hzb X.secondDegree).1 X.secondAdj
  subst b'
  have hc' : c = c' := (Z.secondCommon hzc Y.secondDegree).1 Y.secondAdj
  subst c'
  have hpq : p ≠ q := by
    intro h
    have hyp : G.Adj y p := h.symm ▸ Y.middleAdj
    exact X.firstMiddle.ne ((X.firstCommon X.middleAdj X.middleDegree).1 hyp).symm
  have hpr : p ≠ r := by
    intro h
    have hzp : G.Adj z p := h.symm ▸ Z.middleAdj
    exact X.secondMiddle.ne ((X.secondCommon X.middleAdj X.middleDegree).1 hzp).symm
  have hqr : q ≠ r := by
    intro h
    have hzq : G.Adj z q := h.symm ▸ Z.middleAdj
    exact Y.secondMiddle.ne ((Y.secondCommon Y.middleAdj Y.middleDegree).1 hzq).symm
  let F := ([x, y, z, a, b, c, p, q, r] : List (Fin 19)).toFinset
  let U := (univ : Finset (Fin 19)) \ F
  let P : Finset (Fin 19) := {a, b, c}
  have hF : F.card ≤ 9 := List.toFinset_card_le [x, y, z, a, b, c, p, q, r]
  have hU : 10 ≤ U.card := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin]
    omega
  have hPF : P ⊆ F := by simp [P, F, insert_subset_iff, singleton_subset_iff]
  have hDis : Disjoint P U := disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (hPF hu)
  have hP : P.card = 3 := by simp [P, X.endpointsNe, Y.endpointsNe, hbc]
  have hInd : G.IsIndepSet P := by
    intro u hu v hv hne huv
    simp only [P, mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact hne rfl
    · exact X.endpointsNonedge huv
    · exact Y.endpointsNonedge huv
    · exact X.endpointsNonedge huv.symm
    · exact hne rfl
    · exact Z.endpointsNonedge huv
    · exact Y.endpointsNonedge huv.symm
    · exact Z.endpointsNonedge huv.symm
    · exact hne rfl
  have haWidth := degree_six_outer_width_le_two (F := F) X.firstDegree hx5 hy5
    X.middleDegree Y.middleDegree hxyN hpq
    (by simp [F, insert_subset_iff, singleton_subset_iff]) X.firstAdj.symm hya.symm
    X.firstMiddle Y.firstMiddle
  have hbWidth := degree_six_outer_width_le_two (F := F) X.secondDegree hx5 hz5
    X.middleDegree Z.middleDegree hxz.ne hpr
    (by simp [F, insert_subset_iff, singleton_subset_iff]) X.secondAdj.symm hzb.symm
    X.secondMiddle Z.firstMiddle
  have hcWidth := degree_six_outer_width_le_two (F := F) Y.secondDegree hy5 hz5
    Y.middleDegree Z.middleDegree hyz.ne hqr
    (by simp [F, insert_subset_iff, singleton_subset_iff]) Y.secondAdj.symm hzc.symm
    Y.secondMiddle Z.secondMiddle
  have hLower := four_five_independent_cut_width hG (R := univ)
    (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ P) (subset_univ U)
    hDis hInd (by omega) (by omega)
  rw [hP, show fourFiveCommonMissCap 3 = 3 by rfl] at hLower
  have hUpper : (∑ w ∈ P, (U.filter (G.Adj w)).card) ≤ 6 := by
    calc
      _ ≤ ∑ _w ∈ P, 2 := by
        apply sum_le_sum
        intro w hw
        simp only [P, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact haWidth
        · exact hbWidth
        · exact hcWidth
      _ = 6 := by simp [hP]
  omega

end Erdos151.Order67
