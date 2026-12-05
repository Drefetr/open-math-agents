import Order67FourFiveTwentyEdge64Profile
import Order67FourFiveTwentyRoot
import Order67FourFiveOutsideCut
import Order67FourFiveVertexDeletion

/-! Exclude the 64-edge case at order twenty using the checked degree-six links. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem twenty_independent_triple {G : SimpleGraph (Fin 20)} {x y z : Fin 20}
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) :
    G.IsIndepSet ({x, y, z} : Finset (Fin 20)) := by
  intro u hu v hv hne h
  simp only [mem_coe, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact hne rfl
  · exact hxy h
  · exact hxz h
  · exact hxy h.symm
  · exact hne rfl
  · exact hyz h
  · exact hxz h.symm
  · exact hyz h.symm
  · exact hne rfl

open Classical in
/-- Eight high vertices cannot have only four contacts to an independent low triple. -/
private theorem twenty_independent_triple_not_covered_by_four
    {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {H Q C : Finset (Fin 20)}
    (hH : H.card = 8) (hQ : Q.card = 3) (hInd : G.IsIndepSet Q) (hDis : Disjoint Q H)
    (hC : C.card ≤ 4) (hCover : ∀ x ∈ Q, ∀ a ∈ H, G.Adj x a → a ∈ C) : False := by
  have hMiss : 4 ≤ (H \ C).card := by
    have hu := card_sdiff_add_card_eq_card (inter_subset_left : H ∩ C ⊆ H)
    rw [sdiff_inter_self_left] at hu
    have hi := card_le_card (inter_subset_right : H ∩ C ⊆ C)
    omega
  obtain ⟨P, hP, hPSize, hPI⟩ := independent_pair_of_four_le hG hMiss
  have hQP : Disjoint Q P := hDis.mono_right (hP.trans sdiff_subset)
  have hBoth : G.IsIndepSet (Q ∪ P : Finset (Fin 20)) := by
    intro x hx y hy hne h
    rcases mem_union.mp hx with hxQ | hxP <;> rcases mem_union.mp hy with hyQ | hyP
    · exact hInd hxQ hyQ hne h
    · exact (mem_sdiff.mp (hP hyP)).2 (hCover _ hxQ _ (mem_sdiff.mp (hP hyP)).1 h)
    · exact (mem_sdiff.mp (hP hxP)).2 (hCover _ hyQ _ (mem_sdiff.mp (hP hxP)).1 h.symm)
    · exact hPI hxP hyP hne h
  have hFour := four_five_independent_card_le_four hGc hBoth
  rw [card_union_of_disjoint hQP, hQ, hPSize] at hFour
  omega

open Classical in
private theorem twenty_edge64_impossible_of_profiles
    {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 64)
    (hMin : ∀ x, 6 ≤ G.degree x) (hMax : ∀ x, G.degree x ≤ 7)
    (hProfile : ∀ {x}, G.degree x = 6 →
      let H := twentyDegreeNeighbors G 7 x
      let L := twentyDegreeNeighbors G 6 x
      H.card ≤ 2 ∧ (H.card = 2 →
        (∀ a ∈ H, ∀ b ∈ H, a ≠ b → G.Adj a b) ∧
        ∃ a ∈ H, (L.filter (G.Adj a)).card = 2)) : False := by
  let L : Finset (Fin 20) := univ.filter fun x => G.degree x = 6
  let H : Finset (Fin 20) := univ.filter fun x => G.degree x = 7
  let LN := twentyDegreeNeighbors G 6
  let HN := twentyDegreeNeighbors G 7
  let D := L.filter fun x => (HN x).card = 2
  let P (a : Fin 20) := D.filter (G.Adj a)
  have hLD {x} : x ∈ L ↔ G.degree x = 6 := by simp [L]
  have hHD {x} : x ∈ H ↔ G.degree x = 7 := by simp [H]
  have hLN {x y} : y ∈ LN x ↔ y ∈ L ∧ G.Adj x y := by simp [LN, hLD]
  have hHN {x y} : y ∈ HN x ↔ y ∈ H ∧ G.Adj x y := by simp [HN, hHD]
  have hDis : Disjoint L H := disjoint_left.mpr fun x hx hy => by
    have h := hLD.mp hx
    have h' := hHD.mp hy
    omega
  have hUnion : L ∪ H = univ := by
    ext x
    have hLo := hMin x
    have hHi := hMax x
    simp only [mem_union, hLD, hHD, mem_univ, iff_true]
    omega
  have hSize : L.card + H.card = 20 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hDegrees := G.sum_degrees_eq_twice_card_edges
  rw [← hUnion, sum_union hDis, hEdges, sum_congr rfl (fun _ hx => hLD.mp hx),
    sum_congr rfl (fun _ hx => hHD.mp hx), sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hDegrees
  have hHSize : H.card = 8 := by omega
  have hLSize : L.card = 12 := by omega
  have hSplit (x : Fin 20) : (LN x).card + (HN x).card = G.degree x := by
    have hN : LN x ∪ HN x = G.neighborFinset x := by
      ext y
      have hy : y ∈ L ∨ y ∈ H := mem_union.mp (hUnion.symm ▸ mem_univ y)
      simp only [mem_union, hLN, hHN, G.mem_neighborFinset]
      tauto
    have hNDis : Disjoint (LN x) (HN x) :=
      hDis.mono (fun _ hx => (hLN.mp hx).1) (fun _ hx => (hHN.mp hx).1)
    rw [← card_union_of_disjoint hNDis, hN, G.card_neighborFinset_eq_degree]
  have hCap {x} (hx : x ∈ L) : (HN x).card ≤ 2 := (hProfile (hLD.mp hx)).1
  have hCore {x} (hx : x ∈ D) :
      (∀ a ∈ HN x, ∀ b ∈ HN x, a ≠ b → G.Adj a b) ∧
      ∃ a ∈ HN x, ((LN x).filter (G.Adj a)).card = 2 :=
    (hProfile (hLD.mp (mem_filter.mp hx).1)).2 (mem_filter.mp hx).2
  have hDPos : 0 < D.card := by
    by_contra! hEmpty
    have hOne (x) (hx : x ∈ L) : (HN x).card ≤ 1 := by
      have h := hCap hx
      have hxD : x ∉ D := fun hz => (not_lt_of_ge hEmpty) (card_pos.mpr ⟨_, hz⟩)
      have hn : (HN x).card ≠ 2 := fun he => hxD (mem_filter.mpr ⟨hx, he⟩)
      omega
    have hA := card_le_eight_of_independent_two (T := L) hG (fun Q hQL hQI => by
      by_contra! hLarge
      obtain ⟨T, hTQ, hTSize⟩ := exists_subset_card_eq (show 3 ≤ Q.card by omega)
      let C := T.biUnion HN
      have hC : C.card ≤ 4 := by
        change (T.biUnion HN).card ≤ 4
        have hU := card_biUnion_le (s := T) (t := HN)
        have hSum := sum_le_sum (s := T) (fun x hx => hOne x (hQL (hTQ hx)))
        rw [sum_const, smul_eq_mul, hTSize] at hSum
        omega
      exact twenty_independent_triple_not_covered_by_four hG hGc hHSize hTSize
        (hQI.mono (coe_subset.mpr hTQ)) (hDis.mono_left (hTQ.trans hQL)) hC
        (fun x hx a ha hadj => mem_biUnion.mpr ⟨x, hx, hHN.mpr ⟨ha, hadj⟩⟩))
    omega
  have hCommonMiss {x y} (hxy : x ≠ y) (hBound : ((LN x) ∪ (LN y)).card < 10) :
      ∃ z ∈ L, z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
    let Bad : Finset (Fin 20) := {x, y} ∪ (LN x ∪ LN y)
    have hBad : Bad.card < 12 := by
      have h := card_union_le ({x, y} : Finset (Fin 20)) (LN x ∪ LN y)
      rw [card_pair hxy] at h
      exact h.trans_lt (by omega)
    have hPos : 0 < (L \ Bad).card := by
      by_contra! hZero
      have hSub : L ⊆ Bad := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
      have h := card_le_card hSub
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    obtain ⟨hzL, hNot⟩ := mem_sdiff.mp hz
    have h' : z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
      simpa [Bad, hLN, hzL, not_or, and_assoc] using hNot
    exact ⟨z, hzL, h'⟩
  have hTriple {x y z : Fin 20} {C : Finset (Fin 20)} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
      (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
      (han : ¬ G.Adj x y) (hbn : ¬ G.Adj x z) (hcn : ¬ G.Adj y z)
      (hC : C.card ≤ 4) (hxC : HN x ⊆ C) (hyC : HN y ⊆ C) (hzC : HN z ⊆ C) : False := by
    have hQ : ({x, y, z} : Finset (Fin 20)).card = 3 := by simp [hxy, hzx.symm, hzy.symm]
    have hQL : ({x, y, z} : Finset (Fin 20)) ⊆ L := by
      simp [insert_subset_iff, singleton_subset_iff, hx, hy, hz]
    apply twenty_independent_triple_not_covered_by_four hG hGc hHSize hQ
      (twenty_independent_triple han hbn hcn) (hDis.mono_left hQL) hC
    intro u hu a ha hAdj
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hxC (hHN.mpr ⟨ha, hAdj⟩)
    · exact hyC (hHN.mpr ⟨ha, hAdj⟩)
    · exact hzC (hHN.mpr ⟨ha, hAdj⟩)
  have hSharedOne {x y z a} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
      (hxy : x ≠ y) (hone : (HN x).card = 1) (hax : a ∈ HN x) (hay : a ∈ HN y)
      (hxz : G.Adj x z) (hyz : G.Adj y z) : G.Adj x y := by
    by_contra hNo
    have hInt : 0 < (LN x ∩ LN y).card := card_pos.mpr ⟨z,
      mem_inter.mpr ⟨hLN.mpr ⟨hz, hxz⟩, hLN.mpr ⟨hz, hyz⟩⟩⟩
    have hUnionLow := card_union_add_card_inter (LN x) (LN y)
    have hX6 := hLD.mp hx
    have hY6 := hLD.mp hy
    have hX := hSplit x
    have hY := hSplit y
    have hyPos : 0 < (HN y).card := card_pos.mpr ⟨a, hay⟩
    obtain ⟨w, hw, hwx, hwy, hxw, hyw⟩ := hCommonMiss hxy (by omega)
    have hxSub : HN x ⊆ HN y := by
      have hEq : ({a} : Finset (Fin 20)) = HN x := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr hax) (by simpa using hone.le)
      rw [← hEq, singleton_subset_iff]
      exact hay
    let C := HN y ∪ HN w
    have hC : C.card ≤ 4 := (card_union_le _ _).trans (by have := hCap hy; have := hCap hw; omega)
    exact hTriple hx hy hw hxy hwx hwy hNo hxw hyw hC
      (hxSub.trans subset_union_left) subset_union_left subset_union_right
  have hPairInjective {x y} (hx : x ∈ D) (hy : y ∈ D) (hEq : HN x = HN y) : x = y := by
    by_contra hne
    obtain ⟨hxL, hxTwo⟩ := mem_filter.mp hx
    obtain ⟨hyL, hyTwo⟩ := mem_filter.mp hy
    have hNo : ¬ G.Adj x y := by
      intro hxy
      have hK : G.IsNClique 2 (HN x) := ⟨fun a ha b hb hab => (hCore hx).1 a ha b hb hab, hxTwo⟩
      have hKx := hK.insert (a := x) (fun a ha => (hHN.mp ha).2)
      apply hG _ (hKx.insert (a := y) ?_)
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hxy.symm
      · exact (hHN.mp (hEq ▸ ha)).2
    have hSum := card_union_le (LN x) (LN y)
    have hX := hSplit x
    have hY := hSplit y
    have hX6 := hLD.mp hxL
    have hY6 := hLD.mp hyL
    obtain ⟨w, hw, hwx, hwy, hxw, hyw⟩ := hCommonMiss hne (by omega)
    let C := HN x ∪ HN w
    have hC : C.card ≤ 4 := (card_union_le _ _).trans (by have := hCap hw; omega)
    exact hTriple hxL hyL hw hne hwx hwy hNo hxw hyw hC subset_union_left
      (by rw [← hEq]; exact subset_union_left) subset_union_right
  have hPBound (a : Fin 20) (ha : a ∈ H) : (P a).card ≤ 3 := by
    have hOther (x : P a) : ∃ b ∈ HN a, HN x = {a, b} := by
      obtain ⟨hxD, hax⟩ := mem_filter.mp x.property
      have haN : a ∈ HN x := hHN.mpr ⟨ha, hax.symm⟩
      have hxTwo := (mem_filter.mp hxD).2
      have hOne : ((HN x).erase a).card = 1 := by rw [card_erase_of_mem haN, hxTwo]
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < ((HN x).erase a).card by omega)
      obtain ⟨hbne, hbN⟩ := mem_erase.mp hb
      have hbn : b ∈ HN a := hHN.mpr ⟨(hHN.mp hbN).1, (hCore hxD).1 a haN b hbN hbne.symm⟩
      have hSub : ({a, b} : Finset (Fin 20)) ⊆ HN x := insert_subset haN (singleton_subset_iff.mpr hbN)
      have hEq := eq_of_subset_of_card_le hSub (by rw [hxTwo, card_pair hbne.symm])
      exact ⟨b, hbn, hEq.symm⟩
    choose b hb hEq using hOther
    have hInject : Function.Injective b := by
      intro x y h
      apply Subtype.ext
      exact hPairInjective (mem_filter.mp x.property).1 (mem_filter.mp y.property).1
        (by rw [hEq x, hEq y, h])
    have hHigh := card_le_card_of_injOn (s := (P a).attach) (t := HN a) b
      (fun x _ => hb x) hInject.injOn
    have hLow := card_le_card (s := P a) (t := LN a) (fun _ h => hLN.mpr
      ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
    have hSum := hSplit a
    rw [hHD.mp ha] at hSum
    rw [card_attach] at hHigh
    omega
  have hLargePoint {x a} (hx : x ∈ D) (ha : a ∈ HN x) (hTwo : ((LN x).filter (G.Adj a)).card = 2) :
      x ∈ P a ∧ (P a).card = 3 ∧ ∀ y ∈ P a, y ≠ x → G.Adj x y := by
    let J := (LN x).filter (G.Adj a)
    have hJ : J.card = 2 := hTwo
    obtain ⟨haH, hxa⟩ := hHN.mp ha
    have hxP : x ∈ P a := mem_filter.mpr ⟨hx, hxa.symm⟩
    have hJP : J ⊆ P a := by
      intro u hu
      obtain ⟨huN, hau⟩ := mem_filter.mp hu
      obtain ⟨huL, hxu⟩ := hLN.mp huN
      by_cases huD : (HN u).card = 2
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨huL, huD⟩, hau⟩
      have haU : a ∈ HN u := hHN.mpr ⟨haH, hau.symm⟩
      have hPos : 0 < (HN u).card := card_pos.mpr ⟨a, haU⟩
      have hCapU := hCap huL
      have hOne : (HN u).card = 1 := by omega
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (J.erase u).card by rw [card_erase_of_mem hu, hJ]; decide)
      obtain ⟨hvne, hvJ⟩ := mem_erase.mp hv
      obtain ⟨hvN, hav⟩ := mem_filter.mp hvJ
      obtain ⟨hvL, hxv⟩ := hLN.mp hvN
      have huv := hSharedOne huL hvL (mem_filter.mp hx).1 hvne.symm hOne haU
        (hHN.mpr ⟨haH, hav.symm⟩) hxu.symm hxv.symm
      exact (residual_neighbor_triple_triangle_free hG hxa.symm hau hav ⟨hxu, hxv, huv⟩).elim
    have hxJ : x ∉ J := fun h => (hLN.mp (mem_filter.mp h).1).2.ne rfl
    have hJSize := card_le_card (insert_subset hxP hJP)
    rw [card_insert_of_notMem hxJ, hJ] at hJSize
    have hPSize : (P a).card = 3 := le_antisymm (hPBound a haH) hJSize
    have hSub : J ⊆ (P a).erase x := fun y hy =>
      mem_erase.mpr ⟨fun h => hxJ (h ▸ hy), hJP hy⟩
    have hEq : J = (P a).erase x := eq_of_subset_of_card_le hSub
      (by rw [card_erase_of_mem hxP, hPSize, hJ])
    exact ⟨hxP, hPSize, fun y hy hne => (hLN.mp (mem_filter.mp
      (hEq.symm ▸ mem_erase.mpr ⟨hne, hy⟩)).1).2⟩
  have hAssign (x : D) : ∃ a ∈ HN x, ((LN x).filter (G.Adj a)).card = 2 := (hCore x.property).2
  choose a ha hPair using hAssign
  have hAssignInj : Function.Injective a := by
    intro x y h
    by_contra hxy
    have hne : (x : Fin 20) ≠ (y : Fin 20) := fun e => hxy (Subtype.ext e)
    obtain ⟨hxP, hxSize, hxAdj⟩ := hLargePoint x.property (ha x) (hPair x)
    obtain ⟨hyP, _, hyAdj⟩ := hLargePoint y.property (ha y) (hPair y)
    rw [← h] at hyP hyAdj
    have hDel : (((P (a x)).erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hyP⟩), card_erase_of_mem hxP, hxSize]
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (((P (a x)).erase x).erase y).card by omega)
    obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
    obtain ⟨hzx, hzP⟩ := mem_erase.mp hz'
    exact residual_neighbor_triple_triangle_free hG (mem_filter.mp hxP).2
      (mem_filter.mp hyP).2 (mem_filter.mp hzP).2 ⟨hxAdj _ hyP hne.symm, hxAdj _ hzP hzx, hyAdj _ hzP hzy⟩
  let Large := H.filter fun a => (P a).card = 3
  have hLarge : D.card ≤ Large.card := by
    have h := card_le_card_of_injOn (s := D.attach) (t := Large) a
      (fun x _ => mem_filter.mpr ⟨(hHN.mp (ha x)).1, (hLargePoint x.property (ha x) (hPair x)).2.1⟩)
      hAssignInj.injOn
    simpa only [card_attach] using h
  have hTwice : (∑ a ∈ H, (P a).card) = 2 * D.card := by
    have hN (x : Fin 20) : H.filter (G.Adj x) = HN x := by ext y; simp [hHN]
    change (∑ a ∈ H, (D.filter (G.Adj a)).card) = 2 * D.card
    rw [sum_induced_cross_contacts_comm D H, sum_congr rfl (fun x hx =>
      (congrArg card (hN x)).trans (mem_filter.mp hx).2), sum_const, smul_eq_mul, Nat.mul_comm]
  have hThrice : 3 * Large.card ≤ ∑ a ∈ H, (P a).card := by
    calc
      3 * Large.card = ∑ a ∈ Large, (P a).card := by
        rw [sum_congr rfl (fun a ha => (mem_filter.mp ha).2), sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega

open Classical in
/-- The order-nineteen floor of 57 rules out 64 edges at order twenty. -/
theorem four_five_twenty_edge64_impossible {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 64)
    (hFloor : ∀ (B : SimpleGraph (Fin 19)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → 57 ≤ B.edgeFinset.card) : False := by
  have hMin := four_five_twenty_sparse_min_degree hG hGc hEdges.le
  have hMax (x : Fin 20) : G.degree x ≤ 7 := by
    have h := four_five_degree_budget_of_deletion hG hGc hFloor x
    omega
  exact twenty_edge64_impossible_of_profiles hG hGc hEdges hMin hMax
    (twenty_edge64_degree_six_high_profile hG hGc hEdges.le hMin hMax)

end Erdos151.Order67
