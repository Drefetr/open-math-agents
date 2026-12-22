import Order67AtMostThreeHighVerifiedFloors
import Order67TenAnchorLinkCaps

/-! Rank and avoidance reductions for the at-most-four-high branch.

The geometric avoidability argument remains a separate obligation.  These
lemmas keep its required interface explicit while the independent floor
modules are awaiting verification.
-/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- At independence eleven through thirteen, a maximum set contains all
four high vertices. -/
theorem four_highs_contained_of_independence_eleven_to_thirteen
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hH : H.card = 4) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hI : G.IsIndepSet I) (hSize : I.card = G.indepNum) : H ⊆ I := by
  have hLocal := ordinary_local_of_maximum_independent hI hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I)
    (r := G.indepNum) (fun v _ => bare_degree_le_independence_number G v)
  have hWidth : (I ∩ H).card ≤ 4 := (card_le_card inter_subset_right).trans_eq hH
  have hPart := card_sdiff_add_card_inter I H
  have hFull : (I ∩ H).card = 4 := by
    have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
    rcases hCases with h11 | h12 | h13
    · have hFloor := effective_floor_at_local_eleven hG hNo14 hI hLocal (by omega)
      rw [h11] at hCap
      omega
    · have hFloor := effective_floor_at_local_twelve hG hNo14 hI hLocal (by omega)
      rw [h12] at hCap
      omega
    · have hFloor := effective_floor_at_independent_thirteen hNo14 hI (by omega)
      rw [h13] at hCap
      omega
  have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
  intro v hv
  have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
  exact (mem_inter.mp hv').1

open Classical in
/-- If every selected high has bare grade at most eight, the nine-floor
forces at least three highs into a maximum nine-set. -/
theorem four_high_nine_set_has_three_of_grade_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) : 3 ≤ (I ∩ H).card := by
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_nine hG hNo14 hI hLocal hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 8)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
/-- If all maximum nine-sets contain at least three of four marked vertices,
and each marked vertex is avoided by one such set, then the four marked
vertices are independent. -/
theorem four_highs_independent_of_avoidable_triples
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 4)
    (hTriple : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → 3 ≤ (I ∩ H).card)
    (hAvoid : ∀ u ∈ H, ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I) :
    G.IsIndepSet H := by
  intro x hx y hy hxy hEdge
  have hRemaining : 0 < ((H.erase x).erase y).card := by
    have hy' : y ∈ H.erase x := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    rw [card_erase_of_mem hy', card_erase_of_mem hx, hH]
    decide
  obtain ⟨u, hu⟩ := card_pos.mp hRemaining
  have huH : u ∈ H := mem_of_mem_erase (mem_of_mem_erase hu)
  have hux : u ≠ x := (mem_erase.mp (mem_of_mem_erase hu)).1
  have huy : u ≠ y := (mem_erase.mp hu).1
  obtain ⟨I, hI, hI9, huI⟩ := hAvoid u huH
  have hThree := hTriple I hI hI9
  have hSub : I ∩ H ⊆ H.erase u := by
    intro v hv
    exact mem_erase.mpr ⟨fun hvu => huI (hvu ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hErase : (H.erase u).card = 3 := by rw [card_erase_of_mem huH, hH]
  have hEq : I ∩ H = H.erase u := eq_of_subset_of_card_le hSub (by omega)
  have hxI : x ∈ I := (mem_inter.mp (hEq.symm ▸ mem_erase.mpr ⟨Ne.symm hux, hx⟩)).1
  have hyI : y ∈ I := (mem_inter.mp (hEq.symm ▸ mem_erase.mpr ⟨Ne.symm huy, hy⟩)).1
  exact hI hxI hyI hxy hEdge

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- The counting core of the six-neighbor avoidability argument.  Once at
least 57 outsiders meet six independent anchors and each one-contact fiber
has at most five elements, at least 84 contacts are forced. -/
theorem six_anchor_contact_floor_of_private_fibers
    {G : SimpleGraph (Fin 67)} {C W : Finset (Fin 67)}
    (hC : C.card = 6) (hW : 57 ≤ W.card)
    (hDom : ∀ x ∈ W, 0 < (C.filter (G.Adj x)).card)
    (hFib : ∀ a ∈ C,
      (W.filter fun x => C.filter (G.Adj x) = {a}).card ≤ 5) :
    84 ≤ ∑ x ∈ W, (C.filter (G.Adj x)).card := by
  let contact (x : Fin 67) := (C.filter (G.Adj x)).card
  let F := W.filter fun x => contact x = 1
  let fiber (a : Fin 67) := F.filter fun x => C.filter (G.Adj x) = {a}
  have hDisjoint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (fiber a) (fiber b) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (singleton_inj.mp ((mem_filter.mp hxa).2.symm.trans (mem_filter.mp hxb).2))
  have hUnion : C.biUnion fiber = F := by
    ext x
    simp only [mem_biUnion]
    constructor
    · rintro ⟨a, _, hx⟩
      exact (mem_filter.mp hx).1
    · intro hx
      have hOne : (C.filter (G.Adj x)).card = 1 := (mem_filter.mp hx).2
      obtain ⟨a, ha⟩ := card_eq_one.mp hOne
      have haN : a ∈ C.filter (G.Adj x) := by rw [ha]; simp
      exact ⟨a, (mem_filter.mp haN).1, mem_filter.mpr ⟨hx, ha⟩⟩
  have hF : F.card ≤ 30 := by
    rw [← hUnion, card_biUnion hDisjoint]
    have hEach (a : Fin 67) (ha : a ∈ C) : (fiber a).card ≤ 5 := by
      have hSub : fiber a ⊆ W.filter (fun x => C.filter (G.Adj x) = {a}) := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
      exact (card_le_card hSub).trans (hFib a ha)
    have h := sum_le_sum (s := C) hEach
    simpa [hC] using h
  have hEach (x : Fin 67) (hx : x ∈ W) :
      2 ≤ contact x + (if contact x = 1 then 1 else 0) := by
    have hp := hDom x hx
    change 0 < contact x at hp
    by_cases hOne : contact x = 1 <;> simp [hOne] <;> omega
  have hTotal := sum_le_sum (s := W) hEach
  have hFcount : (∑ x ∈ W, if contact x = 1 then 1 else 0) = F.card := by
    rw [← sum_filter]
    simp [F]
  simp only [sum_add_distrib] at hTotal
  rw [hFcount] at hTotal
  simp only [sum_const, smul_eq_mul] at hTotal
  change 84 ≤ ∑ x ∈ W, contact x
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A maximum independent eight-set after removing one vertex retains at
most four of its ordinary neighbors. -/
theorem maximum_eight_in_vertex_deleted_graph_neighbor_cap
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hI : G.IsIndepSet I) (hIu : u ∉ I) (hI8 : I.card = 8)
    (hMax : ∀ J ⊆ univ \ {u}, G.IsIndepSet J → J.card ≤ I.card) :
    (I.filter (G.Adj u)).card ≤ 4 := by
  let L : Finset (Fin 67) := univ \ {u}
  have hIL : I ⊆ L := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _, by simpa using (fun h : v = u => hIu (h ▸ hv))⟩
  have hL : L.card = 66 := by simp [L, card_sdiff]
  have hInc := induced_maximum_independent_contact_floor hG hI hIL hMax
  rw [hL, hI8] at hInc
  have hSumDegree : (∑ v ∈ I, G.degree v) ≤ 104 := by
    have h := sum_le_sum (s := I) (fun v _ => hDegree v)
    simpa [hI8] using h
  have hSplit : (∑ v ∈ I, (L.filter (G.Adj v)).card) +
      (∑ v ∈ I, (({u} : Finset (Fin 67)).filter (G.Adj v)).card) = ∑ v ∈ I, G.degree v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G {u} v)
  have hContact : (∑ v ∈ I, (({u} : Finset (Fin 67)).filter (G.Adj v)).card) =
      (I.filter (G.Adj u)).card := by
    calc
      _ = ∑ v ∈ I, if G.Adj u v then 1 else 0 := by
        apply sum_congr rfl
        intro v hv
        by_cases huv : G.Adj u v
        · have hEq : ({u} : Finset (Fin 67)).filter (G.Adj v) = {u} := by
            apply filter_eq_self.mpr
            intro x hx
            have hxu : x = u := mem_singleton.mp hx
            subst x
            exact huv.symm
          rw [hEq]
          simp [huv]
        · have hvu : ¬ G.Adj v u := fun h => huv h.symm
          simp [huv, hvu]
      _ = _ := by rw [← sum_filter]; simp
  rw [hContact] at hSplit
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- In the vertex-deleted eight-independence case, each ordinary-private
fiber of six independent neighbors has at most five vertices. -/
theorem six_neighbor_private_fiber_le_five
    {G : SimpleGraph (Fin 67)} {C W : Finset (Fin 67)} {u a : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hC : G.IsIndepSet C) (hC6 : C.card = 6)
    (hNeighbors : ∀ v ∈ C, G.Adj u v)
    (hW : W ⊆ univ \ insert u C) (ha : a ∈ C)
    (hMax : ∀ J ⊆ univ \ {u}, G.IsIndepSet J → J.card ≤ 8)
    :
    (W.filter fun x => C.filter (G.Adj x) = {a}).card ≤ 5 := by
  let F := W.filter fun x => C.filter (G.Adj x) = {a}
  have hAt (x : Fin 67) (hx : x ∈ F) : G.Adj x a := by
    have heq := (mem_filter.mp hx).2
    have hmem : a ∈ C.filter (G.Adj x) := by rw [heq]; simp
    exact (mem_filter.mp hmem).2
  have hTriangle : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
    intro T hTF hT
    have hFour := hT.insert (a := a) (fun x hx => (hAt x (hTF hx)).symm)
    exact hG _ hFour
  have hSmall : ∀ J ⊆ F, G.IsIndepSet J → J.card ≤ 2 := by
    intro J hJF hJ
    by_contra! hLarge
    obtain ⟨T, hTJ, hT3⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
    have hTF : T ⊆ F := hTJ.trans hJF
    have hTInd := hJ.mono (coe_subset.mpr hTJ)
    let B := C.erase a
    let K := B ∪ T
    have hBInd : G.IsIndepSet B := hC.mono (coe_subset.mpr (erase_subset a C))
    have hMiss (x : Fin 67) (hx : x ∈ B) (y : Fin 67) (hy : y ∈ T) :
        ¬ G.Adj x y := by
      intro hxy
      have heq := (mem_filter.mp (hTF hy)).2
      have hmem : x ∈ C.filter (G.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase hx, hxy.symm⟩
      rw [heq] at hmem
      exact (ne_of_mem_erase hx) (mem_singleton.mp hmem)
    have hKInd : G.IsIndepSet K := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hBInd hx hy hxy hEdge
      · exact hMiss x hx y hy hEdge
      · exact hMiss y hy x hx hEdge.symm
      · exact hTInd hx hy hxy hEdge
    have hBSub : B ⊆ univ \ {u} := by
      intro x hx
      have hux := hNeighbors x (mem_of_mem_erase hx)
      exact mem_sdiff.mpr ⟨mem_univ _, by simpa using hux.ne.symm⟩
    have hTSub : T ⊆ univ \ {u} := by
      intro x hx
      have hxW := (mem_filter.mp (hTF hx)).1
      have hxOut := (mem_sdiff.mp (hW hxW)).2
      exact mem_sdiff.mpr ⟨mem_univ _, by
        intro hxU
        exact hxOut (mem_insert.mpr (Or.inl (mem_singleton.mp hxU)))⟩
    have hKSub : K ⊆ univ \ {u} := union_subset hBSub hTSub
    have hDis : Disjoint B T := Finset.disjoint_left.mpr (by
      intro x hxB hxT
      have hxW := (mem_filter.mp (hTF hxT)).1
      exact (mem_sdiff.mp (hW hxW)).2 (mem_insert.mpr (Or.inr (mem_of_mem_erase hxB))))
    have hK8 : K.card = 8 := by
      dsimp [K, B]
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hC6, hT3]
    have huK : u ∉ K := by
      intro hu
      exact (mem_sdiff.mp (hKSub hu)).2 (mem_singleton_self u)
    have hMaximum : ∀ J ⊆ univ \ {u}, G.IsIndepSet J → J.card ≤ K.card := by
      intro J hSub hInd
      have h := hMax J hSub hInd
      omega
    have hCap := maximum_eight_in_vertex_deleted_graph_neighbor_cap hG hDegree
      hKInd huK hK8 hMaximum
    have hFive : 5 ≤ (K.filter (G.Adj u)).card := by
      have hSub : B ⊆ K.filter (G.Adj u) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_union_left T hx, hNeighbors x (mem_of_mem_erase hx)⟩
      have h := card_le_card hSub
      dsimp [B] at h
      rw [card_erase_of_mem ha, hC6] at h
      omega
    omega
  exact triangleFree_independentTwo_card_le_five hTriangle hSmall

end Erdos151.Order67


namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A six-neighbor set cannot have 57 dominated outsiders with at most
72 total contacts if the vertex-deleted independence number is at most eight. -/
theorem six_neighbor_dominated_outsiders_impossible
    {G : SimpleGraph (Fin 67)} {C W : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hC : G.IsIndepSet C) (hC6 : C.card = 6)
    (hNeighbors : ∀ v ∈ C, G.Adj u v)
    (hW : W ⊆ univ \ insert u C) (hW57 : 57 ≤ W.card)
    (hDom : ∀ x ∈ W, 0 < (C.filter (G.Adj x)).card)
    (hContacts : (∑ x ∈ W, (C.filter (G.Adj x)).card) ≤ 72)
    (hMax : ∀ J ⊆ univ \ {u}, G.IsIndepSet J → J.card ≤ 8) : False := by
  have hFib (a : Fin 67) (ha : a ∈ C) :
      (W.filter fun x => C.filter (G.Adj x) = {a}).card ≤ 5 :=
    six_neighbor_private_fiber_le_five hG hDegree hC hC6 hNeighbors hW ha hMax
  have hFloor := six_anchor_contact_floor_of_private_fibers hC6 hW57 hDom hFib
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Six independent neighbors force an independent nine-set avoiding their
common neighbor, under the order-67 degree bound. -/
theorem six_independent_neighbors_force_avoiding_nine
    {G : SimpleGraph (Fin 67)} {C : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hC : G.IsIndepSet C) (hC6 : C.card = 6)
    (hNeighbors : ∀ v ∈ C, G.Adj u v) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I := by
  by_contra hNo
  have hMax : ∀ J ⊆ univ \ {u}, G.IsIndepSet J → J.card ≤ 8 := by
    intro J hSub hInd
    by_contra! hLarge
    obtain ⟨I, hIJ, hI9⟩ := exists_subset_card_eq (show 9 ≤ J.card by omega)
    have huI : u ∉ I := by
      intro huI
      exact (mem_sdiff.mp (hSub (hIJ huI))).2 (mem_singleton_self u)
    exact hNo ⟨I, hInd.mono (coe_subset.mpr hIJ), hI9, huI⟩
  have huC : u ∉ C := fun hu => G.irrefl (hNeighbors u hu)
  let O := univ \ insert u C
  let M := O.filter fun x => (C.filter (G.Adj x)).card = 0
  let W := O.filter fun x => 0 < (C.filter (G.Adj x)).card
  have hO60 : O.card = 60 := by simp [O, card_sdiff, card_insert_of_notMem huC, hC6]
  have hNoContacts (x : Fin 67) (hx : x ∈ M) (v : Fin 67) (hv : v ∈ C) :
      ¬ G.Adj x v := by
    intro hxv
    have hPos : 0 < (C.filter (G.Adj x)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hxv⟩⟩
    have hZero := (mem_filter.mp hx).2
    omega
  have hClique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    have hxO := (mem_filter.mp hx).1
    have hyO := (mem_filter.mp hy).1
    have hxNew : x ∉ C := by
      intro hxC
      exact (mem_sdiff.mp hxO).2 (mem_insert.mpr (Or.inr hxC))
    have hyNew : y ∉ insert x C := by
      intro hyI
      rcases mem_insert.mp hyI with hyx | hyC
      · exact hxy hyx.symm
      · exact (mem_sdiff.mp hyO).2 (mem_insert.mpr (Or.inr hyC))
    let I := insert y (insert x C)
    have hXInd : G.IsIndepSet (insert x C : Finset (Fin 67)) :=
      indep_insert_of_misses hC (fun v hv => hNoContacts x hx v hv)
    have hInd : G.IsIndepSet I := indep_insert_of_misses hXInd (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact fun hyx => hNot hyx.symm
      · exact hNoContacts y hy v hv)
    have hI8 : I.card = 8 := by
      dsimp [I]
      rw [card_insert_of_notMem hyNew, card_insert_of_notMem hxNew, hC6]
    have huI : u ∉ I := by
      intro huI
      rcases mem_insert.mp huI with huy | huI
      · exact (mem_sdiff.mp hyO).2 (mem_insert.mpr (Or.inl huy.symm))
      · rcases mem_insert.mp huI with hux | huI
        · exact (mem_sdiff.mp hxO).2 (mem_insert.mpr (Or.inl hux.symm))
        · exact huC huI
    have hImax : ∀ J ⊆ univ \ {u}, G.IsIndepSet J → J.card ≤ I.card := by
      intro J hSub hIndJ
      have h := hMax J hSub hIndJ
      omega
    have hCap := maximum_eight_in_vertex_deleted_graph_neighbor_cap hG hDegree hInd huI hI8 hImax
    have hSix : 6 ≤ (I.filter (G.Adj u)).card := by
      have hSub : C ⊆ I.filter (G.Adj u) := by
        intro v hv
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv), hNeighbors v hv⟩
      have h := card_le_card hSub
      omega
    omega
  have hM : M.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨T, hTM, hT4⟩ := exists_subset_card_eq (show 4 ≤ M.card by omega)
    exact hG T ⟨hClique.subset (coe_subset.mpr hTM), hT4⟩
  have hMW : M ∪ W = O := by
    ext x
    simp only [M, W, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hZero : (C.filter (G.Adj x)).card = 0
      · exact Or.inl ⟨hx, hZero⟩
      · exact Or.inr ⟨hx, Nat.pos_of_ne_zero hZero⟩
  have hW57 : 57 ≤ W.card := by
    have h := card_union_le M W
    rw [hMW, hO60] at h
    omega
  have hContact (v : Fin 67) (hv : v ∈ C) : (W.filter (G.Adj v)).card ≤ 12 := by
    have hvu := hNeighbors v hv
    have huNot : u ∉ W := by
      intro huW
      exact (mem_sdiff.mp ((mem_filter.mp huW).1)).2 (mem_insert_self u C)
    have hSub : insert u (W.filter (G.Adj v)) ⊆ G.neighborFinset v := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset v _).mpr hvu.symm
      · exact (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun hu => huNot (mem_filter.mp hu).1)] at h
    have hN : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
    rw [hN] at h
    have hd := hDegree v
    omega
  have hCount : (∑ x ∈ W, (C.filter (G.Adj x)).card) =
      ∑ v ∈ C, (W.filter (G.Adj v)).card := by
    have hAt (v : Fin 67) (hv : v ∈ C) :
        (W.filter (G.Adj v)).card = (W.bipartiteAbove G.Adj v).card := by
      rfl
    rw [sum_congr rfl hAt, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply sum_congr rfl
    intro x hx
    congr 1
    ext v
    simp [mem_bipartiteBelow, G.adj_comm x v]
  have hContactSum : (∑ x ∈ W, (C.filter (G.Adj x)).card) ≤ 72 := by
    rw [hCount]
    have h := sum_le_sum (s := C) hContact
    simpa [hC6] using h
  exact six_neighbor_dominated_outsiders_impossible hG hDegree hC hC6 hNeighbors
    (filter_subset _ _) hW57 (fun x hx => (mem_filter.mp hx).2) hContactSum hMax

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- At independence nine, a seven-low-spoke vertex cannot have bare grade
nine: its bare-neighborhood nine-set would pay seven units of excess. -/
theorem seven_low_spokes_excludes_bare_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : bareContacts G (univ \ H) u = 7) : bareDegree G u ≤ 8 := by
  have hGrade := bare_degree_le_independence_number G u
  by_contra! hLarge
  have hGrade9 : bareDegree G u = 9 := by omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI9 : I.card = 9 := by simpa [I, bareDegree] using hGrade9
  have huI : u ∉ I := by
    intro hu
    exact G.irrefl (mem_filter.mp hu).2.1
  have hLow7 : (I \ H).card = 7 := by
    change (univ.filter (Bare G u) \ H).card = 7
    have hEq : univ.filter (Bare G u) \ H = (univ \ H).filter (Bare G u) := by
      ext x
      simp [and_comm]
    rw [hEq]
    exact hSpokes
  have hPart := card_sdiff_add_card_inter I H
  have hHigh : (I ∩ H).card = 2 := by omega
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hContact : bareContacts G I u = 9 := by
    have hEq : I.filter (Bare G u) = I := by
      ext x
      simp [I]
    change (I.filter (Bare G u)).card = 9
    rw [hEq, hI9]
  have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, huI⟩
  have hExcess := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) huOut
  rw [hContact] at hExcess
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- At independence nine, four highs cannot include an eight-low-spoke
vertex. -/
theorem four_highs_no_eight_low_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hH4 : H.card = 4) (huH : u ∈ H)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hDegree : ∀ v, G.degree v ≤ 13) :
    bareContacts G (univ \ H) u ≤ 7 := by
  by_contra! hLarge
  let L : Finset (Fin 67) := univ \ H
  let C := L.filter (Bare G u)
  have hCSub : C ⊆ L := filter_subset _ _
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G L u
  have hLowMax (J : Finset (Fin 67)) (hJL : J ⊆ L) (hJ : G.IsIndepSet J) : J.card ≤ 8 :=
    nine_independence_low_set_card_le_eight hG hNo14 hAlpha hLow hJ hJL
  have hC8 : C.card = 8 := by
    have h := hLowMax C hCSub hCInd
    change 8 ≤ C.card at hLarge
    omega
  have hCMax : ∀ J ⊆ L, G.IsIndepSet J → J.card ≤ C.card := by
    intro J hJL hJ
    have h := hLowMax J hJL hJ
    omega
  have hL63 : L.card = 63 := by simp [L, card_sdiff, hH4]
  have hInc := induced_maximum_independent_contact_floor hG hCInd hCSub hCMax
  rw [hL63, hC8] at hInc
  have hDegreeSum : (∑ v ∈ C, G.degree v) ≤ 104 := by
    have h := sum_le_sum (s := C) (fun v _ => hDegree v)
    simpa [hC8] using h
  have hSplit : (∑ v ∈ C, (L.filter (G.Adj v)).card) +
      (∑ v ∈ C, (H.filter (G.Adj v)).card) = ∑ v ∈ C, G.degree v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
  have hHighSum : (∑ v ∈ C, (H.filter (G.Adj v)).card) ≤ 10 := by omega
  have hSwap : (∑ v ∈ C, (H.filter (G.Adj v)).card) =
      ∑ w ∈ H, (C.filter (G.Adj w)).card := by
    have hAt (w : Fin 67) (hw : w ∈ H) :
        (C.filter (G.Adj w)).card = (C.bipartiteAbove G.Adj w).card := by
      rfl
    rw [sum_congr rfl hAt, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply sum_congr rfl
    intro v hv
    congr 1
    ext w
    simp [mem_bipartiteBelow, G.adj_comm v w]
  have huCount : (C.filter (G.Adj u)).card = 8 := by
    have hEq : C.filter (G.Adj u) = C := by
      ext v
      simp only [mem_filter]
      exact ⟨fun h => h.1, fun hv => ⟨hv, (mem_filter.mp hv).2.1⟩⟩
    rw [hEq, hC8]
  have hMiss : ∃ w ∈ H.erase u, ∀ v ∈ C, ¬ G.Adj w v := by
    by_contra! hEvery
    have hPos (w : Fin 67) (hw : w ∈ H.erase u) :
        1 ≤ (C.filter (G.Adj w)).card := by
      obtain ⟨v, hv, hwv⟩ := hEvery w hw
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hwv⟩⟩
    have hSum := sum_le_sum (s := H.erase u) hPos
    have hOthers : 3 ≤ ∑ w ∈ H.erase u, (C.filter (G.Adj w)).card := by
      simpa [card_erase_of_mem huH, hH4] using hSum
    have hTotal := sum_erase_add (s := H) (f := fun w => (C.filter (G.Adj w)).card) huH
    rw [hSwap] at hHighSum
    rw [huCount] at hTotal
    omega
  obtain ⟨w, hw, hwMiss⟩ := hMiss
  have hwH := mem_of_mem_erase hw
  have hwC : w ∉ C := fun hwC => (mem_sdiff.mp (hCSub hwC)).2 hwH
  let I := insert w C
  have hI : G.IsIndepSet I := indep_insert_of_misses hCInd hwMiss
  have hI9 : I.card = 9 := by simp [I, hwC, hC8]
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hWidth : (I ∩ H).card ≤ 1 := by
    have hSub : I ∩ H ⊆ {w} := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvC
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hCSub hvC)).2 hvH).elim
    simpa using card_le_card hSub
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- At independence eleven through thirteen, four highs leave no
independent low set of size one below the independence number. -/
theorem four_highs_low_independence_two_below
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hH4 : H.card = 4) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hJ : G.IsIndepSet J) (hJLow : J ⊆ univ \ H) : J.card + 2 ≤ G.indepNum := by
  by_contra! hLarge
  obtain ⟨K, hKJ, hKSize⟩ := exists_subset_card_eq (show G.indepNum - 1 ≤ J.card by omega)
  have hK : G.IsIndepSet K := hJ.mono (coe_subset.mpr hKJ)
  have hKLow : K ⊆ univ \ H := hKJ.trans hJLow
  have hKEmpty : K ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_sdiff.mp (hKLow (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
  have hLocal : OrdinaryLocal G K := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hK hNot
    have hISize : I.card = G.indepNum := by have := hStep.size; omega
    have hGrowth : (I ∩ H).card ≤ 2 := by
      have hChain : EnlargementChain K I 1 := .step hStep.size hStep.lost (.refl I)
      have h := enlargement_chain_high_count (H := H) hChain
      simp [hKEmpty] at h
      omega
    have hAll := four_highs_contained_of_independence_eleven_to_thirteen
      hG hNo14 hAlpha hUpper hH4 hLow hI hISize
    have hEq : I ∩ H = H := inter_eq_right.mpr hAll
    rw [hEq, hH4] at hGrowth
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hCap : (∑ v ∈ K, bareDegree G v) ≤ 5 * K.card := by
    have h := sum_le_sum (s := K) (fun v hv => hLow v (mem_sdiff.mp (hKLow hv)).2)
    simpa [Nat.mul_comm] using h
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h11 | h12 | h13
  · have hFloor := effective_floor_at_local_ten hG hNo14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_eleven hG hNo14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_twelve hG hNo14 hK hLocal (by omega)
    omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A selected vertex has bare neighbors only among lows and omitted highs. -/
theorem selected_bare_degree_le_spokes_add_omitted
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (hI : G.IsIndepSet I) (hv : v ∈ I) :
    bareDegree G v ≤ bareContacts G (univ \ H) v + (H \ I).card := by
  let B := univ.filter (Bare G v)
  have hLow : B \ H = (univ \ H).filter (Bare G v) := by
    ext x
    simp [B, and_comm]
  have hHigh : B ∩ H ⊆ H \ I := by
    intro x hx
    obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
    have hvx := (mem_filter.mp hxB).2
    refine mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxI
    exact hI hv hxI hvx.1.ne hvx.1
  have hPart := card_sdiff_add_card_inter B H
  have hBound := card_le_card hHigh
  rw [hLow] at hPart
  change bareContacts G (univ \ H) v + (B ∩ H).card = B.card at hPart
  change bareDegree G v ≤ bareContacts G (univ \ H) v + (H \ I).card
  change B.card ≤ _
  omega

open Classical in
/-- The four-high, nine-independence rank has at least three selected highs
once eight spokes and grade-nine seven-spoke vertices have been excluded. -/
theorem four_high_nine_set_has_three
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hH4 : H.card = 4)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hDegree : ∀ v, G.degree v ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) : 3 ≤ (I ∩ H).card := by
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_nine hG hNo14 hI hLocal hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hPart := card_sdiff_add_card_inter I H
  have hOmit : (H \ I).card + (I ∩ H).card = 4 := by
    have h := card_sdiff_add_card_inter H I
    simpa [inter_comm, hH4] using h
  by_contra! hFew
  have hCap9 := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hWidth2 : (I ∩ H).card = 2 := by omega
  have hGrade8 (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 := by
    have hvI := (mem_inter.mp hv).1
    have hvH := (mem_inter.mp hv).2
    have hSpoke := four_highs_no_eight_low_spokes hG hNo14 hAlpha hH4 hvH hLow hDegree
    have hSelected := selected_bare_degree_le_spokes_add_omitted (H := H) hI hvI
    by_cases hSeven : bareContacts G (univ \ H) v = 7
    · exact seven_low_spokes_excludes_bare_grade_nine hG hNo14 hAlpha hLow hSeven
    · omega
  have hCap8 := independent_bare_sum_high_low_cap hLow (I := I) (r := 8) hGrade8
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Given the predecessor independence bound, at most four high vertices
force a safe fourteen-set. -/
theorem safe_fourteen_of_at_most_four_highs_of_independence_nine
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hAlpha : 9 ≤ G.indepNum) (hHigh : highCount G ≤ 4) :
    ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S := by
  by_contra hNo
  have hNo14 : ∀ S, Safe G S → S.card ≤ 13 := by
    intro S hSafe
    by_contra! hLarge
    exact hNo ⟨S, by omega, hSafe⟩
  have hUpper : G.indepNum ≤ 13 := indepNum_le_thirteen_of_no_safe_fourteen hNo
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  let L := univ \ H
  have hH : H.card ≤ 4 := hHigh
  have hH4 : H.card = 4 := by
    by_contra hNot
    have hAtMostThree : highCount G ≤ 3 := by change H.card ≤ 3; omega
    exact hNo (safe_fourteen_of_at_most_three_highs_of_independence_nine hG hAlpha hAtMostThree)
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    have hNot : ¬ 6 ≤ bareDegree G v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    omega
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  obtain ⟨I, hIMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hIMax.isIndepSet
  have hSize := hIMax.card_eq
  have hLocal := ordinary_local_of_maximum_independent hI hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hPart := card_sdiff_add_card_inter I H
  have hWidth : (I ∩ H).card ≤ 4 := (card_le_card inter_subset_right).trans_eq hH4
  have hOmit : (H \ I).card + (I ∩ H).card = 4 := by
    have h := card_sdiff_add_card_inter H I
    simpa [inter_comm, hH4] using h
  have hCases : G.indepNum = 9 ∨ G.indepNum = 10 ∨ 11 ≤ G.indepNum := by omega
  rcases hCases with h9 | h10 | hLarge
  · have hTriple (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ9 : J.card = 9) :
        3 ≤ (J ∩ H).card := four_high_nine_set_has_three hG hNo14 h9 hH4 hLow hDegree hJ hJ9
    have hAvoid (u : Fin 67) (hu : u ∈ H) :
        ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 9 ∧ u ∉ J := by
      have hBare : 6 ≤ bareDegree G u := (mem_filter.mp hu).2
      let B := univ.filter (Bare G u)
      obtain ⟨C, hCB, hC6⟩ := exists_subset_card_eq (show 6 ≤ B.card from hBare)
      have hC : G.IsIndepSet C := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hCB)
      have hNeighbors : ∀ v ∈ C, G.Adj u v := by
        intro v hv
        exact (mem_filter.mp (hCB hv)).2.1
      exact six_independent_neighbors_force_avoiding_nine hG hDegree hC hC6 hNeighbors
    have hHInd := four_highs_independent_of_avoidable_triples hH4 hTriple hAvoid
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < H.card by omega)
    obtain ⟨J, hJ, hJ9, huJ⟩ := hAvoid u hu
    have hJTriple := hTriple J hJ hJ9
    have hJWidth : (J ∩ H).card ≤ 3 := by
      have hSub : J ∩ H ⊆ H.erase u := by
        intro v hv
        exact mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
      have h := card_le_card hSub
      rw [card_erase_of_mem hu, hH4] at h
      omega
    have hJLocal := ordinary_local_of_maximum_independent hJ (by omega)
    have hFloor := effective_floor_at_local_nine hG hNo14 hJ hJLocal hJ9
    have hJRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hJPart := card_sdiff_add_card_inter J H
    have hGrade (v : Fin 67) (hv : v ∈ J ∩ H) : bareDegree G v ≤ 7 := by
      have hSpoke := four_highs_no_eight_low_spokes hG hNo14 h9 hH4 (mem_inter.mp hv).2 hLow hDegree
      let B := univ.filter (Bare G v)
      have hBSub : B ⊆ L := by
        intro x hx
        obtain ⟨_, hvx⟩ := mem_filter.mp hx
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hxH
        exact hHInd (mem_inter.mp hv).2 hxH hvx.1.ne hvx.1
      have hEq : B = L.filter (Bare G v) := by
        ext x
        constructor
        · intro hx
          exact mem_filter.mpr ⟨hBSub hx, (mem_filter.mp hx).2⟩
        · intro hx
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      change B.card ≤ 7
      rw [hEq]
      exact hSpoke
    have hJCap := independent_bare_sum_high_low_cap hLow (I := J) (r := 7) hGrade
    omega
  · have hI10 : I.card = 10 := by omega
    have hFloor := effective_floor_at_local_ten hG hNo14 hI hLocal hI10
    have hTriple := ten_independent_high_count_ge_three hG hNo14 h10 hLow hI hI10
    have hLowMax (J : Finset (Fin 67)) (hJL : J ⊆ L) (hJ : G.IsIndepSet J) : J.card ≤ 8 :=
      ten_independence_low_set_card_le_eight hG hNo14 h10 hLow hJ hJL
    have hSpoke (v : Fin 67) : bareContacts G L v ≤ 8 := by
      have h := hLowMax (L.filter (Bare G v)) (filter_subset _ _) (bareNeighbors_independent G L v)
      exact h
    by_cases hAll : (I ∩ H).card = 4
    · have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 := by
        have h := selected_bare_degree_le_spokes_add_omitted (H := H) hI (mem_inter.mp hv).1
        have hs := hSpoke v
        change bareContacts G (univ \ H) v ≤ 8 at hs
        omega
      have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 8) hGrade
      omega
    · have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 := by
        have h := selected_bare_degree_le_spokes_add_omitted (H := H) hI (mem_inter.mp hv).1
        have hs := hSpoke v
        change bareContacts G (univ \ H) v ≤ 8 at hs
        omega
      have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9) hGrade
      omega
  · have hAll := four_highs_contained_of_independence_eleven_to_thirteen
      hG hNo14 hLarge hUpper hH4 hLow hI hSize
    have hLowMax (J : Finset (Fin 67)) (hJL : J ⊆ L) (hJ : G.IsIndepSet J) :
        J.card + 2 ≤ G.indepNum :=
      four_highs_low_independence_two_below hG hNo14 hLarge hUpper hH4 hLow hJ hJL
    have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v + 2 ≤ G.indepNum := by
      let B := univ.filter (Bare G v)
      have hBSub : B ⊆ L := by
        intro x hx
        obtain ⟨_, hvx⟩ := mem_filter.mp hx
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hxH
        exact hI (mem_inter.mp hv).1 (hAll hxH) hvx.1.ne hvx.1
      have hBInd : G.IsIndepSet B := bareNeighbors_independent G univ v
      have h := hLowMax B hBSub hBInd
      simpa [B, bareDegree] using h
    have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := G.indepNum - 2)
      (fun v hv => by have h := hGrade v hv; omega)
    have hIHigh : (I ∩ H).card = 4 := by
      have hEq : I ∩ H = H := inter_eq_right.mpr hAll
      rw [hEq, hH4]
    have hBranch : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
    rcases hBranch with h11 | h12 | h13
    · have hFloor := effective_floor_at_local_eleven hG hNo14 hI hLocal (by omega)
      rw [h11] at hCap
      omega
    · have hFloor := effective_floor_at_local_twelve hG hNo14 hI hLocal (by omega)
      rw [h12] at hCap
      omega
    · have hFloor := effective_floor_at_independent_thirteen hNo14 hI (by omega)
      rw [h13] at hCap
      omega

end Erdos151.Order67

#print axioms Erdos151.Order67.six_independent_neighbors_force_avoiding_nine
#print axioms Erdos151.Order67.four_highs_no_eight_low_spokes
#print axioms Erdos151.Order67.seven_low_spokes_excludes_bare_grade_nine
#print axioms Erdos151.Order67.safe_fourteen_of_at_most_four_highs_of_independence_nine
