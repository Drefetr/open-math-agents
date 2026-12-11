import Order67ThirteenHighTwelveSevenSpokeP3P2Frame
import Order67ThirteenHighTwelveEightTenIsolateTerminal
import Order67ThirteenHighTwelveEightTenIsolateColumns
import Order67ThirteenHighTwelveEightTenTwoExteriorColumns

/-! Establish isolate terminals for the P3 + P2 + two-singleton profile. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open Erdos151.Order67

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

private theorem p3p2_flipBare {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w,hwy,hwx⟩ => h.2 ⟨w,hwx,hwy⟩⟩

theorem seven_ten_p3_p2_isolate_zero
    (F : SevenTenP3P2Frame G H k) (p : {c : Fin k // c ≠ F.pathComponent ∧ c ≠ F.edgeComponent}) :
    bareContacts G (eightTenHighs G H) (F.isolates p) = 0 := by
  classical
  let P := eightTenHighs G H
  have hp : F.isolates p ∈ univ.map F.isolates := mem_map.mpr ⟨p,mem_univ _,rfl⟩
  have hEmpty : P.filter (Bare G (F.isolates p)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxP,hBare⟩ := mem_filter.mp hx
    change x ∈ eightTenHighs G H at hxP
    rw [F.exhaustive] at hxP
    rcases mem_union.mp hxP with hpe | hI
    · rcases mem_union.mp hpe with hPath | hEdge
      · exact F.path_isolates_separated x (F.isolates p) hPath hp (p3p2_flipBare hBare)
      · exact F.edge_isolates_separated x (F.isolates p) hEdge hp (p3p2_flipBare hBare)
    · by_cases hEq : x = F.isolates p
      · subst x
        exact G.irrefl hBare.1
      · exact F.isolates_separated x (F.isolates p) hI hp hEq (p3p2_flipBare hBare)
  change (P.filter (Bare G (F.isolates p))).card = 0
  rw [hEmpty]
  simp

open Classical in
theorem seven_ten_p3_p2_isolate_terminal_support
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3P2Frame G H k)
    (p : {c : Fin k // c ≠ F.pathComponent ∧ c ≠ F.edgeComponent}) :
    ∃ J : Finset (Fin 67), ∃ q : {c : Fin k // c ≠ F.pathComponent ∧ c ≠ F.edgeComponent},
      ∃ i : Fin 2,
        G.IsIndepSet J ∧ F.isolates p ∉ J ∧ q ≠ p ∧ F.isolates q ∈ J ∧
        F.path 0 ∈ J ∧ F.path 2 ∈ J ∧ F.edge i ∈ J ∧
        ((J ∩ H) \ eightTenHighs G H =
          (H \ eightTenHighs G H).filter (Bare G (F.isolates p))) ∧
        (∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) := by
  let P := eightTenHighs G H
  let Path := univ.map F.path
  let Edge := univ.map F.edge
  let Iso := univ.map F.isolates
  have hPsub : P ⊆ H := filter_subset _ _
  have hpP : F.isolates p ∈ P := by
    change F.isolates p ∈ eightTenHighs G H
    rw [F.exhaustive]
    exact mem_union_right _ (mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have hpIso : bareContacts G P (F.isolates p) = 0 := by
    exact seven_ten_p3_p2_isolate_zero F p
  obtain ⟨J,hJ,hJ12,hJ6,hPCount,hRow,hRet,hDef,hTot,hSp,hEx,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hpP hpIso
  have hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2 :=
    rank_twelve_eight_ten_isolate_columns hH hpP hpIso hJ hJ6 hRow hRet hTot hSp hOff
  have hpNot : F.isolates p ∉ J :=
    TwelveHighUpper.omitted_of_positive_low_contacts hJ (by rw [hRet]; decide)
  have hIcard : Iso.card = 2 := by
    simp [Iso, F.isolate_components_card]
  have hpI : F.isolates p ∈ Iso := mem_map.mpr ⟨p,mem_univ _,rfl⟩
  have hIsoBound : (J ∩ Iso).card ≤ 1 := by
    have hSub : J ∩ Iso ⊆ Iso.erase (F.isolates p) := by
      intro x hx
      refine mem_erase.mpr ⟨?_,(mem_inter.mp hx).2⟩
      intro he
      exact hpNot (he.symm ▸ (mem_inter.mp hx).1)
    have hle := card_le_card hSub
    rw [card_erase_of_mem hpI,hIcard] at hle
    exact hle
  have hPathBound : (J ∩ Path).card ≤ 2 := by
    by_contra hgt
    have hle : (J ∩ Path).card ≤ 3 := by
      have := card_le_card (inter_subset_right : J ∩ Path ⊆ Path)
      simpa [Path] using this
    have hEqCard : (J ∩ Path).card = 3 := by omega
    have hEq : J ∩ Path = Path := by
      apply eq_of_subset_of_card_le inter_subset_right
      simpa [Path] using hEqCard.ge
    have hm0 : F.path 0 ∈ Path := mem_map.mpr ⟨(0 : Fin 3),mem_univ _,rfl⟩
    have hm1 : F.path 1 ∈ Path := mem_map.mpr ⟨(1 : Fin 3),mem_univ _,rfl⟩
    have h0 : F.path 0 ∈ J := (mem_inter.mp (hEq.symm ▸ hm0)).1
    have h1 : F.path 1 ∈ J := (mem_inter.mp (hEq.symm ▸ hm1)).1
    have hedge := (F.path_adjacency 0 1 (by decide)).mpr (by decide : (1 : Fin 3).val = 0 + 1)
    exact hJ h0 h1 (by intro he; exact (by decide : (0 : Fin 3) ≠ 1) (F.path.injective he)) hedge.1
  have hEdgeBound : (J ∩ Edge).card ≤ 1 := by
    by_contra hgt
    have hle : (J ∩ Edge).card ≤ 2 := by
      have := card_le_card (inter_subset_right : J ∩ Edge ⊆ Edge)
      simpa [Edge] using this
    have hEqCard : (J ∩ Edge).card = 2 := by omega
    have hEq : J ∩ Edge = Edge := by
      apply eq_of_subset_of_card_le inter_subset_right
      simpa [Edge] using hEqCard.ge
    have hm0 : F.edge 0 ∈ Edge := mem_map.mpr ⟨(0 : Fin 2),mem_univ _,rfl⟩
    have hm1 : F.edge 1 ∈ Edge := mem_map.mpr ⟨(1 : Fin 2),mem_univ _,rfl⟩
    have h0 : F.edge 0 ∈ J := (mem_inter.mp (hEq.symm ▸ hm0)).1
    have h1 : F.edge 1 ∈ J := (mem_inter.mp (hEq.symm ▸ hm1)).1
    exact hJ h0 h1 (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (F.edge.injective he)) F.edge_adjacency.1
  have hParts : J ∩ P = (J ∩ Path) ∪ (J ∩ Edge) ∪ (J ∩ Iso) := by
    change J ∩ eightTenHighs G H = _
    rw [F.exhaustive]
    ext x
    simp [Path,Edge,Iso]
    tauto
  have hPE : Disjoint (J ∩ Path) (J ∩ Edge) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.path_edge_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hPI : Disjoint (J ∩ Path) (J ∩ Iso) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.path_isolates_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hEI : Disjoint (J ∩ Edge) (J ∩ Iso) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.edge_isolates_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hUnionDis : Disjoint ((J ∩ Path) ∪ (J ∩ Edge)) (J ∩ Iso) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hx | hx
    · exact (Finset.disjoint_left.mp hPI) hx hy
    · exact (Finset.disjoint_left.mp hEI) hx hy
  have hPartsCard : (J ∩ P).card = (J ∩ Path).card + (J ∩ Edge).card + (J ∩ Iso).card := by
    rw [hParts,card_union_of_disjoint hUnionDis,card_union_of_disjoint hPE]
  have hCount : (J ∩ P).card = 4 := by simpa [P] using hPCount
  have hPathCount : (J ∩ Path).card = 2 := by omega
  have hEdgeCount : (J ∩ Edge).card = 1 := by omega
  have hIsoCount : (J ∩ Iso).card = 1 := by omega
  have hPath0 : F.path 0 ∈ J := by
    by_contra h0
    have hSub : J ∩ Path ⊆ {F.path 1,F.path 2} := by
      intro x hx
      obtain ⟨i,_,hix⟩ := mem_map.mp (mem_inter.mp hx).2
      have hsel : F.path i ∈ J := hix ▸ (mem_inter.mp hx).1
      fin_cases i
      · exact (h0 (hix.symm ▸ hsel)).elim
      · simp only [mem_insert, mem_singleton]
        exact Or.inl hix.symm
      · simp only [mem_insert, mem_singleton]
        exact Or.inr hix.symm
    have hne : F.path 1 ≠ F.path 2 := by
      intro he
      exact (by decide : (1 : Fin 3) ≠ 2) (F.path.injective he)
    have hPairCard : ({F.path 1,F.path 2} : Finset (Fin 67)).card = 2 := by simp [hne]
    have hEq := eq_of_subset_of_card_le hSub (by rw [hPairCard,hPathCount])
    have h1 : F.path 1 ∈ J := (mem_inter.mp (hEq ▸ (by simp : F.path 1 ∈ {F.path 1,F.path 2}))).1
    have h2 : F.path 2 ∈ J := (mem_inter.mp (hEq ▸ (by simp : F.path 2 ∈ {F.path 1,F.path 2}))).1
    have hedge := (F.path_adjacency 1 2 (by decide)).mpr (by decide : (2 : Fin 3).val = 1 + 1)
    exact hJ h1 h2 (by intro he; exact (by decide : (1 : Fin 3) ≠ 2) (F.path.injective he)) hedge.1
  have hPath2 : F.path 2 ∈ J := by
    by_contra h2
    have hSub : J ∩ Path ⊆ {F.path 0,F.path 1} := by
      intro x hx
      obtain ⟨i,_,hix⟩ := mem_map.mp (mem_inter.mp hx).2
      have hsel : F.path i ∈ J := hix ▸ (mem_inter.mp hx).1
      fin_cases i
      · simp only [mem_insert, mem_singleton]
        exact Or.inl hix.symm
      · simp only [mem_insert, mem_singleton]
        exact Or.inr hix.symm
      · exact (h2 (hix.symm ▸ hsel)).elim
    have hne : F.path 0 ≠ F.path 1 := by
      intro he
      exact (by decide : (0 : Fin 3) ≠ 1) (F.path.injective he)
    have hPairCard : ({F.path 0,F.path 1} : Finset (Fin 67)).card = 2 := by simp [hne]
    have hEq := eq_of_subset_of_card_le hSub (by rw [hPairCard,hPathCount])
    have h0 : F.path 0 ∈ J := (mem_inter.mp (hEq ▸ (by simp : F.path 0 ∈ {F.path 0,F.path 1}))).1
    have h1 : F.path 1 ∈ J := (mem_inter.mp (hEq ▸ (by simp : F.path 1 ∈ {F.path 0,F.path 1}))).1
    have hedge := (F.path_adjacency 0 1 (by decide)).mpr (by decide : (1 : Fin 3).val = 0 + 1)
    exact hJ h0 h1 (by intro he; exact (by decide : (0 : Fin 3) ≠ 1) (F.path.injective he)) hedge.1
  have hEdgePos : 0 < (J ∩ Edge).card := by rw [hEdgeCount]; decide
  obtain ⟨x,hx⟩ := card_pos.mp hEdgePos
  obtain ⟨i,_,hix⟩ := mem_map.mp (mem_inter.mp hx).2
  have hiJ : F.edge i ∈ J := hix ▸ (mem_inter.mp hx).1
  have hIsoPos : 0 < (J ∩ Iso).card := by rw [hIsoCount]; decide
  obtain ⟨y,hy⟩ := card_pos.mp hIsoPos
  obtain ⟨q,_,hqy⟩ := mem_map.mp (mem_inter.mp hy).2
  have hqJ : F.isolates q ∈ J := hqy ▸ (mem_inter.mp hy).1
  have hqp : q ≠ p := by
    intro he
    apply hpNot
    simpa [he] using hqJ
  exact ⟨J,q,i,hJ,hpNot,hqp,hqJ,hPath0,hPath2,hiJ,hRow,hColumns⟩

open Classical in
theorem seven_ten_p3_p2_path_internal_contact_count
    (F : SevenTenP3P2Frame G H k) (i : Fin 3) :
    bareContacts G (eightTenHighs G H) (F.path i) = if i.val = 1 then 2 else 1 := by
  let P := eightTenHighs G H
  have hPath0 : (P.filter (Bare G (F.path 0))) = {F.path 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hb⟩ := mem_filter.mp hx
      change x ∈ eightTenHighs G H at hxP
      rw [F.exhaustive] at hxP
      rcases mem_union.mp hxP with hpe | hi
      · rcases mem_union.mp hpe with hp | he
        · obtain ⟨j,_,hEq⟩ := mem_map.mp hp
          have hb' : Bare G (F.path 0) (F.path j) := hEq.symm ▸ hb
          fin_cases j
          · exact (G.irrefl hb'.1).elim
          · simpa using hEq.symm
          · have hbad := (F.path_adjacency 0 2 (by decide)).mp hb'
            norm_num at hbad
        · exact False.elim (F.separated (F.path 0) x (mem_map.mpr ⟨0,mem_univ _,rfl⟩) he hb)
      · exact False.elim (F.path_isolates_separated (F.path 0) x
          (mem_map.mpr ⟨0,mem_univ _,rfl⟩) hi hb)
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩)
      · exact (F.path_adjacency 0 1 (by decide)).mpr (by decide)
  have hPath1 : P.filter (Bare G (F.path 1)) = {F.path 0,F.path 2} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hb⟩ := mem_filter.mp hx
      change x ∈ eightTenHighs G H at hxP
      rw [F.exhaustive] at hxP
      rcases mem_union.mp hxP with hpe | hi
      · rcases mem_union.mp hpe with hp | he
        · obtain ⟨j,_,hEq⟩ := mem_map.mp hp
          have hb' : Bare G (F.path 1) (F.path j) := hEq.symm ▸ hb
          fin_cases j
          · simp only [mem_insert, mem_singleton]
            exact Or.inl hEq.symm
          · exact (G.irrefl hb'.1).elim
          · simp only [mem_insert, mem_singleton]
            exact Or.inr hEq.symm
        · exact False.elim (F.separated (F.path 1) x (mem_map.mpr ⟨1,mem_univ _,rfl⟩) he hb)
      · exact False.elim (F.path_isolates_separated (F.path 1) x
          (mem_map.mpr ⟨1,mem_univ _,rfl⟩) hi hb)
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · subst x
        refine mem_filter.mpr ⟨F.path_subset (mem_map.mpr ⟨0,mem_univ _,rfl⟩),?_⟩
        exact p3p2_flipBare ((F.path_adjacency 0 1 (by decide)).mpr (by decide))
      · subst x
        refine mem_filter.mpr ⟨F.path_subset (mem_map.mpr ⟨2,mem_univ _,rfl⟩),?_⟩
        exact (F.path_adjacency 1 2 (by decide)).mpr (by decide)
  have hPath2 : P.filter (Bare G (F.path 2)) = {F.path 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hb⟩ := mem_filter.mp hx
      change x ∈ eightTenHighs G H at hxP
      rw [F.exhaustive] at hxP
      rcases mem_union.mp hxP with hpe | hi
      · rcases mem_union.mp hpe with hp | he
        · obtain ⟨j,_,hEq⟩ := mem_map.mp hp
          have hb' : Bare G (F.path 2) (F.path j) := hEq.symm ▸ hb
          fin_cases j
          · have hbad := (F.path_adjacency 0 2 (by decide)).mp (p3p2_flipBare hb')
            norm_num at hbad
          · simpa using hEq.symm
          · exact (G.irrefl hb'.1).elim
        · exact False.elim (F.separated (F.path 2) x (mem_map.mpr ⟨2,mem_univ _,rfl⟩) he hb)
      · exact False.elim (F.path_isolates_separated (F.path 2) x
          (mem_map.mpr ⟨2,mem_univ _,rfl⟩) hi hb)
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      refine mem_filter.mpr ⟨F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩),?_⟩
      exact p3p2_flipBare ((F.path_adjacency 1 2 (by decide)).mpr (by decide))
  fin_cases i
  · simp [bareContacts, P, hPath0]
  · simp [bareContacts, P, hPath1]
  · simp [bareContacts, P, hPath2]

open Classical in
theorem seven_ten_p3_p2_edge_internal_contact_count
    (F : SevenTenP3P2Frame G H k) (i : Fin 2) :
    bareContacts G (eightTenHighs G H) (F.edge i) = 1 := by
  let P := eightTenHighs G H
  have hEdge0 : P.filter (Bare G (F.edge 0)) = {F.edge 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hb⟩ := mem_filter.mp hx
      change x ∈ eightTenHighs G H at hxP
      rw [F.exhaustive] at hxP
      rcases mem_union.mp hxP with hpe | hi
      · rcases mem_union.mp hpe with hp | he
        · obtain ⟨j,_,hEq⟩ := mem_map.mp hp
          exact False.elim (F.separated (F.path j) (F.edge 0)
            (mem_map.mpr ⟨j,mem_univ _,rfl⟩) (mem_map.mpr ⟨0,mem_univ _,rfl⟩)
            (p3p2_flipBare (hEq.symm ▸ hb)))
        · obtain ⟨j,_,hEq⟩ := mem_map.mp he
          have hb' : Bare G (F.edge 0) (F.edge j) := hEq.symm ▸ hb
          fin_cases j
          · exact (G.irrefl hb'.1).elim
          · simpa using hEq.symm
      · exact False.elim (F.edge_isolates_separated (F.edge 0) x
          (mem_map.mpr ⟨0,mem_univ _,rfl⟩) hi hb)
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      refine mem_filter.mpr ⟨F.edge_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩),?_⟩
      exact F.edge_adjacency
  have hEdge1 : P.filter (Bare G (F.edge 1)) = {F.edge 0} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hb⟩ := mem_filter.mp hx
      change x ∈ eightTenHighs G H at hxP
      rw [F.exhaustive] at hxP
      rcases mem_union.mp hxP with hpe | hi
      · rcases mem_union.mp hpe with hp | he
        · obtain ⟨j,_,hEq⟩ := mem_map.mp hp
          exact False.elim (F.separated (F.path j) (F.edge 1)
            (mem_map.mpr ⟨j,mem_univ _,rfl⟩) (mem_map.mpr ⟨1,mem_univ _,rfl⟩)
            (p3p2_flipBare (hEq.symm ▸ hb)))
        · obtain ⟨j,_,hEq⟩ := mem_map.mp he
          have hb' : Bare G (F.edge 1) (F.edge j) := hEq.symm ▸ hb
          fin_cases j
          · simpa using hEq.symm
          · exact (G.irrefl hb'.1).elim
      · exact False.elim (F.edge_isolates_separated (F.edge 1) x
          (mem_map.mpr ⟨1,mem_univ _,rfl⟩) hi hb)
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      refine mem_filter.mpr ⟨F.edge_subset (mem_map.mpr ⟨0,mem_univ _,rfl⟩),?_⟩
      exact p3p2_flipBare F.edge_adjacency
  fin_cases i
  · simp [bareContacts, P, hEdge0]
  · simp [bareContacts, P, hEdge1]

open Classical in
theorem seven_ten_p3_p2_vertex_exterior_contacts
    (F : SevenTenP3P2Frame G H k) :
    (∀ i : Fin 3, i.val = 0 ∨ i.val = 2 →
      bareContacts G (H \ eightTenHighs G H) (F.path i) = 1) ∧
    (∀ i : Fin 2,
      bareContacts G (H \ eightTenHighs G H) (F.edge i) = 1) ∧
    bareContacts G (H \ eightTenHighs G H) (F.path 1) = 0 := by
  let P := eightTenHighs G H
  have hPsub : P ⊆ H := filter_subset _ _
  have hTotal (v : Fin 67) (hv : v ∈ P) : bareContacts G H v = 2 := by
    obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
    change ElevenHighThirteen.spokes G H v = 8 at hv8
    change bareDegree G v = 10 at hv10
    obtain ⟨hAdd,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
    omega
  have hExterior (v : Fin 67) (hv : v ∈ P) (hIn : bareContacts G P v = 1) :
      bareContacts G (H \ P) v = 1 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := P) v
    rw [inter_eq_right.mpr hPsub] at hPart
    change bareContacts G (H \ P) v + bareContacts G P v = bareContacts G H v at hPart
    rw [hTotal v hv] at hPart
    omega
  have hPathInternal : bareContacts G P (F.path 1) = 2 := by
    simpa [P] using seven_ten_p3_p2_path_internal_contact_count F 1
  have hCenter (hv : F.path 1 ∈ P) : bareContacts G (H \ P) (F.path 1) = 0 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := P) (F.path 1)
    rw [inter_eq_right.mpr hPsub] at hPart
    change bareContacts G (H \ P) (F.path 1) +
      bareContacts G P (F.path 1) = bareContacts G H (F.path 1) at hPart
    rw [hTotal (F.path 1) hv,hPathInternal] at hPart
    omega
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases hi with hi | hi
    · have heq : i = 0 := Fin.ext hi
      subst i
      exact hExterior (F.path 0) (F.path_subset (mem_map.mpr ⟨0,mem_univ _,rfl⟩))
        (by simpa [P] using seven_ten_p3_p2_path_internal_contact_count F 0)
    · have heq : i = 2 := Fin.ext hi
      subst i
      exact hExterior (F.path 2) (F.path_subset (mem_map.mpr ⟨2,mem_univ _,rfl⟩))
        (by simpa [P] using seven_ten_p3_p2_path_internal_contact_count F 2)
  · intro i
    exact hExterior (F.edge i) (F.edge_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
      (by simpa [P] using seven_ten_p3_p2_edge_internal_contact_count F i)
  · exact hCenter (F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩))

open Classical in
theorem seven_ten_p3_p2_path_endpoint_terminal_center
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3P2Frame G H k) :
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ (J ∩ eightTenHighs G H).card = 4 ∧
      (univ.map F.isolates ⊆ J) ∧ (∃ i : Fin 2, F.edge i ∈ J) ∧
      F.path 1 ∈ J ∧
      ((J ∩ H) \ eightTenHighs G H).card = 2 ∧
      (∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) := by
  let P := eightTenHighs G H
  let Path := univ.map F.path
  let Edge := univ.map F.edge
  let Iso := univ.map F.isolates
  have hPsub : P ⊆ H := filter_subset _ _
  have hvP : F.path 0 ∈ P := F.path_subset (mem_map.mpr ⟨0,mem_univ _,rfl⟩)
  obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hvP
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,hChain⟩ :=
    rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → ElevenHighThirteen.spokes G H x ≠ 7 := by
    intro x hx hb hs
    exact rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hs
  obtain ⟨hPMin,hCount,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ
    hvH hJ hJ12 hJ6 hRet.ge hTot
  have hOmit0 : F.path 0 ∉ J :=
    TwelveHighUpper.omitted_of_positive_low_contacts hJ (by rw [hRet]; decide)
  have hIcard : Iso.card = 2 := by simp [Iso,F.isolate_components_card]
  have hPathBound : (J ∩ Path).card ≤ 1 := by
    have hSub : J ∩ Path ⊆ {F.path 1,F.path 2} := by
      intro x hx
      obtain ⟨i,_,hix⟩ := mem_map.mp (mem_inter.mp hx).2
      have hsel : F.path i ∈ J := hix ▸ (mem_inter.mp hx).1
      fin_cases i
      · exact (hOmit0 (hix.symm ▸ hsel)).elim
      · simp only [mem_insert,mem_singleton]
        exact Or.inl hix.symm
      · simp only [mem_insert,mem_singleton]
        exact Or.inr hix.symm
    have hPairCard : ({F.path 1,F.path 2} : Finset (Fin 67)).card = 2 := by
      have hne : F.path 1 ≠ F.path 2 := by
        intro he
        exact (by decide : (1 : Fin 3) ≠ 2) (F.path.injective he)
      simp [hne]
    have hle : (J ∩ Path).card ≤ 2 := by
      have := card_le_card hSub
      simpa [hPairCard] using this
    by_contra hgt
    have hEqCard : (J ∩ Path).card = 2 := by omega
    have hEq := eq_of_subset_of_card_le hSub (by rw [hPairCard,hEqCard])
    have h1 : F.path 1 ∈ J := (mem_inter.mp (hEq ▸ (by simp : F.path 1 ∈ {F.path 1,F.path 2}))).1
    have h2 : F.path 2 ∈ J := (mem_inter.mp (hEq ▸ (by simp : F.path 2 ∈ {F.path 1,F.path 2}))).1
    exact hJ h1 h2 (by intro he; exact (by decide : (1 : Fin 3) ≠ 2) (F.path.injective he))
      ((F.path_adjacency 1 2 (by decide)).mpr (by decide)).1
  have hEdgeBound : (J ∩ Edge).card ≤ 1 := by
    by_contra hgt
    have hle : (J ∩ Edge).card ≤ 2 := by
      have := card_le_card (inter_subset_right : J ∩ Edge ⊆ Edge)
      simpa [Edge] using this
    have hEqCard : (J ∩ Edge).card = 2 := by omega
    have hEq := eq_of_subset_of_card_le (inter_subset_right : J ∩ Edge ⊆ Edge) (by
      have hec : Edge.card = 2 := by simp [Edge]
      rw [hec,hEqCard])
    have hm0 : F.edge 0 ∈ Edge := mem_map.mpr ⟨0,mem_univ _,rfl⟩
    have hm1 : F.edge 1 ∈ Edge := mem_map.mpr ⟨1,mem_univ _,rfl⟩
    have h0 : F.edge 0 ∈ J := (mem_inter.mp (hEq ▸ hm0)).1
    have h1 : F.edge 1 ∈ J := (mem_inter.mp (hEq ▸ hm1)).1
    exact hJ h0 h1 (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (F.edge.injective he))
      F.edge_adjacency.1
  have hIsoBound : (J ∩ Iso).card ≤ 2 := by
    exact (card_le_card (inter_subset_right : J ∩ Iso ⊆ Iso)).trans (by rw [hIcard])
  have hParts : J ∩ P = (J ∩ Path) ∪ (J ∩ Edge) ∪ (J ∩ Iso) := by
    change J ∩ eightTenHighs G H = _
    rw [F.exhaustive]
    ext x
    simp [Path,Edge,Iso]
    tauto
  have hPE : Disjoint (J ∩ Path) (J ∩ Edge) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.path_edge_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hPI : Disjoint (J ∩ Path) (J ∩ Iso) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.path_isolates_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hEI : Disjoint (J ∩ Edge) (J ∩ Iso) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp F.edge_isolates_disjoint) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hUnionDis : Disjoint ((J ∩ Path) ∪ (J ∩ Edge)) (J ∩ Iso) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hx | hx
    · exact (Finset.disjoint_left.mp hPI) hx hy
    · exact (Finset.disjoint_left.mp hEI) hx hy
  have hPartsCard : (J ∩ P).card = (J ∩ Path).card + (J ∩ Edge).card + (J ∩ Iso).card := by
    rw [hParts,card_union_of_disjoint hUnionDis,card_union_of_disjoint hPE]
  have hPCount : (J ∩ P).card = 4 := by
    have hUpper : (J ∩ P).card ≤ 4 := by omega
    change 4 ≤ (J ∩ P).card at hPMin
    omega
  have hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2 :=
    rank_twelve_eight_ten_two_exterior_columns ctx hH hAlpha hvP hJ hJ12 hJ6 (by simpa [P] using hPCount) hRet.ge hTot
  have hPathCount : (J ∩ Path).card = 1 := by omega
  have hEdgeCount : (J ∩ Edge).card = 1 := by omega
  have hIsoCount : (J ∩ Iso).card = 2 := by omega
  have hIsoAll : Iso ⊆ J := by
    have hEq : J ∩ Iso = Iso :=
      eq_of_subset_of_card_le (inter_subset_right : J ∩ Iso ⊆ Iso) (by rw [hIcard,hIsoCount])
    intro x hx
    have hx' : x ∈ J ∩ Iso := hEq.symm ▸ hx
    exact (mem_inter.mp hx').1
  have hCenter : F.path 1 ∈ J := by
    by_contra h1
    have hPair : ({F.path 0,F.path 2} : Finset (Fin 67)) = H.filter (Bare G (F.path 1)) := by
      have hTotalCenter : bareContacts G H (F.path 1) = 2 := by
        obtain ⟨_,hsp,hdeg⟩ := mem_filter.mp (F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩))
        change ElevenHighThirteen.spokes G H (F.path 1) = 8 at hsp
        change bareDegree G (F.path 1) = 10 at hdeg
        obtain ⟨ha,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) (F.path 1)
        omega
      have hCard : (H.filter (Bare G (F.path 1))).card = 2 := by simpa [bareContacts] using hTotalCenter
      have hSub : ({F.path 0,F.path 2} : Finset (Fin 67)) ⊆ H.filter (Bare G (F.path 1)) := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with hx | hx
        · subst x
          refine mem_filter.mpr ⟨hPsub (F.path_subset (mem_map.mpr ⟨0,mem_univ _,rfl⟩)),?_⟩
          exact p3p2_flipBare ((F.path_adjacency 0 1 (by decide)).mpr (by decide))
        · subst x
          refine mem_filter.mpr ⟨hPsub (F.path_subset (mem_map.mpr ⟨2,mem_univ _,rfl⟩)),?_⟩
          exact (F.path_adjacency 1 2 (by decide)).mpr (by decide)
      have hPairCard : ({F.path 0,F.path 2} : Finset (Fin 67)).card = 2 := by
        have hne : F.path 0 ≠ F.path 2 := by
          intro he
          exact (by decide : (0 : Fin 3) ≠ 2) (F.path.injective he)
        simp [hne]
      exact eq_of_subset_of_card_le hSub (by rw [hCard,hPairCard])
    have hContactSub : (J ∩ H).filter (Bare G (F.path 1)) ⊆ {F.path 2} := by
      intro x hx
      obtain ⟨hxJH,hb⟩ := mem_filter.mp hx
      have hxNeigh : x ∈ H.filter (Bare G (F.path 1)) := mem_filter.mpr ⟨(mem_inter.mp hxJH).2,hb⟩
      rw [← hPair] at hxNeigh
      simp only [mem_insert,mem_singleton] at hxNeigh
      rcases hxNeigh with hx0 | hx2
      · exact (hOmit0 (by simpa [hx0] using (mem_inter.mp hxJH).1)).elim
      · simpa [hx2]
    have hle := card_le_card hContactSub
    have hcontact : bareContacts G (J ∩ H) (F.path 1) ≤ 1 := by
      change ((J ∩ H).filter (Bare G (F.path 1))).card ≤ _
      simpa using hle
    have hCol := hColumns (F.path 1) (mem_sdiff.mpr ⟨hPsub (F.path_subset (mem_map.mpr ⟨1,mem_univ _,rfl⟩)),h1⟩)
    omega
  have hExt2 : ((J ∩ H) \ P).card = 2 := by
    have hS : (J ∩ H) ∩ P = J ∩ P := by
      rw [inter_assoc,inter_eq_right.mpr hPsub]
    have h := card_sdiff_add_card_inter (J ∩ H) P
    rw [hS,hJ6,hPCount] at h
    omega
  have hEdgePos : 0 < (J ∩ Edge).card := by rw [hEdgeCount]; decide
  obtain ⟨x,hx⟩ := card_pos.mp hEdgePos
  obtain ⟨i,_,hix⟩ := mem_map.mp (mem_inter.mp hx).2
  have hiJ : F.edge i ∈ J := hix ▸ (mem_inter.mp hx).1
  exact ⟨J,hJ,hPCount,hIsoAll,⟨i,hiJ⟩,hCenter,hExt2,hColumns⟩

end Erdos151.Order67.RankTwelveCrossing
