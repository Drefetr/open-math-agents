import Order67ThirteenHighTenJointDegreeRefinement
import Order67ThirteenHighTenJointHighGrade
import Order67ThirteenHighTwelveMaximumCutLabels
import Order67TriangleFreeAtlasEightComplete

/-! A grade-ten high vertex gives a rooted cut presentation of the complete
high bare graph. The vertices in its bare high neighborhood form the sorted
outside rows; the remaining core has at most eight vertices and is itself
triangle-free. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

def rootedCoreAtlas : (r : ℕ) → List (SimpleGraph (Fin r))
  | 3 => atlasEightReps3
  | 4 => atlasEightReps4
  | 5 => atlasEightReps5
  | 6 => atlasEightReps6
  | 7 => atlasEightReps7
  | 8 => atlasEightReps8
  | _ => []

def rootedIncidenceSupport {r h : ℕ} (m : Fin h → ℕ) (j : Fin h) : Finset (Fin r) :=
  univ.filter fun i => (m j).testBit i = true

theorem triangle_free_rooted_core_in_exact_atlas {r : ℕ}
    (hrlo : 3 ≤ r) (hrhi : r ≤ 8) (B : SimpleGraph (Fin r))
    (hB : AtlasTriangleFree B) :
    ∃ A ∈ rootedCoreAtlas r, Nonempty (B ≃g A) := by
  interval_cases r
  · exact atlasEightCover3 B hB
  · exact atlasEightCover4 B hB
  · exact atlasEightCover5 B hB
  · exact atlasEightCover6 B hB
  · exact atlasEightCover7 B hB
  · exact atlasEightCover8 B hB

theorem actual_grade_ten_rooted_cut_projection
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hxH : x ∈ H)
    (hx10 : bareDegree G x = 10) :
    ∃ (h r : ℕ), ∃ hr : r + h = 13, 5 ≤ h ∧ h ≤ 10 ∧
      ∃ (P : Finset (Fin 67)), P ⊆ H ∧ P.card = h ∧ G.IsIndepSet P ∧
        x ∉ P ∧ (∀ y ∈ P, Bare G x y) ∧
        ∃ (B : SimpleGraph (Fin r)),
          AtlasTriangleFree B ∧
          (∃ A ∈ rootedCoreAtlas r, Nonempty (B ≃g A)) ∧
          ∃ (o : Fin r ↪ Fin 67), univ.map o = H \ P ∧
            (∀ i j, B.Adj i j ↔ Bare G (o i) (o j)) ∧
            ∃ (root : Fin r), o root = x ∧ (∀ j, ¬ B.Adj root j) ∧
              ∃ (m : Fin h → ℕ) (e : Fin 13 ↪ Fin 67),
                Monotone m ∧ (∀ j, m j < 2^r) ∧ univ.map e = H ∧
                (∀ i j, (RankTwelveSupport.indexedCut hr B m).Adj i j ↔
                  Bare G (e i) (e j)) ∧
                (∀ j, e (RankTwelveSupport.insideLabel hr j) ∈ P) ∧
                (∀ j, (m j).testBit root = true) ∧
                (∀ j, B.IsIndepSet
                  ((rootedIncidenceSupport (r := r) m j : Finset (Fin r)) : Set (Fin r))) := by
  classical
  let P : Finset (Fin 67) := H.filter (Bare G x)
  have hPsub : P ⊆ H := filter_subset _ _
  have hPcardContact : P.card = bareContacts G H x := by
    simp [P, bareContacts]
  have hPge : 5 ≤ P.card := by
    rw [hPcardContact]
    exact grade_ten_needs_five_high_bare_contacts ctx hAlpha hx10
  have hPle : P.card ≤ 10 := by
    have hsub : P ⊆ univ.filter (Bare G x) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    calc
      P.card ≤ (univ.filter (Bare G x)).card := card_le_card hsub
      _ = bareDegree G x := rfl
      _ = 10 := hx10
  have hxNotP : x ∉ P := by
    intro hx
    exact (mem_filter.mp hx).2.1.ne rfl
  have hPind : G.IsIndepSet P := by
    intro y hy z hz hyz hyzBare
    have hxy := (mem_filter.mp hy).2
    have hxz := (mem_filter.mp hz).2
    exact hxy.2 ⟨z, hxz.1.symm, hyzBare.symm⟩
  let r := 13 - P.card
  have hradd : r + P.card = 13 := by
    dsimp [r]
    omega
  have hrlo : 3 ≤ r := by dsimp [r]; omega
  have hrhi : r ≤ 8 := by dsimp [r]; omega
  have hCore : (H \ P).card = r := by
    rw [card_sdiff_of_subset hPsub, hH]
  let f : Fin r ≃ {y : Fin 67 // y ∈ H \ P} :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCore)).symm
  let o : Fin r ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ H \ P))
  let B : SimpleGraph (Fin r) := {
    Adj := fun i j => Bare G (o i) (o j)
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, hzi, hzj⟩ => h.2 ⟨z, hzj, hzi⟩⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hO : univ.map o = H \ P := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy
      rw [← hi]
      exact (f i).property
    · intro hy
      refine Finset.mem_map.mpr ⟨f.symm ⟨y, hy⟩, mem_univ _, ?_⟩
      change (f (f.symm ⟨y, hy⟩)).val = y
      exact congrArg Subtype.val (Equiv.apply_symm_apply f ⟨y, hy⟩)
  have hBTri : AtlasTriangleFree B := by
    intro i j k hij hjk hki
    exact hij.2 ⟨o k, hki.1, hjk.1.symm⟩
  have hAtlas := triangle_free_rooted_core_in_exact_atlas hrlo hrhi B hBTri
  have hxCore : x ∈ H \ P := mem_sdiff.mpr ⟨hxH, hxNotP⟩
  obtain ⟨root, hroot⟩ := f.surjective ⟨x, hxCore⟩
  have hoRoot : o root = x := by exact congrArg Subtype.val hroot
  have hRootIso : ∀ j, ¬ B.Adj root j := by
    intro j hEdge
    have hjH : o j ∈ H := (mem_sdiff.mp ((f j).property)).1
    have hjNotP : o j ∉ P := (mem_sdiff.mp ((f j).property)).2
    have hjx : ¬ Bare G x (o j) := by
      intro hb
      exact hjNotP (mem_filter.mpr ⟨hjH, hb⟩)
    change Bare G (o root) (o j) at hEdge
    exact hjx (by simpa [hoRoot] using hEdge)
  have hW : (P ∩ H).card = P.card := by rw [inter_eq_left.mpr hPsub]
  obtain ⟨m, e, hmMono, hmBound, hImage, hAdj, hCoreLabels, hOutside, hOnto⟩ :=
    RankTwelveSupport.sorted_incidence_cut hradd hW hPind hO
      (B := B) (o := o) (by intro i j; rfl)
  have hRootBits : ∀ j, (m j).testBit root = true := by
    intro j
    have hyP := (Finset.mem_inter.mp (hOutside j)).1
    have hxy : Bare G x (e (RankTwelveSupport.insideLabel hradd j)) :=
      (mem_filter.mp hyP).2
    have hcore : e (RankTwelveSupport.cutIndex hradd (.inl root)) = x := by
      rw [hCoreLabels]
      exact hoRoot
    have hAdjRoot : (RankTwelveSupport.indexedCut hradd B m).Adj
        (RankTwelveSupport.cutIndex hradd (.inl root))
        (RankTwelveSupport.insideLabel hradd j) := by
      apply (hAdj _ _).2
      simpa [hcore] using hxy
    simpa [RankTwelveSupport.indexedCut, RankTwelveSupport.cutGraph,
      RankTwelveSupport.cutIndex, RankTwelveSupport.insideLabel] using hAdjRoot
  have hRows : ∀ j, B.IsIndepSet
      ((rootedIncidenceSupport (r := r) m j : Finset (Fin r)) : Set (Fin r)) := by
    intro j i hi k hk hik hEdge
    have hiBit := (mem_filter.mp hi).2
    have hkBit := (mem_filter.mp hk).2
    have hpi : Bare G (e (RankTwelveSupport.insideLabel hradd j)) (o i) := by
      rw [← hCoreLabels i]
      apply (hAdj _ _).mp
      have hcut : (RankTwelveSupport.indexedCut hradd B m).Adj
          (RankTwelveSupport.insideLabel hradd j) (RankTwelveSupport.cutIndex hradd (.inl i)) := by
        simpa [RankTwelveSupport.indexedCut, RankTwelveSupport.cutGraph,
          RankTwelveSupport.cutIndex, RankTwelveSupport.insideLabel] using hiBit
      simpa [hCoreLabels] using hcut
    have hpk : Bare G (e (RankTwelveSupport.insideLabel hradd j)) (o k) := by
      rw [← hCoreLabels k]
      apply (hAdj _ _).mp
      have hcut : (RankTwelveSupport.indexedCut hradd B m).Adj
          (RankTwelveSupport.insideLabel hradd j) (RankTwelveSupport.cutIndex hradd (.inl k)) := by
        simpa [RankTwelveSupport.indexedCut, RankTwelveSupport.cutGraph,
          RankTwelveSupport.cutIndex, RankTwelveSupport.insideLabel] using hkBit
      simpa [hCoreLabels] using hcut
    exact hEdge.2 ⟨e (RankTwelveSupport.insideLabel hradd j), hpi.1, hpk.1⟩
  refine ⟨P.card, r, hradd, hPge, hPle, P, hPsub, rfl, hPind, hxNotP,
    (fun y hy => (mem_filter.mp hy).2), B, hBTri, hAtlas, o, hO, (by intro i j; rfl),
    root, hoRoot, hRootIso, m, e, hmMono, hmBound, hImage, ?_,
    (fun j => (Finset.mem_inter.mp (hOutside j)).1), hRootBits, hRows⟩
  intro i j
  exact hAdj i j

/-- In the top high-contact bucket, the ten selected high neighbors are a
maximum independent set. Maximality forces every ordinary neighbor of the
grade-ten root to be one of those ten Bare neighbors, so the root is pure.
The local-ten floor and seven-spoke budget then force at least 57 low spokes
across those ten rows. -/
theorem top_high_contact_root_row_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hxContacts : bareContacts G H x = 10) :
    let P := H.filter (Bare G x)
    bareDegree G x = 10 ∧ x ∈ H ∧ P.card = 10 ∧ G.IsIndepSet P ∧ OrdinaryLocal G P ∧
      G.neighborFinset x = P ∧ PureAt G x ∧ G.degree x = 10 ∧
      63 ≤ ElevenHighThirteen.effective G P ∧
      13 + spokeDeficit G H P ≤ 26 ∧
      57 ≤ ∑ y ∈ P, spokes G H y ∧
      ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
        3 ≤ spokes G H y ∧ spokes G H y ≤ 7 ∧
        bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) := by
  classical
  dsimp
  let P : Finset (Fin 67) := H.filter (Bare G x)
  have hPsub : P ⊆ H := filter_subset _ _
  have hPcard : P.card = 10 := by
    have hEq : P.card = bareContacts G H x := by simp [P, bareContacts]
    omega
  have hPtoBare : P.card ≤ bareDegree G x := by
    have hsub : P ⊆ univ.filter (Bare G x) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    calc
      P.card ≤ (univ.filter (Bare G x)).card := card_le_card hsub
      _ = bareDegree G x := rfl
  have hx10 : bareDegree G x = 10 := by
    apply le_antisymm
    · exact (bare_degree_le_independence_number G x).trans_eq hAlpha
    · omega
  have hxH : x ∈ H := by
    by_contra hxnot
    have hLow := ctx.lowGrade x hxnot
    omega
  have hxNotP : x ∉ P := by
    intro hx
    exact (mem_filter.mp hx).2.1.ne rfl
  have hPind : G.IsIndepSet P := by
    intro y hy z hz hne hEdge
    have hxy := (mem_filter.mp hy).2
    have hxz := (mem_filter.mp hz).2
    exact hxy.2 ⟨z, hxz.1.symm, hEdge.symm⟩
  have hDom : ∀ y, y ∉ P → ∃ p ∈ P, G.Adj y p := by
    intro y hy
    by_contra hn
    push_neg at hn
    let J := insert y P
    have hJ : G.IsIndepSet J := by
      intro a ha b hb hab hEdge
      rcases mem_insert.mp ha with rfl | haP
      · rcases mem_insert.mp hb with rfl | hbP
        · exact hab rfl
        · exact hn b hbP hEdge
      · rcases mem_insert.mp hb with rfl | hbP
        · exact hn a haP hEdge.symm
        · exact hPind haP hbP hab hEdge
    have hJcard : J.card = 11 := by
      dsimp [J]
      rw [card_insert_of_notMem hy, hPcard]
    have hJle := hJ.card_le_indepNum
    rw [hAlpha] at hJle
    omega
  have hN : G.neighborFinset x = P := by
    ext y
    constructor
    · intro hy
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      by_cases hyP : y ∈ P
      · exact hyP
      · obtain ⟨p, hp, hyp⟩ := hDom y hyP
        exact False.elim ((mem_filter.mp hp).2.2 ⟨y, hxy.symm, hyp⟩)
    · intro hy
      exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2.1
  have hDeg : G.degree x = 10 := by
    rw [← G.card_neighborFinset_eq_degree, hN, hPcard]
  have hPure : PureAt G x := by
    intro y hy
    have hyP : y ∈ P := by
      have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hy
      simpa [hN] using hyN
    exact (mem_filter.mp hyP).2
  have hLocal : OrdinaryLocal G P := ordinary_local_of_maximum_independent hPind
    (by rw [hPcard,hAlpha])
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hPind hLocal hPcard
  have hf : 5 * P.card + 13 ≤ ElevenHighThirteen.effective G P := by
    rw [hPcard]
    omega
  have hBudget := bare_low_budget ctx hH hAlpha hPind (f := 13) hf
  have hSevenAll : ∀ y ∈ P, spokes G H y ≤ 7 := by
    intro y hy
    exact seven_spokes ctx hH hAlpha y (hPsub hy)
  have hSpokeEq : spokeDeficit G H P + (∑ y ∈ P, spokes G H y) = 70 := by
    unfold spokeDeficit
    rw [inter_eq_left.mpr hPsub]
    rw [← sum_add_distrib]
    calc
      _ = ∑ y ∈ P, (7 : ℕ) := by
        apply sum_congr rfl
        intro y hy
        exact Nat.sub_add_cancel (hSevenAll y hy)
      _ = 70 := by simp [hPcard]
  have hSpokeSum : 57 ≤ ∑ y ∈ P, spokes G H y := by omega
  have hRow : ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ spokes G H y ∧ spokes G H y ≤ 7 := by
    intro y hy
    have hDegree := hHigh y (hPsub hy)
    have hHighContacts : bareContacts G H y ≤ 3 := by
      have hFilter : H.filter (Bare G y) ⊆ H \ P := by
        intro z hz
        refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1, ?_⟩
        intro hzP
        by_cases hzy : z = y
        · subst z
          exact (mem_filter.mp hz).2.1.ne rfl
        · have hyz : y ≠ z := by intro hyz; exact hzy hyz.symm
          exact hPind hy hzP hyz (mem_filter.mp hz).2.1
      have hCard : bareContacts G H y ≤ (H \ P).card := by
        change (H.filter (Bare G y)).card ≤ (H \ P).card
        exact card_le_card hFilter
      rw [card_sdiff_of_subset hPsub,hH,hPcard] at hCard
      omega
    have hRowCut := (ManyHigh.bare_row_cut (G := G) (H := H) y).1
    rw [(ManyHigh.bare_row_cut (G := G) (H := H) y).2] at hRowCut
    change bareContacts G H y + spokes G H y = bareDegree G y at hRowCut
    have hSeven := seven_spokes ctx hH hAlpha y (hPsub hy)
    refine ⟨hDegree,hHighContacts,?_,hSeven⟩
    omega
  have hRowsBelowTen : ∀ y ∈ P, bareDegree G y ≤ 9 ∧
      (bareDegree G y = 9 → PureAt G y) := by
    intro y hy
    have hContactCap := (hRow y hy).2.1
    have hNoTen : bareDegree G y ≠ 10 := by
      intro hb10
      have hFive := grade_ten_needs_five_high_bare_contacts ctx hAlpha hb10
      omega
    have hTop := (bare_degree_le_independence_number G y).trans_eq hAlpha
    constructor
    · omega
    · intro hy9
      exact grade_nine_pure_of_at_most_three_high_bare_contacts ctx hAlpha
        (fun z hz => le_trans (by decide : 5 ≤ 6) (hHigh z hz)) hy9 hContactCap
  have hRows : ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ spokes G H y ∧ spokes G H y ≤ 7 ∧
      bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) := by
    intro y hy
    exact ⟨(hRow y hy).1,(hRow y hy).2.1,(hRow y hy).2.2.1,(hRow y hy).2.2.2,
      (hRowsBelowTen y hy).1,(hRowsBelowTen y hy).2⟩
  exact ⟨hx10,hxH,hPcard,hPind,hLocal,hN,hPure,hDeg,hFloor,hBudget,hSpokeSum,hRows⟩

/-- The adjacent h=9 bucket also has a genuine maximum ten-set: the Bare row
contains nine high neighbors and its unique low spoke. The seven-spoke budget
forces at least fifty low spokes across the nine selected high rows. -/
theorem next_high_contact_root_row_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hx10 : bareDegree G x = 10)
    (hxContacts : bareContacts G H x = 9) :
    let P := H.filter (Bare G x)
    let J := bareRow G x
    x ∈ H ∧ P.card = 9 ∧ J.card = 10 ∧ P = J ∩ H ∧
      (J \ H).card = 1 ∧ G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      63 ≤ ElevenHighThirteen.effective G J ∧
      13 + spokeDeficit G H J ≤ 26 ∧
      50 ≤ ∑ y ∈ P, spokes G H y ∧
      ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 4 ∧
        2 ≤ spokes G H y ∧ spokes G H y ≤ 7 ∧ bareDegree G y ≤ 9 := by
  classical
  dsimp
  let P : Finset (Fin 67) := H.filter (Bare G x)
  let J : Finset (Fin 67) := bareRow G x
  have hPcard : P.card = 9 := by
    have hEq : P.card = bareContacts G H x := by simp [P, bareContacts]
    omega
  have hxH : x ∈ H := by
    by_contra hxnot
    have hLow := ctx.lowGrade x hxnot
    omega
  have hRow : bareContacts G H x + spokes G H x = bareDegree G x := by
    have h := (bare_row_cut (G := G) (H := H) x).1
    rw [(bare_row_cut (G := G) (H := H) x).2] at h
    exact h
  have hxSpokes : spokes G H x = 1 := by rw [hxContacts,hx10] at hRow; omega
  have hJcard : J.card = 10 := (bare_row_card x).trans hx10
  have hJind : G.IsIndepSet J := bare_row_independent x
  have hJLocal : OrdinaryLocal G J := ordinary_local_of_maximum_independent hJind
    (by rw [hJcard,hAlpha])
  have hJHigh : P = J ∩ H := by
    ext y
    simp [J,P,bareRow,ManyHigh.bareRow,and_comm]
  have hOutsideCard : (J \ H).card = 1 := by
    have hPart := card_sdiff_add_card_inter J H
    rw [hJcard,← hJHigh,hPcard] at hPart
    omega
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJind hJLocal hJcard
  have hf : 5 * J.card + 13 ≤ ElevenHighThirteen.effective G J := by
    rw [hJcard]
    omega
  have hBudget := bare_low_budget ctx hH hAlpha hJind (f := 13) hf
  have hSeven : ∀ y ∈ P, spokes G H y ≤ 7 := by
    intro y hy
    have hyJ : y ∈ J ∩ H := hJHigh ▸ hy
    exact seven_spokes ctx hH hAlpha y (mem_inter.mp hyJ).2
  have hSpokeEq : spokeDeficit G H J + (∑ y ∈ P, spokes G H y) = 63 := by
    have hJP : J ∩ H = P := hJHigh.symm
    unfold spokeDeficit
    rw [hJP, ← sum_add_distrib]
    calc
      _ = ∑ y ∈ P, (7 : ℕ) := by
        apply sum_congr rfl
        intro y hy
        exact Nat.sub_add_cancel (hSeven y hy)
      _ = 63 := by simp [hPcard]
  have hSpokeSum : 50 ≤ ∑ y ∈ P, spokes G H y := by omega
  have hRowCap : ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 4 ∧
      2 ≤ spokes G H y ∧ spokes G H y ≤ 7 ∧ bareDegree G y ≤ 9 := by
    intro y hy
    have hDegree := hHigh y (filter_subset _ _ hy)
    have hHighContacts : bareContacts G H y ≤ 4 := by
      have hFilter : H.filter (Bare G y) ⊆ H \ P := by
        intro z hz
        refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1, ?_⟩
        intro hzP
        by_cases hzy : z = y
        · subst z
          exact (mem_filter.mp hz).2.1.ne rfl
        · have hyz : y ≠ z := by intro hyz; exact hzy hyz.symm
          have hyJ : y ∈ J := (mem_inter.mp (hJHigh ▸ hy)).1
          have hzJ : z ∈ J := (mem_inter.mp (hJHigh ▸ hzP)).1
          exact hJind hyJ hzJ hyz
            (mem_filter.mp hz).2.1
      have hCard : bareContacts G H y ≤ (H \ P).card := by
        change (H.filter (Bare G y)).card ≤ (H \ P).card
        exact card_le_card hFilter
      rw [card_sdiff_of_subset (filter_subset _ _),hH,hPcard] at hCard
      omega
    have hCut := (bare_row_cut (G := G) (H := H) y).1
    rw [(bare_row_cut (G := G) (H := H) y).2] at hCut
    change bareContacts G H y + spokes G H y = bareDegree G y at hCut
    have hSp7 := seven_spokes ctx hH hAlpha y (filter_subset _ _ hy)
    have hPnotTen : bareDegree G y ≠ 10 := by
      intro hb10
      have hFive := grade_ten_needs_five_high_bare_contacts ctx hAlpha hb10
      omega
    have hTop := (bare_degree_le_independence_number G y).trans_eq hAlpha
    refine ⟨hDegree,hHighContacts,?_,hSp7,?_⟩
    · omega
    · omega
  exact ⟨hxH,hPcard,hJcard,hJHigh,hOutsideCard,hJind,hJLocal,hFloor,hBudget,
    hSpokeSum,hRowCap⟩

#print axioms actual_grade_ten_rooted_cut_projection
#print axioms top_high_contact_root_row_profile
#print axioms next_high_contact_root_row_profile

end Erdos151.Order67.RankTenJoint
