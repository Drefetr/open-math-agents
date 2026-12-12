import Order67ThirteenHighTenLowDegreeArithmeticTransportLuna
import Order67ThirteenHighTenJointBounds
import Order67ThirteenHighTenLowTableLuna

/-! A grade-eight high cannot have two nonadjacent nonbare neighbors. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open Erdos151.Order67.RankTenJoint
open Erdos151.Order67.ThirteenHighTen
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem nonbare_common_neighbor_forbidden
    {u z a : Fin 67} (hBare : Bare G u a) (hUz : G.Adj u z)
    (hza : G.Adj z a) : False := hBare.2 ⟨z, hUz.symm, hza⟩

/-- In the `(8,6)` row, the full bare eight already has two high anchors.
Adding any ordinary nonbare neighbor would make a nine of width at most three
retaining seven spokes, so the vertex is pure without a degree-cap assumption. -/
theorem grade_eight_six_all_neighbors_bare
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 8)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8)
    (hc : ElevenHighThirteen.spokes G H u = 6)
    (hx : G.Adj u x) : Bare G u x := by
  classical
  by_contra hNB
  let A : Finset (Fin 67) := univ.filter (Bare G u)
  let I : Finset (Fin 67) := insert x A
  have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
  have hxA : x ∉ A := fun h => hNB (mem_filter.mp h).2
  have hAind : G.IsIndepSet A := by simpa [A] using bareNeighbors_independent G univ u
  have hMiss (a : Fin 67) (ha : a ∈ A) : ¬ G.Adj x a := by
    intro hxa
    exact nonbare_common_neighbor_forbidden (mem_filter.mp ha).2 hx hxa
  have hIind : G.IsIndepSet (↑I : Set (Fin 67)) := by
    simpa [I] using indep_insert_of_misses hAind hMiss
  have hI9 : I.card = 9 := by simp [I, hxA, hAcard]
  have hAHigh : (A ∩ H).card = 2 := by
    have hSet : A ∩ H = H.filter (Bare G u) := by
      ext z
      simp [A, and_comm]
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) u
    rw [hb, hc] at hSplit
    have hCount : bareContacts G H u = 2 := by omega
    have hEq : (A ∩ H).card = bareContacts G H u := by
      rw [hSet]
      rfl
    rw [hEq, hCount]
  have hWidth : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ insert x (A ∩ H) := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzI, hzH⟩
      rcases mem_insert.mp hzI with rfl | hzA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA, hzH⟩)
    calc
      (I ∩ H).card ≤ (insert x (A ∩ H)).card := card_le_card hSub
      _ ≤ (A ∩ H).card + 1 := card_insert_le _ _
      _ = 3 := by omega
  have hKeep : 7 ≤ bareContacts G I u := by
    have hSub : A ⊆ I.filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem hz, (mem_filter.mp hz).2⟩
    have h : 8 ≤ (I.filter (Bare G u)).card := by
      rw [← hAcard]
      exact card_le_card hSub
    simpa [bareContacts] using (show 7 ≤ (I.filter (Bare G u)).card by omega)
  exact nine_width_three_retaining_seven_impossible ctx hH hAlpha hGrade
    hIind hI9 hWidth hKeep

/-- An independent pair of nonbare neighbors would extend the bare eight to a
ten retaining all eight contacts. The four row-one bounds contradict that. -/
theorem grade_eight_nonbare_neighbor_pair_adjacent
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z)
    (hInitial : ∀ z ∈ H,
      Initial (bareDegree G z) (ElevenHighThirteen.spokes G H z)
        (ordinaryContacts G (lows H) z) (G.degree z) (purity G z))
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8)
    {x y : Fin 67} (hx : G.Adj u x) (hy : G.Adj u y)
    (hxNB : ¬ Bare G u x) (hyNB : ¬ Bare G u y)
    (hxy : x ≠ y) : G.Adj x y := by
  classical
  by_contra hxyNo
  let A : Finset (Fin 67) := univ.filter (Bare G u)
  let I : Finset (Fin 67) := insert y (insert x A)
  have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
  have huA : u ∉ A := by
    intro h
    exact G.loopless.irrefl u (mem_filter.mp h).2.1
  have hxA : x ∉ A := fun h => hxNB (mem_filter.mp h).2
  have hyA : y ∉ A := fun h => hyNB (mem_filter.mp h).2
  have hAind : G.IsIndepSet A := by simpa [A] using bareNeighbors_independent G univ u
  have hMissX (a : Fin 67) (ha : a ∈ A) : ¬ G.Adj x a := by
    intro hxa
    exact nonbare_common_neighbor_forbidden (mem_filter.mp ha).2 hx hxa
  have hIX : G.IsIndepSet (insert x A) := by
    simpa using (indep_insert_of_misses hAind (fun a ha => hMissX a ha))
  have hMissY (a : Fin 67) (ha : a ∈ insert x A) : ¬ G.Adj y a := by
    rcases mem_insert.mp ha with rfl | haA
    · intro hyx
      exact hxyNo hyx.symm
    · intro hya
      exact nonbare_common_neighbor_forbidden (mem_filter.mp haA).2 hy hya
  have hIind : G.IsIndepSet I := by
    change G.IsIndepSet (↑(insert y (insert x A)) : Set (Fin 67))
    have hIX' : G.IsIndepSet (↑(insert x A) : Set (Fin 67)) := by simpa using hIX
    simpa using (indep_insert_of_misses hIX' (fun a ha => hMissY a ha))
  have hI10 : I.card = 10 := by
    dsimp [I]
    have hyIX : y ∉ insert x A := by simp [hyA, hxy.symm]
    rw [card_insert_of_notMem hyIX, card_insert_of_notMem hxA, hAcard]
  have hLocal : OrdinaryLocal G I :=
    ordinary_local_of_maximum_independent hIind (hI10.trans hAlpha.symm)
  have hRootOut : u ∈ H \ I := by
    apply mem_sdiff.mpr
    refine ⟨hu, ?_⟩
    intro huI
    rcases mem_insert.mp huI with huY | huIX
    · subst y
      exact G.loopless.irrefl u hy
    · rcases mem_insert.mp huIX with huX | huA'
      · subst x
        exact G.loopless.irrefl u hx
      · exact huA huA'
  have hSpoke : ∀ z ∈ I ∩ H, ElevenHighThirteen.spokes G H z ≤ 6 := by
    intro z hz
    have h := hInitial z (mem_inter.mp hz).2
    unfold Initial at h
    exact h.1
  have hLow : ∀ z ∈ I ∩ H, ordinaryContacts G (lows H) z ≤ 15 := by
    intro z hz
    have h := hInitial z (mem_inter.mp hz).2
    unfold Initial at h
    omega
  have hPoint : ∀ z ∈ I ∩ H,
      6 * bareDegree G z + ElevenHighThirteen.spokes G H z +
        2 * ordinaryContacts G (lows H) z ≤ 64 + 2 * purity G z := by
    intro z hz
    exact first_row (hInitial z (mem_inter.mp hz).2)
  have hAggregate := row_one_sum
    (fun z hz => hHigh z (mem_inter.mp hz).2) hSpoke hLow hPoint
  have hRootBare : bareContacts G I u = 8 := by
    have hFilter : I.filter (Bare G u) = A := by
      ext z
      simp only [I, mem_filter, mem_insert]
      constructor
      · rintro ⟨hzI, hzb⟩
        rcases hzI with hzY | hzIX
        · subst z
          exact (hyNB hzb).elim
        · rcases hzIX with hzX | hzA
          · subst z
            exact (hxNB hzb).elim
          · exact hzA
      · intro hzA
        exact ⟨Or.inr (Or.inr hzA), (mem_filter.mp hzA).2⟩
    change (I.filter (Bare G u)).card = 8
    rw [hFilter, hAcard]
  let q : ℕ := bareContacts G (I \ H) u
  have hRootRetain : 8 ≤ (I ∩ H).card + q := by
    have hPart : bareContacts G I u =
        bareContacts G (I ∩ H) u + bareContacts G (I \ H) u := by
      unfold bareContacts
      have hDisj : Disjoint ((I ∩ H).filter (Bare G u)) ((I \ H).filter (Bare G u)) := by
        apply Finset.disjoint_left.mpr
        intro z hz1 hz2
        exact (mem_sdiff.mp (mem_filter.mp hz2).1).2
          (mem_inter.mp (mem_filter.mp hz1).1).2
      have hEq : I.filter (Bare G u) =
          (I ∩ H).filter (Bare G u) ∪ (I \ H).filter (Bare G u) := by
        ext z
        simp only [mem_filter, mem_union, mem_inter, mem_sdiff]
        tauto
      rw [hEq, card_union_of_disjoint hDisj]
    have hHighBare : bareContacts G (I ∩ H) u ≤ (I ∩ H).card := by
      unfold bareContacts
      exact card_filter_le _ _
    have hPart' := hPart
    rw [hRootBare] at hPart'
    change 8 = bareContacts G (I ∩ H) u + q at hPart'
    omega
  have hBounds := simple_root_bounds ctx hH hAlpha hHigh hIind hLocal hRootOut
    (f := 13) (r := 8) (q := q)
    (by have h := (local_nine_or_ten_floors ctx hIind hLocal).2 hI10; omega)
    (by rw [hRootBare])
    (by dsimp [q]; exact le_rfl)
  have hOrd : lowCost G H I + q ≤ 62 := by omega
  have hFalse := no_ten_eight (by omega) (by omega) hOrd hRootRetain
    (by simpa [gradeBonus, spokeDeficit, lowCost] using hAggregate)
  exact hFalse

/-- The ordinary degree of a grade-eight high is at most ten, provided the
pointwise initial row has been established for every high. -/
theorem grade_eight_ordinary_degree_le_ten
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z)
    (hInitial : ∀ z ∈ H,
      Initial (bareDegree G z) (ElevenHighThirteen.spokes G H z)
        (ordinaryContacts G (lows H) z) (G.degree z) (purity G z))
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) : G.degree u ≤ 10 := by
  classical
  let A : Finset (Fin 67) := univ.filter (Bare G u)
  let E : Finset (Fin 67) := G.neighborFinset u \ A
  have hA : A ⊆ G.neighborFinset u := by
    intro z hz
    exact (G.mem_neighborFinset u z).mpr (mem_filter.mp hz).2.1
  have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    have hxAdj : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
    have hyAdj : G.Adj u y := (G.mem_neighborFinset u y).mp (mem_sdiff.mp hy).1
    have hxNB : ¬ Bare G u x := by
      intro hxb
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hxb⟩)
    have hyNB : ¬ Bare G u y := by
      intro hyb
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, hyb⟩)
    exact grade_eight_nonbare_neighbor_pair_adjacent ctx hH hAlpha hHigh hInitial
      hu hb hxAdj hyAdj hxNB hyNB hxy
  have hEcard : E.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hCliqueT : G.IsClique (T : Set (Fin 67)) := fun x hx y hy hxy =>
      hClique (hTE hx) (hTE hy) hxy
    have hTC : G.IsNClique 3 T := ⟨hCliqueT, hT3⟩
    have hK : G.IsNClique 4 (insert u T) := hTC.insert (a := u) (by
      intro z hz
      have hzE := hTE hz
      exact (G.mem_neighborFinset u z).mp (mem_sdiff.mp hzE).1)
    exact ctx.fourFree _ hK
  have hUnion : G.neighborFinset u = A ∪ E := by
    ext z
    simp only [mem_union, E, mem_sdiff]
    constructor
    · intro hz
      by_cases hzb : Bare G u z
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hzb⟩)
      · exact Or.inr ⟨hz, fun hzA => hzb (mem_filter.mp hzA).2⟩
    · rintro (hzA | hzE)
      · exact hA hzA
      · exact hzE.1
  have hDisj : Disjoint A E := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzE
    exact (mem_sdiff.mp hzE).2 hzA
  have hDegree : G.degree u = A.card + E.card := by
    have hCard := card_union_of_disjoint hDisj
    rw [← hUnion] at hCard
    have hdeg : (G.neighborFinset u).card = G.degree u := G.card_neighborFinset_eq_degree u
    omega
  rw [hDegree, hAcard]
  omega

/-- The graph-level initial profile, including purity in the `(8,6)` row. The
purity step is the nine-set argument above and does not use the later degree cap. -/
theorem actual_initial_profile
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGradeLow : ∀ z ∈ H, 6 ≤ bareDegree G z)
    (hGradeHigh : ∀ z ∈ H, bareDegree G z ≤ 8) :
    ∀ u ∈ H, Initial (bareDegree G u) (ElevenHighThirteen.spokes G H u)
      (ordinaryContacts G (lows H) u) (G.degree u) (purity G u) := by
  intro u hu
  have hTab := initial_extra_low_table ctx hH hAlpha hGradeHigh hu (hGradeLow u hu)
  dsimp at hTab
  have hb6 := hGradeLow u hu
  have hb5 : 5 ≤ bareDegree G u := by omega
  have hBase := initial_vertex_low_degree_bounds ctx hH hAlpha hGradeHigh hu hb5
  rcases hBase with ⟨hc, hd, hSum, hc6, hEll⟩
  have hE := hTab.1
  have h7 := hTab.2.1
  have h8 := hTab.2.2.1
  have h85 := hTab.2.2.2.1
  have h86 := hTab.2.2.2.2
  have hpure : bareDegree G u = 8 ∧ ElevenHighThirteen.spokes G H u = 6 → PureAt G u := by
    rintro ⟨hb, hc6'⟩ z hz
    exact grade_eight_six_all_neighbors_bare ctx hH hAlpha hGradeHigh hu hb hc6' hz
  have hProfiles :
      (bareDegree G u = 5 ∧ ElevenHighThirteen.spokes G H u ≤ 5 ∧
          ordinaryContacts G (lows H) u ≤ 13) ∨
      (bareDegree G u = 6 ∧ (4 ≤ ElevenHighThirteen.spokes G H u →
          ordinaryContacts G (lows H) u ≤ ElevenHighThirteen.spokes G H u + 5)) ∨
      (bareDegree G u = 7 ∧ (4 ≤ ElevenHighThirteen.spokes G H u →
          ordinaryContacts G (lows H) u ≤ ElevenHighThirteen.spokes G H u + 2)) ∨
      (bareDegree G u = 8 ∧ (3 ≤ ElevenHighThirteen.spokes G H u →
          ordinaryContacts G (lows H) u ≤ ElevenHighThirteen.spokes G H u + 2) ∧
        (ElevenHighThirteen.spokes G H u = 5 → ordinaryContacts G (lows H) u ≤ 5) ∧
        (ElevenHighThirteen.spokes G H u = 6 → 1 ≤ purity G u)) := by
    by_cases hb6 : bareDegree G u = 6
    · exact Or.inr (Or.inl ⟨hb6, fun hc4 => by
        by_cases hc6' : ElevenHighThirteen.spokes G H u = 6
        · exact (hc6 hc6').trans (by omega)
        · have hc5' : ElevenHighThirteen.spokes G H u ≤ 5 := by omega
          have := (hE ⟨hb6, hc4, hc5'⟩).2
          omega⟩)
    by_cases hb7 : bareDegree G u = 7
    · exact Or.inr (Or.inr (Or.inl ⟨hb7, fun hc4 => by
        by_cases hc6' : ElevenHighThirteen.spokes G H u = 6
        · exact (hc6 hc6').trans (by omega)
        · have hc5' : ElevenHighThirteen.spokes G H u ≤ 5 := by omega
          have := (h7 ⟨hb7, hc4, hc5'⟩).2
          omega⟩))
    have hb8 : bareDegree G u = 8 := by
      have hlo := hGradeLow u hu
      have hhi := hGradeHigh u hu
      omega
    right
    right
    right
    refine ⟨hb8, ?_, ?_, ?_⟩
    · intro hc3
      by_cases hc4 : ElevenHighThirteen.spokes G H u ≤ 4
      · have ht := (h8 ⟨hb8, hc3, hc4⟩).2
        omega
      · by_cases hc5 : ElevenHighThirteen.spokes G H u = 5
        · have ht := (h85 ⟨hb8, hc5⟩).2
          omega
        · have hc6' : ElevenHighThirteen.spokes G H u = 6 := by omega
          have ht := hc6 hc6'
          omega
    · intro hc5
      have ht := (h85 ⟨hb8, hc5⟩).2
      omega
    · intro hc6'
      have hPure := hpure ⟨hb8, hc6'⟩
      simp [purity, hPure]
  exact ⟨hc, ⟨Or.inr hSum, ⟨hd, ⟨hc6, hProfiles⟩⟩⟩⟩

#print axioms grade_eight_nonbare_neighbor_pair_adjacent
#print axioms grade_eight_ordinary_degree_le_ten
#print axioms grade_eight_six_all_neighbors_bare
#print axioms actual_initial_profile
end Erdos151.Order67.RankTenLowDegreeLuna
