import Order67ThirteenHighTenRootedCutFamilyLuna

/-! A graph consequence for the h=9 rooted bucket.  If the three omitted
highs contain an edge, every grade-nine selected high row is pure. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical
open Erdos151.Order67


variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem next_high_contact_edge_core_grade_nine_rows_pure
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hx10 : bareDegree G x = 10)
    (hxContacts : bareContacts G H x = 9)
    (hEdge : ∃ u v, u ∈ H \ insert x (H.filter (Bare G x)) ∧
      v ∈ H \ insert x (H.filter (Bare G x)) ∧ Bare G u v) :
    ∀ y ∈ H.filter (Bare G x), bareDegree G y = 9 →
      PureAt G y ∧ 6 ≤ ElevenHighThirteen.spokes G H y := by
  classical
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  have hProfile := next_high_contact_root_row_profile ctx hH hAlpha hHigh hx10 hxContacts
  change x ∈ H ∧ P.card = 9 ∧ (ManyHigh.bareRow G x).card = 10 ∧
    P = ManyHigh.bareRow G x ∩ H ∧ ((ManyHigh.bareRow G x) \ H).card = 1 ∧
    G.IsIndepSet (ManyHigh.bareRow G x) ∧ OrdinaryLocal G (ManyHigh.bareRow G x) ∧
    63 ≤ ElevenHighThirteen.effective G (ManyHigh.bareRow G x) ∧
    13 + spokeDeficit G H (ManyHigh.bareRow G x) ≤ 26 ∧
    50 ≤ ∑ y ∈ P, ElevenHighThirteen.spokes G H y ∧
    ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 4 ∧
      2 ≤ ElevenHighThirteen.spokes G H y ∧
      ElevenHighThirteen.spokes G H y ≤ 7 ∧ bareDegree G y ≤ 9 at hProfile
  rcases hProfile with ⟨hxH, hPcard, hJcard, hPJ, hOut, hJind, hLocal,
    hFloor, hBudget, hSum, hRows⟩
  have hxnotP : x ∉ P := by
    simp only [P, mem_filter]
    intro ⟨_, hxx⟩
    exact G.irrefl hxx.1
  have hPsub : P ⊆ H := filter_subset _ _
  have hInsSub : insert x P ⊆ H := insert_subset hxH hPsub
  have hInsCard : (insert x P).card = 10 := by
    rw [card_insert_of_notMem hxnotP, hPcard]
  have hQcard : Q.card = 3 := by
    dsimp [Q]
    rw [card_sdiff_of_subset hInsSub, hH, hInsCard]
  obtain ⟨u, v, huQ, hvQ, huv⟩ := hEdge
  have hQedge : u ∈ Q ∧ v ∈ Q ∧ Bare G u v := by
    exact ⟨huQ, hvQ, huv⟩
  rcases hQedge with ⟨huQ, hvQ, huv⟩
  intro y hyP hy9
  have hyPJ : y ∈ ManyHigh.bareRow G x ∩ H := by rw [← hPJ]; exact hyP
  have hyJ : y ∈ ManyHigh.bareRow G x := (mem_inter.mp hyPJ).1
  have hNoPContact : ∀ z ∈ P, Bare G y z → False := by
    intro z hz hzy
    by_cases hyz : y = z
    · subst z
      exact hzy.1.ne rfl
    · have hzPJ : z ∈ ManyHigh.bareRow G x ∩ H := by rw [← hPJ]; exact hz
      exact hJind hyJ (mem_inter.mp hzPJ).1 hyz hzy.1
  have hContactSubset : H.filter (Bare G y) ⊆ insert x (Q.filter (Bare G y)) := by
    intro z hz
    rcases mem_filter.mp hz with ⟨hzH, hzy⟩
    by_cases hzx : z = x
    · subst z
      exact mem_insert_self _ _
    · have hznotP : z ∉ P := by
        intro hzP
        exact hNoPContact z hzP hzy
      have hzQ : z ∈ Q := by
        simp only [Q, mem_sdiff, mem_insert]
        exact ⟨hzH, fun h => h.elim hzx hznotP⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hzQ, hzy⟩)
  have hQcontacts : (Q.filter (Bare G y)).card ≤ 2 := by
    by_cases hyu : Bare G y u
    · have hvnot : v ∉ Q.filter (Bare G y) := by
        intro hv
        have hyv := (mem_filter.mp hv).2
        exact huv.2 ⟨y, hyu.1, hyv.1⟩
      have hsub : Q.filter (Bare G y) ⊆ Q.erase v := by
        intro z hz
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hz).1⟩
        intro hzv
        subst z
        exact hvnot hz
      calc
        _ ≤ (Q.erase v).card := card_le_card hsub
        _ ≤ 2 := by rw [card_erase_of_mem hvQ, hQcard]
    · have hunot : u ∉ Q.filter (Bare G y) := by
        intro hu
        exact hyu ((mem_filter.mp hu).2)
      have hsub : Q.filter (Bare G y) ⊆ Q.erase u := by
        intro z hz
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hz).1⟩
        intro hzu
        subst z
        exact hunot hz
      calc
        _ ≤ (Q.erase u).card := card_le_card hsub
        _ ≤ 2 := by rw [card_erase_of_mem huQ, hQcard]
  have hContacts : bareContacts G H y ≤ 3 := by
    change (H.filter (Bare G y)).card ≤ 3
    calc
      _ ≤ (insert x (Q.filter (Bare G y))).card := card_le_card hContactSubset
      _ = 1 + (Q.filter (Bare G y)).card := by
        have hxq : x ∉ Q.filter (Bare G y) := by
          intro hxq
          have hxQ := (mem_filter.mp hxq).1
          exact (mem_sdiff.mp hxQ).2 (mem_insert_self x P)
        rw [card_insert_of_notMem hxq]
        omega
      _ ≤ 3 := by omega
  have hHigh5 : ∀ z ∈ H, 5 ≤ bareDegree G z := by
    intro z hz
    exact le_trans (by decide : 5 ≤ 6) (hHigh z hz)
  have hPure := grade_nine_pure_of_at_most_three_high_bare_contacts
    ctx hAlpha hHigh5 hy9 hContacts
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) y).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) y).2] at hCut
  change bareContacts G H y + ElevenHighThirteen.spokes G H y = bareDegree G y at hCut
  constructor
  · exact hPure
  · rw [hy9] at hCut
    omega

/-- In the h=10 bucket, an edge between the two omitted highs forces every
grade-nine selected spoke to use exactly one of those two highs and all
seven low spokes. -/
theorem top_high_contact_edge_core_grade_nine_rows_saturated
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hxContacts : bareContacts G H x = 10)
    (hEdge : ∃ u v, u ∈ H \ insert x (H.filter (Bare G x)) ∧
      v ∈ H \ insert x (H.filter (Bare G x)) ∧ Bare G u v) :
    ∀ y ∈ H.filter (Bare G x), bareDegree G y = 9 →
      bareContacts G H y = 2 ∧ ElevenHighThirteen.spokes G H y = 7 ∧ PureAt G y := by
  classical
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  have hProfile := top_high_contact_root_row_profile ctx hH hAlpha hHigh hxContacts
  change bareDegree G x = 10 ∧ x ∈ H ∧ P.card = 10 ∧ G.IsIndepSet P ∧
    OrdinaryLocal G P ∧ G.neighborFinset x = P ∧ PureAt G x ∧ G.degree x = 10 ∧
    63 ≤ ElevenHighThirteen.effective G P ∧ 13 + spokeDeficit G H P ≤ 26 ∧
    57 ≤ ∑ y ∈ P, ElevenHighThirteen.spokes G H y ∧
    ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ ElevenHighThirteen.spokes G H y ∧ ElevenHighThirteen.spokes G H y ≤ 7 ∧
      bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) at hProfile
  rcases hProfile with ⟨hx10, hxH, hPcard, hPind, hLocal, hN, hPureX,
    hDegX, hFloor, hBudget, hSpokeSum, hRows⟩
  have hxnotP : x ∉ P := by
    simp only [P, mem_filter]
    intro ⟨_, hxx⟩
    exact G.irrefl hxx.1
  have hInsSub : insert x P ⊆ H := insert_subset hxH (filter_subset _ _)
  have hInsCard : (insert x P).card = 11 := by
    rw [card_insert_of_notMem hxnotP, hPcard]
  have hQcard : Q.card = 2 := by
    dsimp [Q]
    rw [card_sdiff_of_subset hInsSub, hH, hInsCard]
  obtain ⟨u, v, huQ0, hvQ0, huv⟩ := hEdge
  have huQ : u ∈ Q := huQ0
  have hvQ : v ∈ Q := hvQ0
  intro y hyP hy9
  have hContactsSubset : H.filter (Bare G y) ⊆ insert x (Q.filter (Bare G y)) := by
    intro z hz
    rcases mem_filter.mp hz with ⟨hzH, hzy⟩
    by_cases hzx : z = x
    · subst z
      exact mem_insert_self _ _
    · have hznotP : z ∉ P := by
        intro hzP
        have hyz : y ≠ z := by
          intro hyz
          subst z
          exact hzy.1.ne rfl
        exact hPind hyP hzP hyz hzy.1
      have hzQ : z ∈ Q := by
        simp only [Q, mem_sdiff, mem_insert]
        exact ⟨hzH, fun h => h.elim hzx hznotP⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hzQ, hzy⟩)
  have hQcontacts : (Q.filter (Bare G y)).card ≤ 1 := by
    by_cases hyu : Bare G y u
    · have hvnot : v ∉ Q.filter (Bare G y) := by
        intro hv
        have hyv := (mem_filter.mp hv).2
        exact huv.2 ⟨y, hyu.1, hyv.1⟩
      have hsub : Q.filter (Bare G y) ⊆ Q.erase v := by
        intro z hz
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hz).1⟩
        intro hzv
        subst z
        exact hvnot hz
      calc
        _ ≤ (Q.erase v).card := card_le_card hsub
        _ ≤ 1 := by rw [card_erase_of_mem hvQ, hQcard]
    · have hunot : u ∉ Q.filter (Bare G y) := by
        intro hu
        exact hyu ((mem_filter.mp hu).2)
      have hsub : Q.filter (Bare G y) ⊆ Q.erase u := by
        intro z hz
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hz).1⟩
        intro hzu
        subst z
        exact hunot hz
      calc
        _ ≤ (Q.erase u).card := card_le_card hsub
        _ ≤ 1 := by rw [card_erase_of_mem huQ, hQcard]
  have hContacts : bareContacts G H y ≤ 2 := by
    change (H.filter (Bare G y)).card ≤ 2
    calc
      _ ≤ (insert x (Q.filter (Bare G y))).card := card_le_card hContactsSubset
      _ = 1 + (Q.filter (Bare G y)).card := by
        have hxq : x ∉ Q.filter (Bare G y) := by
          intro hxq
          have hxQ := (mem_filter.mp hxq).1
          exact (mem_sdiff.mp hxQ).2 (mem_insert_self x P)
        rw [card_insert_of_notMem hxq]
        omega
      _ ≤ 2 := by omega
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) y).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) y).2] at hCut
  change bareContacts G H y + ElevenHighThirteen.spokes G H y = bareDegree G y at hCut
  rcases hRows y hyP with ⟨hdeg, hcont, hspLo, hspHi, hdegHi, hPureImp⟩
  have hEq : bareContacts G H y + ElevenHighThirteen.spokes G H y = 9 := by
    rw [hy9] at hCut
    exact hCut
  have hContactsEq : bareContacts G H y = 2 := by omega
  have hSpokesEq : ElevenHighThirteen.spokes G H y = 7 := by omega
  exact ⟨hContactsEq, hSpokesEq, hPureImp hy9⟩

#print axioms next_high_contact_edge_core_grade_nine_rows_pure
#print axioms top_high_contact_edge_core_grade_nine_rows_saturated

/-- In every h=10 rooted profile, a selected grade-nine spoke must reach at
least one of the two omitted highs. -/
theorem top_high_contact_grade_nine_reaches_omitted_high
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hxContacts : bareContacts G H x = 10) :
    ∀ y ∈ H.filter (Bare G x), bareDegree G y = 9 →
      ∃ z ∈ H \ insert x (H.filter (Bare G x)), Bare G y z := by
  classical
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  have hProfile := top_high_contact_root_row_profile ctx hH hAlpha hHigh hxContacts
  change bareDegree G x = 10 ∧ x ∈ H ∧ P.card = 10 ∧ G.IsIndepSet P ∧
    OrdinaryLocal G P ∧ G.neighborFinset x = P ∧ PureAt G x ∧ G.degree x = 10 ∧
    63 ≤ ElevenHighThirteen.effective G P ∧ 13 + spokeDeficit G H P ≤ 26 ∧
    57 ≤ ∑ y ∈ P, ElevenHighThirteen.spokes G H y ∧
    ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ ElevenHighThirteen.spokes G H y ∧ ElevenHighThirteen.spokes G H y ≤ 7 ∧
      bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) at hProfile
  rcases hProfile with ⟨hx10, hxH, hPcard, hPind, hLocal, hN, hPureX,
    hDegX, hFloor, hBudget, hSpokeSum, hRows⟩
  have hxnotP : x ∉ P := by
    simp only [P, mem_filter]
    intro ⟨_, hxx⟩
    exact G.irrefl hxx.1
  have hInsSub : insert x P ⊆ H := insert_subset hxH (filter_subset _ _)
  have hInsCard : (insert x P).card = 11 := by
    rw [card_insert_of_notMem hxnotP, hPcard]
  have hQcard : Q.card = 2 := by
    dsimp [Q]
    rw [card_sdiff_of_subset hInsSub, hH, hInsCard]
  intro y hyP hy9
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) y).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) y).2] at hCut
  change bareContacts G H y + ElevenHighThirteen.spokes G H y = bareDegree G y at hCut
  rcases hRows y hyP with ⟨hdeg, hcont, hspLo, hspHi, hdegHi, hPureImp⟩
  have hContactLower : 2 ≤ bareContacts G H y := by
    rw [hy9] at hCut
    omega
  have hContactSubset : H.filter (Bare G y) ⊆ insert x (Q.filter (Bare G y)) := by
    intro z hz
    rcases mem_filter.mp hz with ⟨hzH, hzy⟩
    by_cases hzx : z = x
    · subst z
      exact mem_insert_self _ _
    · have hznotP : z ∉ P := by
        intro hzP
        have hyz : y ≠ z := by
          intro hyz
          subst z
          exact hzy.1.ne rfl
        exact hPind hyP hzP hyz hzy.1
      have hzQ : z ∈ Q := by
        simp only [Q, mem_sdiff, mem_insert]
        exact ⟨hzH, fun h => h.elim hzx hznotP⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hzQ, hzy⟩)
  by_contra hNone
  have hQempty : Q.filter (Bare G y) = ∅ := by
    ext z
    constructor
    · intro hz
      exact False.elim (hNone ⟨z, (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩)
    · intro hz
      simpa using hz
  have hContactUpper : bareContacts G H y ≤ 1 := by
    change (H.filter (Bare G y)).card ≤ 1
    calc
      _ ≤ (insert x (Q.filter (Bare G y))).card := card_le_card hContactSubset
      _ = 1 := by rw [hQempty]; simp
  omega

#print axioms top_high_contact_grade_nine_reaches_omitted_high

/-- The two edge-core mask profiles where every row uses the same omitted
endpoint are impossible: that endpoint would have eleven Bare high contacts. -/
theorem top_high_contact_uniform_edge_endpoint_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hxContacts : bareContacts G H x = 10)
    (q r : Fin 67) (hq : q ∈ H \ insert x (H.filter (Bare G x)))
    (hr : r ∈ H \ insert x (H.filter (Bare G x))) (hqr : Bare G q r)
    (hAll : ∀ y ∈ H.filter (Bare G x), Bare G y q) : False := by
  classical
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  have hProfile := top_high_contact_root_row_profile ctx hH hAlpha hHigh hxContacts
  change bareDegree G x = 10 ∧ x ∈ H ∧ P.card = 10 ∧ G.IsIndepSet P ∧
    OrdinaryLocal G P ∧ G.neighborFinset x = P ∧ PureAt G x ∧ G.degree x = 10 ∧
    63 ≤ ElevenHighThirteen.effective G P ∧ 13 + spokeDeficit G H P ≤ 26 ∧
    57 ≤ ∑ y ∈ P, ElevenHighThirteen.spokes G H y ∧
    ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ ElevenHighThirteen.spokes G H y ∧ ElevenHighThirteen.spokes G H y ≤ 7 ∧
      bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) at hProfile
  rcases hProfile with ⟨hx10, hxH, hPcard, hPind, hLocal, hN, hPureX,
    hDegX, hFloor, hBudget, hSpokeSum, hRows⟩
  have hqQ : q ∈ Q := hq
  have hrQ : r ∈ Q := hr
  have hrnotP : r ∉ P := by
    intro hrP
    exact (mem_sdiff.mp hrQ).2 (mem_insert_of_mem hrP)
  have hSupport : insert r P ⊆ H.filter (Bare G q) := by
    intro z hz
    rcases mem_insert.mp hz with hzr | hzP
    · subst z
      exact mem_filter.mpr ⟨(mem_sdiff.mp hrQ).1,hqr⟩
    · have hyq := hAll z hzP
      have hqy : Bare G q z := by
        refine ⟨hyq.1.symm, ?_⟩
        rintro ⟨w, hwq, hwz⟩
        exact hyq.2 ⟨w, hwz, hwq⟩
      exact mem_filter.mpr ⟨filter_subset _ _ hzP,hqy⟩
  have hSupportCard : (insert r P).card = 11 := by
    rw [card_insert_of_notMem hrnotP,hPcard]
  have hContacts : 11 ≤ bareContacts G H q := by
    change 11 ≤ (H.filter (Bare G q)).card
    rw [← hSupportCard]
    exact card_le_card hSupport
  have hDegreeCap : bareDegree G q ≤ 10 := by
    exact (bare_degree_le_independence_number G q).trans_eq hAlpha
  have hContactCap : bareContacts G H q ≤ bareDegree G q := by
    change (H.filter (Bare G q)).card ≤ (univ.filter (Bare G q)).card
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  omega

#print axioms top_high_contact_uniform_edge_endpoint_impossible

end Erdos151.Order67.RankTenJoint

