import Order67ElevenAnchorSixTen
import Order67TenAnchorTightLinks

/-! Forced residue edges for eleven anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def ElevenAnchorForcedEdge (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67)) (x y : Fin 67) : Prop :=
  G.Adj x y ∧ (∃ w ∈ R, G.Adj w x ∧ G.Adj w y) ∧
    ∃ J ⊆ R, J.card = 1 ∧ G.IsIndepSet J ∧ ∀ j ∈ J, ¬ G.Adj x j ∧ ¬ G.Adj y j

open Classical in
theorem eleven_anchor_forced_edge_common {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I)
    (hForced : ElevenAnchorForcedEdge G (residue (G := G) I) x y) :
    ∃ a ∈ I, G.Adj a x ∧ G.Adj a y := by
  obtain ⟨hxy, ⟨w, _, hwx, hwy⟩, J, hJR, hJSize, hJ, hMiss⟩ := hForced
  by_contra! hNoCommon
  let S := insert x (insert y J)
  have hSR : S ⊆ residue (G := G) I := insert_subset hx (insert_subset hy hJR)
  have hxJ : x ∉ J := fun h => (hMiss x h).2 hxy.symm
  have hyJ : y ∉ J := fun h => (hMiss y h).1 hxy
  have hxNew : x ∉ insert y J := by simp [hxy.ne, hxJ]
  have hySafe : Safe G (insert y J) := safe_insert (safe_of_independent hJ)
    (fun j hj h => (hMiss j hj).2 h.1) (fun u hu v hv h => hJ hu hv h.2.2.ne h.2.2)
  have hsSafe : Safe G S := by
    apply safe_insert hySafe
    · intro z hz hBare
      rcases mem_insert.mp hz with hzEq | hzJ
      · subst z
        exact hBare.2 ⟨w, hwx, hwy⟩
      · exact (hMiss z hzJ).1 hBare.1
    · rintro u hu v hv ⟨hxu, hxv, huv⟩
      rcases mem_insert.mp hu with huEq | huJ
      · subst u
        rcases mem_insert.mp hv with hvEq | hvJ
        · subst v
          exact G.irrefl huv
        · exact (hMiss v hvJ).1 hxv
      · exact (hMiss u huJ).1 hxu
  have hCombined : Safe G (I ∪ S) := by
    refine safe_union_of_no_cross_triangle (safe_of_independent hI) hsSafe ?_ ?_ ?_
    · intro a ha z hz hb
      exact residue_misses_anchors (hSR hz) a ha
        ⟨hb.1.symm, fun ⟨v, hva, hvz⟩ => hb.2 ⟨v, hvz, hva⟩⟩
    · rintro a ha b hb z hz ⟨hab, _, _⟩
      exact hI ha hb hab.ne hab
    · rintro u hu v hv a ha ⟨huv, hua, hva⟩
      simp only [S, mem_insert] at hu hv
      rcases hu with rfl | rfl | hu
      · rcases hv with rfl | rfl | hv
        · exact G.irrefl huv
        · exact hNoCommon a ha hua.symm hva.symm
        · exact (hMiss v hv).1 huv
      · rcases hv with rfl | rfl | hv
        · exact hNoCommon a ha hva.symm hua.symm
        · exact G.irrefl huv
        · exact (hMiss v hv).2 huv
      · rcases hv with rfl | rfl | hv
        · exact (hMiss u hu).1 huv.symm
        · exact (hMiss u hu).2 huv.symm
        · exact hJ hu hv huv.ne huv
  have hDis : Disjoint I S := Finset.disjoint_left.mpr fun u huI huS => (mem_residue.mp (hSR huS)).1 huI
  have hCard := hNo14 _ hCombined
  rw [card_union_of_disjoint hDis, hSize] at hCard
  change 11 + (insert x (insert y J)).card ≤ 13 at hCard
  rw [card_insert_of_notMem hxNew, card_insert_of_notMem hyJ, hJSize] at hCard
  omega


open Classical in
/-- Two incident forced edges in a triangle need distinct ordinary anchors. -/
theorem eleven_forced_triangle_two_anchors {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {x y z : Fin 67} (hG : G.CliqueFree 4)
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (hx : x ∈ residue (G := G) I)
    (hy : y ∈ residue (G := G) I) (hz : z ∈ residue (G := G) I)
    (hxy : ElevenAnchorForcedEdge G (residue (G := G) I) x y)
    (hxz : ElevenAnchorForcedEdge G (residue (G := G) I) x z)
    (hyz : G.Adj y z) : 2 ≤ (ordinaryNeighbors (G := G) I x).card := by
  obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hy hxy
  obtain ⟨b, hb, hbx, hbz⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hz hxz
  have hab : a ≠ b := by
    intro h
    subst b
    have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz, rfl⟩
    apply hG _
    apply hTri.insert (a := a)
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have haN : a ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨ha, hax.symm⟩
  have hbN : b ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨hb, hbx.symm⟩
  exact one_lt_card.mpr ⟨a, haN, b, hbN, hab⟩

/-- Each vertex of the two-triangle graph lies in a triangle and has a
common nonneighbor with either incident triangle edge. -/
theorem eleven_two_triangles_vertex_pattern :
    ∀ x : Fin 6, ∃ y z w : Fin 6,
      (turanGraph 6 2)ᶜ.Adj x y ∧ (turanGraph 6 2)ᶜ.Adj x z ∧
      (turanGraph 6 2)ᶜ.Adj y z ∧ ¬ (turanGraph 6 2)ᶜ.Adj w x ∧
      ¬ (turanGraph 6 2)ᶜ.Adj w y ∧ ¬ (turanGraph 6 2)ᶜ.Adj w z := by
  decide +kernel

open Classical in
/-- Every vertex of the six-edge residue has two ordinary anchor contacts. -/
theorem eleven_six_six_ordinary_degree_ge_two
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6) :
    ∀ x ∈ residue (G := G) I, 2 ≤ (ordinaryNeighbors (G := G) I x).card ∧
      ∃ y ∈ residue (G := G) I, ∃ z ∈ residue (G := G) I,
        ElevenAnchorForcedEdge G (residue (G := G) I) x y ∧
        ElevenAnchorForcedEdge G (residue (G := G) I) x z ∧
        ElevenAnchorForcedEdge G (residue (G := G) I) y z := by
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  obtain ⟨iso⟩ := eleven_anchor_six_residue_turan hNo14 hI hSize hR hE
  change Bᶜ ≃g turanGraph 6 2 at iso
  have hRel (u v : Fin 6) :
      G.Adj (iso.symm u).val (iso.symm v).val ↔ (turanGraph 6 2)ᶜ.Adj u v := by
    by_cases huv : u = v
    · subst v
      simp
    · have hfne : iso.symm u ≠ iso.symm v := fun h => huv (iso.symm.injective h)
      have hh : Bᶜ.Adj (iso.symm u) (iso.symm v) ↔ (turanGraph 6 2).Adj u v :=
        iso.symm.map_rel_iff
      have hn := not_congr hh
      simpa [SimpleGraph.compl_adj, hfne, huv, B] using hn
  intro x hx
  let u := iso ⟨x, hx⟩
  obtain ⟨y, z, w, hxy, hxz, hyz, hwx, hwy, hwz⟩ := eleven_two_triangles_vertex_pattern u
  let X := (iso.symm u).val
  let Y := (iso.symm y).val
  let Z := (iso.symm z).val
  let W := (iso.symm w).val
  have hX : X = x := by simp [X, u]
  have hXR : X ∈ R := (iso.symm u).property
  have hYR : Y ∈ R := (iso.symm y).property
  have hZR : Z ∈ R := (iso.symm z).property
  have hWR : W ∈ R := (iso.symm w).property
  have hXY : G.Adj X Y := (hRel u y).mpr hxy
  have hXZ : G.Adj X Z := (hRel u z).mpr hxz
  have hYZ : G.Adj Y Z := (hRel y z).mpr hyz
  have hWX : ¬ G.Adj W X := fun h => hwx ((hRel w u).mp h)
  have hWY : ¬ G.Adj W Y := fun h => hwy ((hRel w y).mp h)
  have hWZ : ¬ G.Adj W Z := fun h => hwz ((hRel w z).mp h)
  have hForcedXY : ElevenAnchorForcedEdge G R X Y := by
    refine ⟨hXY, ⟨Z, hZR, hXZ.symm, hYZ.symm⟩, {W}, ?_, by simp, by simp, ?_⟩
    · simpa using hWR
    · intro j hj
      have : j = W := mem_singleton.mp hj
      subst j
      exact ⟨fun h => hWX h.symm, fun h => hWY h.symm⟩
  have hForcedXZ : ElevenAnchorForcedEdge G R X Z := by
    refine ⟨hXZ, ⟨Y, hYR, hXY.symm, hYZ⟩, {W}, ?_, by simp, by simp, ?_⟩
    · simpa using hWR
    · intro j hj
      have : j = W := mem_singleton.mp hj
      subst j
      exact ⟨fun h => hWX h.symm, fun h => hWZ h.symm⟩
  have hForcedYZ : ElevenAnchorForcedEdge G R Y Z := by
    refine ⟨hYZ, ⟨X, hXR, hXY, hXZ⟩, {W}, ?_, by simp, by simp, ?_⟩
    · simpa using hWR
    · intro j hj
      have : j = W := mem_singleton.mp hj
      subst j
      exact ⟨fun h => hWY h.symm, fun h => hWZ h.symm⟩
  have h := eleven_forced_triangle_two_anchors hG hNo14 hI hSize hXR hYR hZR
    hForcedXY hForcedXZ hYZ
  refine ⟨by simpa [hX] using h, Y, hYR, Z, hZR, ?_, ?_, hForcedYZ⟩
  · simpa [hX] using hForcedXY
  · simpa [hX] using hForcedXZ

open Classical in
/-- The ordinary-degree bound rules out all unique residue contacts and
leaves only the two lowest-cost private-size profiles. -/
theorem eleven_six_six_remaining_profiles
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6) :
    (∀ a, (ordinaryUnique (G := G) I (residue (G := G) I) a).card = 0) ∧
    (∀ a ∈ I, 1 ≤ (privateGroup (G := G) I a).card) ∧
    (∑ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card) ≤ 13 ∧
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    (c 1 = 0 ∧ c 2 = 6 ∧ c 3 = 5) ∨ (c 1 = 1 ∧ c 2 = 4 ∧ c 3 = 6) := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let cross := fun a => crossContacts (G := G) I R a
  have hDegree := eleven_six_six_ordinary_degree_ge_two hG hNo14 hI hSize hR hE
  have hOrd : 12 ≤ ord := by
    have h := sum_le_sum (s := R) (fun x hx => (hDegree x hx).1)
    simp only [sum_const, smul_eq_mul] at h
    change R.card = 6 at hR
    omega
  have hUnique (a : Fin 67) : (ordinaryUnique (G := G) I R a).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxR, hxN⟩ := mem_filter.mp hx
    have hd := (hDegree x hxR).1
    rw [hxN, card_singleton] at hd
    omega
  have hBudget := (eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal).2.2
  change 2 * (G.induce (R : Set (Fin 67))).edgeFinset.card + ord +
    (∑ a ∈ I, cross a) ≤ 13 * R.card at hBudget
  have hCosts := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_refined_base hG hNo14 hI hSize ha)
  change (∑ a ∈ I, elevenAnchorRefinedCrossBase R.card
    (G.induce (R : Set (Fin 67))).edgeFinset.card (privateGroup (G := G) I a).card) ≤
      ∑ a ∈ I, cross a at hCosts
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorRefinedCrossBase R.card
    (G.induce (R : Set (Fin 67))).edgeFinset.card)] at hCosts
  change R.card = 6 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 6 at hE
  rw [hR, hE] at hCosts hBudget
  norm_num [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase] at hCosts
  change 3 * c 2 + 7 * c 3 ≤ ∑ a ∈ I, cross a at hCosts
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  dsimp only at hProfile
  rw [hR, hE] at hProfile
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 6, c 0, c 1, c 2, c 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  have hSmall : (c 1 = 0 ∧ c 2 = 6 ∧ c 3 = 5) ∨
      (c 1 = 1 ∧ c 2 = 4 ∧ c 3 = 6) := by
    rcases hProfile with h | h | h | h <;> omega
  have hc0 : c 0 = 0 := by rcases hProfile with h | h | h | h <;> omega
  have hPositive : ∀ a ∈ I, 1 ≤ (privateGroup (G := G) I a).card := by
    intro a ha
    have hSizeEq := eleven_anchor_private_size_eq hNo14 hI hSize ha
    by_contra! h
    have hp : elevenAnchorPrivateSize G I a = 0 := Fin.ext (by omega)
    have hmem : a ∈ I.filter (fun x => elevenAnchorPrivateSize G I x = 0) := mem_filter.mpr ⟨ha, hp⟩
    have hpos : 0 < (I.filter fun x => elevenAnchorPrivateSize G I x = 0).card := card_pos.mpr ⟨a, hmem⟩
    change 0 < c 0 at hpos
    omega
  have hAtLeast : 53 ≤ 3 * c 2 + 7 * c 3 := by rcases hSmall with h | h <;> omega
  exact ⟨hUnique, hPositive, by change ord ≤ 13; omega, hSmall⟩

open Classical in
/-- If a two-private anchor covers an edge of a forced triangle, both
endpoints need at least three ordinary anchor contacts. -/
theorem eleven_two_private_forced_triangle_degree
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a x y z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I)
    (hz : z ∈ residue (G := G) I)
    (hxy : G.Adj x y) (hxz : ElevenAnchorForcedEdge G (residue (G := G) I) x z)
    (hyz : ElevenAnchorForcedEdge G (residue (G := G) I) y z)
    (hax : G.Adj a x) (hay : G.Adj a y) :
    3 ≤ (ordinaryNeighbors (G := G) I x).card ∧
      3 ≤ (ordinaryNeighbors (G := G) I y).card := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let L := R.filter (G.Adj a)
  have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
    (mem_filter.mpr ⟨hx, hax⟩)
  have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
    (mem_filter.mpr ⟨hy, hay⟩)
  obtain ⟨b, hb, hxb, hyb⟩ :=
    (local_anchor_near_saturated_untouched_pair hNo14 hI ha (by omega) hxT hyT hxy.ne).resolve_left
      (fun h => h.2 ⟨a, hax, hay⟩)
  obtain ⟨c, hc, hcx, hcz⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hz hxz
  obtain ⟨d, hd, hdy, hdz⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hy hz hyz
  have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy, hxz.1, hyz.1, rfl⟩
  have hNotZ (v : Fin 67) (hvx : G.Adj v x) (hvy : G.Adj v y) : ¬ G.Adj v z := by
    intro hvz
    apply hG _
    apply hTri.insert (a := v)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have haZ := hNotZ a hax hay
  have hbZ := hNotZ b hxb.symm hyb.symm
  have hab : a ≠ b := (mem_erase.mp hb).1.symm
  have hac : a ≠ c := fun h => haZ (h.symm ▸ hcz)
  have hbc : b ≠ c := fun h => hbZ (h.symm ▸ hcz)
  have had : a ≠ d := fun h => haZ (h.symm ▸ hdz)
  have hbd : b ≠ d := fun h => hbZ (h.symm ▸ hdz)
  have hThree (v p q r : Fin 67) (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I)
      (hpv : G.Adj p v) (hqv : G.Adj q v) (hrv : G.Adj r v)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
      3 ≤ (ordinaryNeighbors (G := G) I v).card := by
    have hSub : ({p, q, r} : Finset (Fin 67)) ⊆ ordinaryNeighbors (G := G) I v := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_ordinaryNeighbors.mpr ⟨hp, hpv.symm⟩
      · exact mem_ordinaryNeighbors.mpr ⟨hq, hqv.symm⟩
      · exact mem_ordinaryNeighbors.mpr ⟨hr, hrv.symm⟩
    have hc := card_le_card hSub
    simpa [hpq, hpr, hqr] using hc
  exact ⟨hThree x a b c ha (mem_of_mem_erase hb) hc hax hxb.symm hcx hab hac hbc,
    hThree y a b d ha (mem_of_mem_erase hb) hd hay hyb.symm hdy hab had hbd⟩

open Classical in
/-- A six-vertex ledger with total at most thirteen has at most one
vertex whose contribution exceeds the baseline two. -/
theorem eleven_six_ordinary_one_excess {R : Finset (Fin 67)} {d : Fin 67 → Nat}
    (hR : R.card = 6) (hLow : ∀ x ∈ R, 2 ≤ d x) (hSum : ∑ x ∈ R, d x ≤ 13)
    {x y : Fin 67} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (hX : 3 ≤ d x) (hY : 3 ≤ d y) : False := by
  have hy' : y ∈ R.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hBase := sum_le_sum (s := (R.erase x).erase y)
    (fun z hz => hLow z (mem_of_mem_erase (mem_of_mem_erase hz)))
  simp only [sum_const, smul_eq_mul] at hBase
  have hSplitX := sum_erase_add R d hx
  have hSplitY := sum_erase_add (R.erase x) d hy'
  rw [card_erase_of_mem hy', card_erase_of_mem hx, hR] at hBase
  omega

open Classical in
/-- With eleven anchors, a saturated three-private group has no ordinary
residue link once its unique-contact set is empty. -/
theorem eleven_three_private_link_empty {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {a : Fin 67} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : (privateGroup (G := G) I a).card = 3)
    (hQ : (ordinaryUnique (G := G) I (residue (G := G) I) a).card = 0) :
    tenAnchorLink (G := G) I a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hQempty := card_eq_zero.mp hQ
  have hSub : ({x} : Finset (Fin 67)) ⊆ tenAnchorLink (G := G) I a \
      ordinaryUnique (G := G) I (residue (G := G) I) a := by
    intro y hy
    obtain rfl := mem_singleton.mp hy
    simp [hx, hQempty]
  have h := local_anchor_link_independent_budget hG hNo14 hI ha hSub
    (show G.IsIndepSet ({x} : Finset (Fin 67)) by simp)
  simp [hP, hQ, hSize] at h

open Classical in
/-- In a forced triangle, the tight ordinary ledger makes each edge use
an anchor with exactly one private vertex. -/
theorem eleven_forced_triangle_edge_one_private
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {x y z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hLow : ∀ v ∈ residue (G := G) I, 2 ≤ (ordinaryNeighbors (G := G) I v).card)
    (hSum : (∑ v ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I v).card) ≤ 13)
    (hQ : ∀ a, (ordinaryUnique (G := G) I (residue (G := G) I) a).card = 0)
    (hP : ∀ a ∈ I, 1 ≤ (privateGroup (G := G) I a).card)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I)
    (hz : z ∈ residue (G := G) I)
    (hxy : ElevenAnchorForcedEdge G (residue (G := G) I) x y)
    (hxz : ElevenAnchorForcedEdge G (residue (G := G) I) x z)
    (hyz : ElevenAnchorForcedEdge G (residue (G := G) I) y z) :
    ∃ a ∈ I, (privateGroup (G := G) I a).card = 1 ∧ G.Adj a x ∧ G.Adj a y := by
  obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common hNo14 hI hSize hx hy hxy
  have hp := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hp0 := hP a ha
  by_cases hp1 : (privateGroup (G := G) I a).card = 1
  · exact ⟨a, ha, hp1, hax, hay⟩
  by_cases hp2 : (privateGroup (G := G) I a).card = 2
  · have ⟨hX, hY⟩ := eleven_two_private_forced_triangle_degree hG hNo14 hI hSize ha hp2
      hx hy hz hxy.1 hxz hyz hax hay
    exact False.elim (eleven_six_ordinary_one_excess hR hLow hSum hx hy hxy.1.ne hX hY)
  · have hp3 : (privateGroup (G := G) I a).card = 3 := by omega
    have hEmpty := eleven_three_private_link_empty hG hNo14 hI hSize ha hp3 (hQ a)
    have hxLink : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hx, hax⟩
    rw [hEmpty] at hxLink
    simp at hxLink

theorem eleven_forced_edge_symm {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}
    {x y : Fin 67} (h : ElevenAnchorForcedEdge G R x y) : ElevenAnchorForcedEdge G R y x := by
  obtain ⟨hxy, ⟨w, hw, hwx, hwy⟩, J, hJR, hJ, hInd, hMiss⟩ := h
  exact ⟨hxy.symm, ⟨w, hw, hwy, hwx⟩, J, hJR, hJ, hInd,
    fun j hj => ⟨(hMiss j hj).2, (hMiss j hj).1⟩⟩

open Classical in
/-- The six-edge, six-vertex residue cannot occur below the eleven-anchor
effective-contact floor. -/
theorem eleven_anchor_six_six_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6) : False := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hDegree := eleven_six_six_ordinary_degree_ge_two hG hNo14 hI hSize hR hE
  obtain ⟨hQ, hP, hSum, hProfiles⟩ :=
    eleven_six_six_remaining_profiles hG hNo14 hI hLocal hSize hCut hR hE
  change (c 1 = 0 ∧ c 2 = 6 ∧ c 3 = 5) ∨ (c 1 = 1 ∧ c 2 = 4 ∧ c 3 = 6) at hProfiles
  have hOne : c 1 ≤ 1 := by rcases hProfiles with h | h <;> omega
  have hLow : ∀ x ∈ R, 2 ≤ (ordinaryNeighbors (G := G) I x).card :=
    fun x hx => (hDegree x hx).1
  have hR' : R.card = 6 := hR
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨y, hy, z, hz, hxy, hxz, hyz⟩ := (hDegree x hx).2
  obtain ⟨a, ha, hpA, hax, hay⟩ := eleven_forced_triangle_edge_one_private
    hG hNo14 hI hSize hR hLow hSum hQ hP hx hy hz hxy hxz hyz
  obtain ⟨b, hb, hpB, hbx, hbz⟩ := eleven_forced_triangle_edge_one_private
    hG hNo14 hI hSize hR hLow hSum hQ hP hx hz hy hxz hxy (eleven_forced_edge_symm hyz)
  have haSize : elevenAnchorPrivateSize G I a = 1 := Fin.ext (by
    rw [eleven_anchor_private_size_eq hNo14 hI hSize ha, hpA]; rfl)
  have hbSize : elevenAnchorPrivateSize G I b = 1 := Fin.ext (by
    rw [eleven_anchor_private_size_eq hNo14 hI hSize hb, hpB]; rfl)
  have haMem : a ∈ I.filter (fun v => elevenAnchorPrivateSize G I v = 1) := mem_filter.mpr ⟨ha, haSize⟩
  have hbMem : b ∈ I.filter (fun v => elevenAnchorPrivateSize G I v = 1) := mem_filter.mpr ⟨hb, hbSize⟩
  have hab : a = b := card_le_one.mp hOne a haMem b hbMem
  subst b
  have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz.1, rfl⟩
  apply hG _
  apply hTri.insert (a := a)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

end Erdos151.Order67
