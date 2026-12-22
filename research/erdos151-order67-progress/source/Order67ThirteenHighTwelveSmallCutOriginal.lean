import Order67ThirteenHighTwelveMaximumCutLabels
import Order67ThirteenHighTwelveFourLeafObligations
import Order67ThirteenHighTwelveOneVertexCover

/-! Every zero-mark maximum has a labelled omitted graph on two to five vertices. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

def smallCoreList : (r : ℕ) → List (SimpleGraph (Fin r))
  | 1 => atlasEightReps1
  | 2 => atlasEightReps2
  | 3 => atlasEightReps3
  | 4 => atlasEightReps4
  | 5 => atlasEightReps5
  | _ => []

theorem small_core_coverage {r : ℕ} (hLo : 1 ≤ r) (hHi : r ≤ 5)
    (B : SimpleGraph (Fin r)) (hB : AtlasTriangleFree B) :
    ∃ Q ∈ smallCoreList r, Nonempty (B ≃g Q) := by
  interval_cases r
  · exact atlasEightCover1 B hB
  · exact atlasEightCover2 B hB
  · exact atlasEightCover3 B hB
  · exact atlasEightCover4 B hB
  · exact atlasEightCover5 B hB

def selectedCut {r w : ℕ} (hw : r+w=13) : Finset (Fin 13) :=
  univ.image (insideLabel hw)

def CutPossible {r w : ℕ} (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → ℕ) : Prop :=
  let F := indexedCut hw B m
  let S := selectedCut hw
  AtlasTriangleFree F ∧ ∃ grade : Fin 13 → ℕ,
    (∀ i, 6 ≤ grade i ∧ contacts F univ i ≤ grade i ∧ grade i ≤ initialCap (contacts F univ i)) ∧
    (∃ i, grade i = 10) ∧ (∀ i ∈ S, grade i ≤ 9 ∧ contacts F univ i ≤ 4) ∧
    (S.filter (fun i => 2 ≤ contacts F univ i)).card ≤ 2 ∧
    (∀ cap : Fin 13 → ℕ, (∀ i, grade i ≤ cap i) →
      MaxWindowOn F cap S ∧ 4 ≤ (S.filter (fun i => contacts F univ i = 1 ∧ 8 ≤ cap i)).card ∧
      ∀ i, 7 ≤ grade i → BareWindow F cap i (grade i))

theorem labelled_small_cut_of_given_maximum {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ (r w : ℕ) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → ℕ),
      r = (H \ I).card ∧ w = (I ∩ H).card ∧
      2 ≤ r ∧ r ≤ 5 ∧ B ∈ smallCoreList r ∧ Monotone m ∧ (∀ j, m j < 2^r) ∧
      (∃ o : Fin r ↪ Fin 67, univ.map o = H \ I ∧ ∀ i j, B.Adj i j ↔ Bare G (o i) (o j)) ∧
      CutPossible hw B m := by
  intro H hSp
  have hH : H.card = 13 := hCount
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,fun v hv => (hSp v hv).trans (by decide)⟩
  obtain ⟨hTen,hNoA⟩ := rank_twelve_no_eight_weighted_grade_ten_no_nine_seven hG hCount hNo hAlpha hSp
  obtain ⟨hW,hR,hE,hSel,_⟩ := rank_twelve_no_mark_maximum_core ctx hH hAlpha hSp hNoA hI hn
  let r := (H \ I).card
  let w := (I ∩ H).card
  have hw : r+w=13 := by
    have h := card_sdiff_add_card_inter H I
    rwa [inter_comm,hH] at h
  have hSL := card_le_card (show I ∩ H ⊆ I from inter_subset_left)
  have hr : 2 ≤ r := rank_twelve_no_mark_maximum_omits_two_highs hG hCount hNo hAlpha hI hn hSp
  have cover (Q : SimpleGraph (Fin r)) (hQ : AtlasTriangleFree Q) :
      ∃ i : {U // U ∈ smallCoreList r}, Nonempty (Q ≃g i.val) := by
    obtain ⟨U,hu,hIso⟩ := small_core_coverage (by omega) hR Q hQ
    exact ⟨⟨U,hu⟩,hIso⟩
  obtain ⟨k,o,ho,hB⟩ := HighCut.label_bare_cut (G := G) (H := H \ I) (rfl : (H \ I).card=r) _ cover
  obtain ⟨m,e,hMono,hBound,hImage,hAdj,hO,hIn,_⟩ :=
    sorted_incidence_cut hw (rfl : (I ∩ H).card=w) hI ho hB
  let F := indexedCut hw k.val m
  have hMap : selectedLabels e I = selectedCut hw := by
    ext i
    obtain ⟨a,rfl⟩ := (cutIndex hw).surjective i
    cases a with
    | inr j =>
      exact iff_of_true (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (hIn j)).1⟩)
        (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    | inl j =>
      constructor
      · intro hi
        have hJI := (mem_filter.mp hi).2
        rw [hO] at hJI
        have hj : o j ∈ H \ I := by
          exact (congrArg (fun A : Finset (Fin 67) => o j ∈ A) ho).mp
            (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
        exact False.elim ((mem_sdiff.mp hj).2 hJI)
      · rintro hh
        obtain ⟨l,_,he⟩ := mem_image.mp hh
        have : (Sum.inr l : Fin r ⊕ Fin w) = .inl j := (cutIndex hw).injective he
        contradiction
  have heH (i : Fin 13) : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hDeg (i : Fin 13) := (projected_contacts (J := I) (F := F) hImage hAdj i).2
  have hS : (selectedCut hw).map e = I ∩ H := hMap ▸ RankTenJoint.selectedLabels_map hImage
  obtain ⟨x,hxH,hx10⟩ := hTen
  change x ∈ H at hxH
  rw [← hImage] at hxH
  obtain ⟨z,_,rfl⟩ := mem_map.mp hxH
  have hTriangle : AtlasTriangleFree F := by
    intro i j l hij hjl hli
    exact ((hAdj i j).mp hij).2 ⟨e l,((hAdj l i).mp hli).1,((hAdj j l).mp hjl).1.symm⟩
  refine ⟨r,w,hw,k.val,m,rfl,rfl,hr,hR,k.property,hMono,hBound,⟨o,ho,hB⟩,hTriangle,
    (fun j => bareDegree G (e j)),?_,⟨z,hx10⟩,?_,?_,?_⟩
  · intro i
    change 6 ≤ bareDegree G (e i) ∧ contacts F univ i ≤ bareDegree G (e i) ∧ _
    rw [hDeg]
    have hPart := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
    exact ⟨(mem_filter.mp (heH i)).2,by omega,initial_grade_cap ctx hH hAlpha hSp hNoA (heH i)⟩
  · intro i hi
    have hs : e i ∈ I ∩ H := hS ▸ mem_map.mpr ⟨i,hi,rfl⟩
    exact ⟨(hSel _ hs).1,(hDeg i).trans_le (hSel _ hs).2⟩
  · rw [← hS,filter_map,card_map] at hE
    change ((selectedCut hw).filter (fun i => 2 ≤ contacts F univ i)).card ≤ 2
    simp only [hDeg]
    exact hE
  · intro cap hCap
    rw [← hMap]
    have hFour := rank_twelve_no_eight_original_maximum_four_eight_seven hG hCount hNo hAlpha hSp
    exact ⟨maximum_window_of_original ctx hH hAlpha hSp hI hn hImage hAdj hCap,
      projected_maximum_leaves hImage hAdj hCap (hFour _ hI hn),
      bare_window_of_original ctx hH hAlpha (fun y hy => Nat.le_trans (by decide : 5 ≤ 6) (mem_filter.mp hy).2)
        hSp hFour hImage hAdj hCap⟩

theorem small_cut_of_given_maximum {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ (r w : ℕ) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → ℕ),
      r = (H \ I).card ∧ w = (I ∩ H).card ∧
      2 ≤ r ∧ r ≤ 5 ∧ B ∈ smallCoreList r ∧ Monotone m ∧ (∀ j, m j < 2^r) ∧
      CutPossible hw B m := by
  intro H hSp
  obtain ⟨r,w,hw,B,m,he,he',hr,ht,hB,hm,hb,_,hp⟩ :=
    labelled_small_cut_of_given_maximum hG hCount hNo hAlpha hI hn hSp
  exact ⟨r,w,hw,B,m,he,he',hr,ht,hB,hm,hb,hp⟩

theorem small_cut_of_original {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ (r w : ℕ) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → ℕ),
      2 ≤ r ∧ r ≤ 5 ∧ B ∈ smallCoreList r ∧ Monotone m ∧ (∀ j, m j < 2^r) ∧
      CutPossible hw B m := by
  intro H hSp
  obtain ⟨I,hMax⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨r,w,hw,B,m,_,_,h⟩ := small_cut_of_given_maximum hG hCount hNo hAlpha
    hMax.isIndepSet (hMax.card_eq.trans hAlpha) hSp
  exact ⟨r,w,hw,B,m,h⟩

#print axioms small_core_coverage
#print axioms labelled_small_cut_of_given_maximum
#print axioms small_cut_of_given_maximum
#print axioms small_cut_of_original
end Erdos151.Order67.RankTwelveSupport
