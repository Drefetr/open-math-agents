import Order67ThirteenHighTwelveWideFloorOriginal
import Order67ThirteenHighTenJointProjection
import Order67ThirteenHighTwelveTallPairMenu

/-! Both vertices omitted by an independent eleven of highs have at least seven high neighbours. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical
set_option maxHeartbeats 1600000

theorem wide_marked_tall_incidence_cut {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hH : H.card = 13) (h : AfterIsolation.Conclusion G H) (hI : G.IsIndepSet I)
    {r w : Nat} (hr : 2 ≤ r) (hr5 : r ≤ 5) (hw : r+w=13) (hW : w ≤ (I ∩ H).card)
    (hM : (H.filter (fun z => spokes G H z = 8)).card ≤ w)
    (hTall : ∀ P : Finset (Fin 67), P ⊆ H → G.IsIndepSet P → P.card = w →
      ∀ x ∈ H \ P, 7 ≤ bareContacts G H x) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∃ (k : Fin (coreWords r).size) (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (e : Fin 13 ↪ Fin 67),
      (∀ i j : Fin r, (packedMask (row (coreWords r) k) i.val).testBit j.val = true ↔ B.Adj i j) ∧
      Monotone m ∧ (∀ j, m j < 2^r) ∧ univ.map e = H ∧
      (∀ i j, (indexedCut hw B m).Adj i j ↔ Bare G (e i) (e j)) ∧
      (∀ i : Fin r, 7 ≤ bareContacts G H (e (cutIndex hw (.inl i)))) ∧
      (∀ i : Fin r, e (cutIndex hw (.inl i)) ∉ M) ∧
      (∀ j : Fin w, e (insideLabel hw j) ∈ M ↔ j.val < M.card) ∧
      (∀ j : Fin w, j.val < M.card → m j = 0) := by
  intro M
  obtain ⟨P,hPH,hPI,hPC,hMP⟩ := independent_high_subset_with_all_marks h hI hW hM
  have hOut : (H \ P).card = r := by rw [card_sdiff_of_subset hPH,hH,hPC]; omega
  have hIn : (P ∩ H).card = w := by rwa [inter_eq_left.mpr hPH]
  have hCover (F : SimpleGraph (Fin r)) (ht : AtlasTriangleFree F) :
      ∃ b : {B // B ∈ smallCoreList r}, Nonempty (F ≃g b.val) := by
    obtain ⟨b,hb,he⟩ := small_core_coverage (by omega) hr5 F ht
    exact ⟨⟨b,hb⟩,he⟩
  obtain ⟨b,o,ho,hB⟩ := HighCut.label_bare_cut (G := G) hOut _ hCover
  have hMI : M ⊆ P ∩ H := fun _ hz => mem_inter.mpr ⟨hMP hz,(filter_subset _ _) hz⟩
  have hIso (x : Fin 67) (hx : x ∈ M) := (h.1 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).1
  obtain ⟨m,e,hMon,hBound,hImg,hAdj,hO,_,_,hPre,hZ⟩ := sorted_marked_incidence_cut hw hIn hPI hMI hIso ho hB
  obtain ⟨k,hWord⟩ := core_words_cover hr hr5 b.property
  refine ⟨k,b.val,m,e,hWord,hMon,hBound,hImg,hAdj,?_,?_,hPre,hZ⟩
  · intro i
    rw [hO]
    exact hTall P hPH hPI hPC (o i) (ho ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  intro i hMark
  have hoMem : o i ∈ H \ P := ho ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  rw [hO] at hMark
  exact (mem_sdiff.mp hoMem).2 (hMP hMark)

theorem wide_tall_cut_requires_floor_survivor {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (h : AfterIsolation.Conclusion G H) (hI : G.IsIndepSet I)
    {r w q : Nat} (hr : 2 ≤ r) (hr4 : r ≤ 4) (hw : r+w=13) (hW : w ≤ (I ∩ H).card)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = q) (hq : q < w)
    (hAll : ∀ P : Finset (Fin 67), P ⊆ H → G.IsIndepSet P → P.card = w →
      ∀ x ∈ H \ P, 7 ≤ bareContacts G H x) :
    ∃ (k : Fin (coreWords r).size) (rows : List Nat),
      let core := row (coreWords r) k
      WideMarkedRows q r core rows ∧ wideTall r core (packMasks rows) = true ∧ ∀ tr,
        positiveFloorTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) tr = false := by
  obtain ⟨k,B,m,e,hCore,hMon,hb,hImg,hAdj,hCols,hOut,hPre,hZero⟩ :=
    wide_marked_tall_incidence_cut hH h hI hr (by omega) hw hW (hm.symm ▸ hq.le) hAll
  rw [hm] at hPre hZero
  let core := row (coreWords r) k
  let rs := List.ofFn m
  have hTri : AtlasTriangleFree (indexedCut hw B m) := fun i j l hij hjl hli =>
    ((hAdj i j).mp hij).2 ⟨e l,((hAdj l i).mp hli).1,((hAdj j l).mp hjl).1.symm⟩
  have hSmall (j : Fin w) : m j < 32 := (hb j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 5))
  have hA : RowsFor (fun i => row (packedCutRows r core (packMasks rs)) i) (indexedCut hw B m) := by
    apply cutWords_correct
    · intro i j
      rw [unpackMasks,row_ofFn _ i]
      exact hCore i j
    · intro j
      rw [show 13-r=w by omega,unpackMasks,row_ofFn _ j]
      exact packed_ofFn_row m hSmall j
  have hFour (j : Fin w) : contacts (indexedCut hw B m) univ (insideLabel hw j) ≤ 4 := by
    rw [← indexed_cut_row_pop13 hw B m hb j]
    have hTab : ∀ v : Fin 16, pop13 v ≤ 4 := by decide +kernel
    exact hTab ⟨m j,(hb j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hr4)⟩
  refine ⟨k,rs,⟨by simp [rs]; omega,List.pairwise_ofFn.mpr (fun _ _ hij => hMon hij.le),?_,?_⟩,?_,?_⟩
  · intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨hb j,actual_cut_row_maskAllowed hw B m hb hTri hCore hFour j⟩
  · change q ≤ (List.ofFn m).count 0
    rw [List.count_eq_countP]
    change q ≤ (List.ofFn m).countP (fun v => v == 0)
    rw [MaximumCutTerra.row_flag_count_eq_card]
    have hsub : Iio (⟨q,hq⟩ : Fin w) ⊆ univ.filter (fun j : Fin w => (m j == 0) = true) := by
      intro j hj
      have hLess : j < (⟨q,hq⟩ : Fin w) := mem_Iio.mp hj
      exact mem_filter.mpr ⟨mem_univ _,beq_iff_eq.mpr (hZero j (show j.val < q from hLess))⟩
    simpa only [Fin.card_Iio] using card_le_card hsub
  · apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    let v := cutIndex hw (.inl j)
    have ht : v.val = j.val := rfl
    rw [← ht,pop13_correct,bitCount_degree hA v]
    change 7 ≤ (univ.filter ((indexedCut hw B m).Adj v)).card
    rw [RankTenJoint.labeled_contacts hAdj univ v,hImg]
    exact hCols j
  · exact positive_floor_trace_sound ctx hH ha hHigh h hImg hAdj hA (mark_word_from_cut_prefix hw hq.le hOut hPre)


#print axioms wide_marked_tall_incidence_cut
#print axioms wide_tall_cut_requires_floor_survivor
end Erdos151.Order67.RankTwelveSupport
