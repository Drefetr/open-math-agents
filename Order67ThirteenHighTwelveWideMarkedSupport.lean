import Order67ThirteenHighTwelveMarkedFirstIncidence
import Order67ThirteenHighTwelveAfterIsolationVerified
import Order67ThirteenHighTwelveCoreWords

/-! A large independent high set gives a genuinely labelled cut with every mark in its selected side. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

theorem independent_high_subset_with_all_marks {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (h : AfterIsolation.Conclusion G H) (hI : G.IsIndepSet I) {w : Nat} (hw : w ≤ (I ∩ H).card)
    (hm : (H.filter (fun z => spokes G H z = 8)).card ≤ w) :
    ∃ P : Finset (Fin 67), P ⊆ H ∧ G.IsIndepSet P ∧ P.card = w ∧ H.filter (fun z => spokes G H z = 8) ⊆ P := by
  let M := H.filter (fun z => spokes G H z = 8)
  let A := I ∩ H
  have hM : M ⊆ H := filter_subset _ _
  have hIso (x : Fin 67) (hx : x ∈ M) := (h.1 x (hM hx) (mem_filter.mp hx).2).1
  have hPart := card_sdiff_add_card_inter A M
  have hShared : (A ∩ M).card ≤ M.card := card_le_card inter_subset_right
  change w ≤ A.card at hw
  change M.card ≤ w at hm
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (show w-M.card ≤ (A \ M).card by omega)
  have hDis : Disjoint R M := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hR hz)).2
  have hRH : R ⊆ H := fun _ hz => (mem_inter.mp (mem_sdiff.mp (hR hz)).1).2
  have hRI : R ⊆ I := fun _ hz => (mem_inter.mp (mem_sdiff.mp (hR hz)).1).1
  refine ⟨R ∪ M,union_subset hRH hM,?_,?_,subset_union_right⟩
  · intro a ha b hb hne hadj
    rcases mem_union.mp ha with haR | haM
    · rcases mem_union.mp hb with hbR | hbM
      · exact hI (hRI haR) (hRI hbR) hne hadj
      · exact hIso b hbM a (hRH haR) hadj.symm
    · exact hIso a haM b (union_subset hRH hM hb) hadj
  · rw [card_union_of_disjoint hDis,hr]
    omega

theorem wide_marked_incidence_cut {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hH : H.card = 13) (h : AfterIsolation.Conclusion G H) (hI : G.IsIndepSet I)
    {r w : Nat} (hr : 2 ≤ r) (hr5 : r ≤ 5) (hw : r+w=13) (hW : w ≤ (I ∩ H).card)
    (hM : (H.filter (fun z => spokes G H z = 8)).card ≤ w) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∃ (k : Fin (coreWords r).size) (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (e : Fin 13 ↪ Fin 67),
      (∀ i j : Fin r, (packedMask (row (coreWords r) k) i.val).testBit j.val = true ↔ B.Adj i j) ∧
      Monotone m ∧ (∀ j, m j < 2^r) ∧ univ.map e = H ∧
      (∀ i j, (indexedCut hw B m).Adj i j ↔ Bare G (e i) (e j)) ∧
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
  refine ⟨k,b.val,m,e,hWord,hMon,hBound,hImg,hAdj,?_,hPre,hZ⟩
  intro i hMark
  have hoMem : o i ∈ H \ P := ho ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  rw [hO] at hMark
  exact (mem_sdiff.mp hoMem).2 (hMP hMark)

#print axioms independent_high_subset_with_all_marks
#print axioms wide_marked_incidence_cut
end Erdos151.Order67.RankTwelveSupport
