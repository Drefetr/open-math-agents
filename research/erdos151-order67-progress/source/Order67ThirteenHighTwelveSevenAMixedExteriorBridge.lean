import Order67ThirteenHighTwelveSevenAMixedEncoding
import Order67ThirteenHighTwelveSevenAExteriorPressure

/-! Actual rank-twelve probes give the labelled exterior conditions. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem seven_a_mixed_exterior_candidate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {t : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA7 : (H.filter (fun v => spokes G H v = 7)).card = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    let D := H \ A
    ∀ (e : Fin 6 ≃ D),
      (∀ i : Fin 6, sevenAMixedWeight t i = 7 - spokes G H (e i).val) →
      ∃ g : Fin 32768, sevenAMixedCandidate t g := by
  intro A D e hWeight
  let f : Fin 6 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf (i : Fin 6) : f i ∈ D := (e i).property
  have hMapD : univ.map f = D := by
    ext v
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hf i, fun hv => ⟨e.symm ⟨v,hv⟩, by
      change (e (e.symm ⟨v,hv⟩)).val = v
      rw [e.apply_symm_apply]⟩⟩
  obtain ⟨g, hg⟩ := seven_a_mixed_graph_code (fun u v => Bare G (f u) (f v))
    (fun _ _ h => flipBare h) (fun _ h => h.1.ne rfl)
  have hDeg (U : Finset (Fin 6)) (i : Fin 6) :
      sevenAMixedDegree g U i = bareContacts G (U.map f) (f i) := by
    unfold sevenAMixedDegree bareContacts
    rw [filter_map, card_map]
    congr 1
    ext j
    simp only [mem_filter, Function.comp_apply, hg]
  have hCut (v : Fin 67) (hv : v ∈ H) :
      bareContacts G H v = 2 + (7 - spokes G H v) := by
    have h := all_nine_bare_degree_cut hB hv
    have hh := hSp v hv
    omega
  have hW (i : Fin 6) : sevenAMixedWeight t i = 7 - spokes G H (f i) := hWeight i
  have hProbe (a : Fin 67) (ha : a ∈ A) :
      ∃ m : Fin 64, sevenAMixedSupport t g (sevenAMixedMask m) ∧
        ∀ i : Fin 6, Bare G a (f i) → i ∈ sevenAMixedMask m := by
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, hSH, hI, hS6, _, hKeep, _, hCols⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    let U := univ.filter (fun i : Fin 6 => f i ∈ S)
    have hU : U.map f = S ∩ D := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
        exact mem_inter.mpr ⟨(mem_filter.mp hi).2, hf i⟩
      · intro hv
        obtain ⟨hvS, hvD⟩ := mem_inter.mp hv
        let i := e.symm ⟨v, hvD⟩
        have hi : f i = v := by
          change (e (e.symm ⟨v,hvD⟩)).val = v
          rw [e.apply_symm_apply]
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hvS⟩, hi⟩
    obtain ⟨m, hm⟩ := seven_a_mixed_mask_covers U
    refine ⟨m, ?_, ?_⟩
    · rw [hm]
      constructor
      · intro i hi j hj
        apply Bool.eq_false_iff.mpr
        intro h
        have hij := (hg i j).mp h
        exact hI (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij.1.ne hij.1
      · have hPressure := seven_a_exterior_pressure hH hSp hB hSH hI hS6 hCols
        change (∑ v ∈ S ∩ D, (7 - spokes G H v)) +
          (∑ v ∈ D \ (S ∩ D),
            ((bareContacts G (D \ (S ∩ D)) v - (7 - spokes G H v)) +
             ((7 - spokes G H v) - bareContacts G (D \ (S ∩ D)) v))) ≤ 2 at hPressure
        have he : (univ \ U).map f = D \ (S ∩ D) := by rw [Finset.map_sdiff, hMapD, hU]
        rw [← he, ← hU, sum_map, sum_map] at hPressure
        simpa only [hDeg, hW] using hPressure
    · intro i hi
      rw [hm]
      exact mem_filter.mpr ⟨mem_univ _, hKeep (mem_filter.mpr ⟨(mem_sdiff.mp (hf i)).1, hi⟩)⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro u v w
    by_contra! h
    have hb (b : Bool) (h : b ≠ false) : b = true := by cases b <;> simp_all
    have huv := (hg u v).mp (hb _ h.1)
    have huw := (hg u w).mp (hb _ h.2.1)
    have hvw := (hg v w).mp (hb _ h.2.2)
    exact huv.2 ⟨f w, huw.1.symm, hvw.1.symm⟩
  · intro v
    rw [hDeg, hMapD, hW, ← hCut _ (mem_sdiff.mp (hf v)).1]
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  · have hA : 0 < A.card := by change A.card = 7 at hA7; omega
    obtain ⟨a, ha⟩ := card_pos.mp hA
    obtain ⟨m, hm, _⟩ := hProbe a ha
    exact ⟨m, hm⟩
  · intro i hi
    have hiH : f i ∈ H := (mem_sdiff.mp (hf i)).1
    rw [hDeg, hMapD, hW, ← hCut _ hiH] at hi
    have hSub : D.filter (Bare G (f i)) ⊆ H.filter (Bare G (f i)) := filter_subset_filter _ sdiff_subset
    have hDiff : 0 < ((H.filter (Bare G (f i))) \ (D.filter (Bare G (f i)))).card := by
      rw [card_sdiff_of_subset hSub]
      change 0 < bareContacts G H (f i) - bareContacts G D (f i)
      omega
    obtain ⟨a, ha⟩ := card_pos.mp hDiff
    obtain ⟨haH, haI⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    have haA : a ∈ A := by
      by_contra hn
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨haH, hn⟩, haI⟩)
    obtain ⟨m, hm, hKeep⟩ := hProbe a haA
    exact ⟨m, hKeep i (flipBare haI), hm⟩

#print axioms seven_a_mixed_exterior_candidate
end Erdos151.Order67.RankTwelveCrossing
