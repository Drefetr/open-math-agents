import Order67ThirteenHighTwelveGradeElevenTrace

/-! An extra allowance on a low-grade high preserves upper bounds on every actual grade. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem positive_bare_window_mono_marks {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {cap : Fin 13 → Nat} {M N : Finset (Fin 13)} (hSub : M ⊆ N) {i : Fin 13} {b : Nat}
    (h : PositiveBareWindow F cap M i b) : PositiveBareWindow F cap N i b := by
  obtain ⟨S,n,hi,ho,h9,h12,hb,hs,hc,hw,hq,hr,hl⟩ := h
  have hh : (S ∩ M).card ≤ (S ∩ N).card :=
    card_le_card (fun j hj => mem_inter.mpr ⟨(mem_inter.mp hj).1,hSub (mem_inter.mp hj).2⟩)
  exact ⟨S,n,hi,ho,h9,h12,hb,hs,hc,hw,hq,hr,hl.trans (Nat.add_le_add_left hh _)⟩

theorem positive_relaxed_caps_enclose_original {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (h : AfterIsolation.Conclusion G H)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {a : Array Nat} (hRows : RowsFor (fun i => row a i) F)
    {N : Finset (Fin 13)} (hSub : selectedLabels e (H.filter (fun z => spokes G H z = 8)) ⊆ N)
    (hCap : ∀ i ∈ N, bareDegree G (e i) ≤ 8) (trace : List (Fin 13)) :
    ∀ i : Fin 13, bareDegree G (e i) ≤ row
      (capsAfter (fun a c => positiveFastRootWindow a c (setWord N)) a trace (positiveElevenCaps a (setWord N))) i := by
  let M := selectedLabels e (H.filter (fun z => spokes G H z = 8))
  have hInit (i : Fin 13) : bareDegree G (e i) ≤ row (positiveElevenCaps a (setWord N)) i := by
    obtain ⟨_,ht⟩ := positive_eleven_caps_enclose_original ctx hH ha hHigh h hImage hAdj hRows
      (marks := setWord M) rfl [] i
    change bareDegree G (e i) ≤ row (positiveElevenCaps a (setWord M)) i at ht
    rw [positiveElevenCaps,row_ofFn] at ht ⊢
    by_cases hi : i ∈ N
    · simp only [(setWord_test N i).mpr hi,ite_true]
      exact hCap i hi
    · have hm : i ∉ M := fun hv => hi (hSub hv)
      simpa only [Bool.eq_false_iff.mpr (mt (setWord_test N i).mp hi),
        Bool.eq_false_iff.mpr (mt (setWord_test M i).mp hm),Bool.false_eq_true,ite_false] using ht
  exact positive_caps_after_sound (M := N) hRows (fun _ x b hp => positive_fast_of_word _ x b hp)
    (fun _ hc i hb => positive_bare_window_mono_marks hSub (positive_bare_window_of_original ctx hH ha
      (fun z hz => (by decide : 5 ≤ 6).trans (hHigh z hz)) hImage hAdj hc i hb)) trace _ hInit

#print axioms positive_bare_window_mono_marks
#print axioms positive_relaxed_caps_enclose_original
end Erdos151.Order67.RankTwelveSupport
