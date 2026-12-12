import Order67ThirteenHighTwelveCompatiblePrivateTriplesBareCross
import Order67ThirteenHighTwelveTwoIndependentTriplesMatching

/-! Ten disjoint private triples satisfy every compatible-support cross demand simultaneously. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem ten_private_triples_simultaneous
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    let U := H \ H.filter (fun z => spokes G H z = 8)
    ∃ F : Fin 67 → Finset (Fin 67),
      (∀ x ∈ U, F x ⊆ highBarePrivateFiber G H x ∧ (F x).card = 3) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (F x) (F y)) ∧
      (U.biUnion F).card = 30 ∧
      ∀ S : Finset (Fin 67), S ⊆ H → G.IsIndepSet S → S.card = 8 →
        H.filter (fun z => spokes G H z = 8) ⊆ S →
        ∀ x ∈ U \ S, ∀ y ∈ U \ S, x ≠ y →
          (∃ a ∈ F x, ∃ b ∈ F y, Bare G a b) ∧
          (∃ a ∈ F x, ∃ b ∈ F y, ∃ a' ∈ F x, ∃ b' ∈ F y,
            a ≠ a' ∧ b ≠ b' ∧ G.Adj a b ∧ G.Adj a' b') := by
  let M := H.filter fun z => spokes G H z = 8
  let U := H \ M
  have hU : U.card = 10 := by
    change (H \ M).card = 10
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hm]
  have hAvailable (x : Fin 67) (hx : x ∈ U) :
      ∃ A : Finset (Fin 67), A ⊆ highBarePrivateFiber G H x ∧ A.card = 3 := by
    have hxH := (mem_sdiff.mp hx).1
    have hxM := (mem_sdiff.mp hx).2
    have hx8 : spokes G H x ≠ 8 := fun hh => hxM (mem_filter.mpr ⟨hxH,hh⟩)
    exact exists_subset_card_eq (regular_root_three_private_lows ctx hH hAlpha h hm hRows hxH hx8)
  let F (x : Fin 67) : Finset (Fin 67) := if hx : x ∈ U then Classical.choose (hAvailable x hx) else ∅
  have hF (x : Fin 67) (hx : x ∈ U) : F x ⊆ highBarePrivateFiber G H x ∧ (F x).card = 3 := by
    simp only [F,dif_pos hx]
    exact Classical.choose_spec (hAvailable x hx)
  have hFdis : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (F x) (F y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp ((hF x hx).1 hlx)
    obtain ⟨_,hyBare,_⟩ := mem_filter.mp ((hF y hy).1 hly)
    exact hxy (hUnique y (mem_sdiff.mp hy).1 hyBare).symm
  have hPcard : (U.biUnion F).card = 30 := by
    rw [card_biUnion hFdis]
    calc
      _ = ∑ _x ∈ U, (3 : Nat) := sum_congr rfl (fun x hx => (hF x hx).2)
      _ = 30 := by simp [hU]
  refine ⟨F,hF,hFdis,hPcard,?_⟩
  intro S hSsub hSind hScard hMarks
  let D := (lows H).filter fun l => bareContacts G S l = 0
  have hOrd := (three_marks_universal_fifteen_low_reservoir ctx hH hAlpha hP h hm hRows S hSsub hScard hMarks).2
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (fun z hzS hzD =>
    (mem_sdiff.mp ((mem_filter.mp hzD).1)).2 (hSsub hzS))
  have hAlphaD (T : Finset (Fin 67)) (hT : T ⊆ D) (hTind : G.IsIndepSet T) : T.card ≤ 4 := by
    have hDisT : Disjoint S T := Finset.disjoint_left.mpr (fun z hzS hzT =>
      (Finset.disjoint_left.mp hDis hzS) (hT hzT))
    have hUnion : G.IsIndepSet ((S ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hAdj
      rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
      · exact hSind haS hbS hab hAdj
      · exact hOrd b (hT hbT) a haS hAdj
      · exact hOrd a (hT haT) b hbS hAdj.symm
      · exact hTind haT hbT hab hAdj
    have hh := hUnion.card_le_indepNum
    rw [card_union_of_disjoint hDisT,hScard,hAlpha] at hh
    omega
  intro x hx y hy hxy
  have hxU := (mem_sdiff.mp hx).1
  have hyU := (mem_sdiff.mp hy).1
  have hxR : x ∈ H \ S := mem_sdiff.mpr ⟨(mem_sdiff.mp hxU).1,(mem_sdiff.mp hx).2⟩
  have hyR : y ∈ H \ S := mem_sdiff.mpr ⟨(mem_sdiff.mp hyU).1,(mem_sdiff.mp hy).2⟩
  have hxF := hF x hxU
  have hyF := hF y hyU
  have hBare := compatible_private_triples_bare_cross ctx hH hAlpha hP h hm hRows S hSsub hSind hScard
    hMarks hxR hyR hxy (F x) (F y) hxF.1 hyF.1 hxF.2 hyF.2
  have hSub (z : Fin 67) (hz : z ∈ H \ S) : highBarePrivateFiber G H z ⊆ D := by
    intro l hl
    obtain ⟨hlLow,_,hUnique⟩ := mem_filter.mp hl
    have hZero : bareContacts G S l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hkS := (mem_filter.mp hk).1
      have hlk := (mem_filter.mp hk).2
      have hkz : k = z := hUnique k (hSsub hkS) (flipBare hlk)
      exact (mem_sdiff.mp hz).2 (hkz ▸ hkS)
    exact mem_filter.mpr ⟨hlLow,hZero⟩
  have hFind (z : Fin 67) (hz : z ∈ U) : G.IsIndepSet (F z) := by
    intro a ha b hb hab hadj
    have haP := (hF z hz).1 ha
    have hbP := (hF z hz).1 hb
    exact (bareNeighbors_independent G (lows H) z)
      (mem_filter.mpr ⟨(mem_filter.mp haP).1,(mem_filter.mp haP).2.1⟩)
      (mem_filter.mpr ⟨(mem_filter.mp hbP).1,(mem_filter.mp hbP).2.1⟩) hab hadj
  have hMatching := two_independent_triples_matching_of_alpha_four D (F x) (F y)
    (hxF.1.trans (hSub x hxR)) (hyF.1.trans (hSub y hyR)) (hFdis x hxU y hyU hxy)
    (hFind x hxU) (hFind y hyU) hxF.2 hyF.2 hAlphaD
  exact ⟨hBare,hMatching⟩

#print axioms ten_private_triples_simultaneous
end Erdos151.Order67.AfterIsolation
