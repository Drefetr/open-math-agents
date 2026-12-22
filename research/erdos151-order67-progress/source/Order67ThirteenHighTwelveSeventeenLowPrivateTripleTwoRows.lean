import Order67ThirteenHighTwelveIndependentFourTripleBareHits
import Order67ThirteenHighTwelveThreeMarksRegularSeventeenLowEnvelope

/-! Actual private triples meet two realized root rows at a common vertex. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}

theorem private_triple_meets_two_realized_rows
    (hSsub : S ⊆ H)
    (hSafe : ∀ V ⊆ (lows H).filter (fun l => bareContacts G S l = 0), Safe G V → V.card ≤ 5)
    {x z y : Fin 67} (hxH : x ∈ H) (hzH : z ∈ H) (hy : y ∈ H \ S)
    (hxy : x ≠ y) (hzy : z ≠ y)
    (hx4 : (((lows H).filter fun l => bareContacts G S l = 0).filter (Bare G x)).card = 4)
    (hz4 : (((lows H).filter fun l => bareContacts G S l = 0).filter (Bare G z)).card = 4)
    (A : Finset (Fin 67)) (hA : A ⊆ highBarePrivateFiber G H y) (hA3 : A.card = 3) :
    ∃ a ∈ A, a ∈ ((lows H).filter fun l => bareContacts G S l = 0).filter (Bare G y) ∧
      ∃ b ∈ ((lows H).filter fun l => bareContacts G S l = 0).filter (Bare G x),
      ∃ c ∈ ((lows H).filter fun l => bareContacts G S l = 0).filter (Bare G z), Bare G a b ∧ Bare G a c := by
  let D := (lows H).filter fun l => bareContacts G S l = 0
  let T := D.filter (Bare G x)
  let R := D.filter (Bare G z)
  have hAsub : A ⊆ D := by
    intro a ha
    obtain ⟨haLow,haBare,hUnique⟩ := mem_filter.mp (hA ha)
    have hZero : bareContacts G S a = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hqS := (mem_filter.mp hq).1
      have hqBare := (mem_filter.mp hq).2
      have hqy := hUnique q (hSsub hqS) (flipBare hqBare)
      exact (mem_sdiff.mp hy).2 (hqy ▸ hqS)
    exact mem_filter.mpr ⟨haLow,hZero⟩
  have hAind : G.IsIndepSet A := by
    intro a ha b hb hab hadj
    have haP := mem_filter.mp (hA ha)
    have hbP := mem_filter.mp (hA hb)
    exact (bareNeighbors_independent G (lows H) y)
      (mem_filter.mpr ⟨haP.1,haP.2.1⟩) (mem_filter.mpr ⟨hbP.1,hbP.2.1⟩) hab hadj
  have hAT : Disjoint A T := Finset.disjoint_left.mpr (by
    intro a ha hat
    have hUnique := (mem_filter.mp (hA ha)).2.2
    exact hxy (hUnique x hxH (mem_filter.mp hat).2))
  have hAR : Disjoint A R := Finset.disjoint_left.mpr (by
    intro a ha har
    have hUnique := (mem_filter.mp (hA ha)).2.2
    exact hzy (hUnique z hzH (mem_filter.mp har).2))
  have hTind : G.IsIndepSet T := bareNeighbors_independent G D x
  have hRind : G.IsIndepSet R := bareNeighbors_independent G D z
  obtain ⟨a,ha,haT,haR⟩ := triple_hits_two_independent_four_rows hSafe
    (filter_subset _ _) hTind hx4 (filter_subset _ _) hRind hz4 hAsub hAind hA3 hAT hAR
  obtain ⟨b,hb⟩ := card_pos.mp haT
  obtain ⟨c,hc⟩ := card_pos.mp haR
  exact ⟨a,ha,mem_filter.mpr ⟨hAsub ha,(mem_filter.mp (hA ha)).2.1⟩,
    b,(mem_filter.mp hb).1,c,(mem_filter.mp hc).1,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩

theorem three_marks_seventeen_low_private_triple_two_rows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ S X D : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S ∧ X ⊆ H \ S ∧ X.card = 3 ∧
      (∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S) ∧
      D = (lows H).filter (fun l => bareContacts G S l = 0) ∧ 17 ≤ D.card ∧
      (∀ l ∈ D, ∀ y ∈ S, ¬ G.Adj y l) ∧
      (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧
      (∀ T ⊆ D, Safe G T → T.card ≤ 5) ∧
      ∀ x ∈ X, ∀ z ∈ X, x ≠ z → ∀ y ∈ H \ S, x ≠ y → z ≠ y →
        3 ≤ (highBarePrivateFiber G H y).card ∧
        ∀ A ⊆ highBarePrivateFiber G H y, A.card = 3 →
          ∃ a ∈ A, a ∈ D.filter (Bare G y) ∧ ∃ b ∈ D.filter (Bare G x),
            ∃ c ∈ D.filter (Bare G z), Bare G a b ∧ Bare G a c := by
  obtain ⟨S,X,D,hSsub,hSind,hS8,hMarks,hXsub,hX3,hRoot,hDef,hD17,hOrd,hAlphaD,hSafe⟩ :=
    three_marks_regular_seventeen_low_envelope ctx hH hAlpha hP h hm hRows
  subst D
  refine ⟨S,X,_,hSsub,hSind,hS8,hMarks,hXsub,hX3,hRoot,rfl,hD17,hOrd,hAlphaD,hSafe,?_⟩
  intro x hx z hz hxz y hyHS hxy hzy
  have hyH := (mem_sdiff.mp hyHS).1
  have hy8 : spokes G H y ≠ 8 := fun hh => (mem_sdiff.mp hyHS).2 (hMarks (mem_filter.mpr ⟨hyH,hh⟩))
  have hSize := regular_root_three_private_lows ctx hH hAlpha h hm hRows hyH hy8
  refine ⟨hSize,?_⟩
  intro A hA hA3
  have hCard (p : Fin 67) (hp : p ∈ X) :
      (((lows H).filter fun l => bareContacts G S l = 0).filter (Bare G p)).card = 4 := by
    obtain ⟨e,_,hn,hw,hk,hr,hCharge,heq⟩ := hRoot p hp
    have hh := (regular_root_four_row_given_support ctx hH hAlpha hP h hm hRows e hn hw hk hr hCharge).1
    simpa only [heq] using hh
  have hxH := (mem_sdiff.mp (hXsub hx)).1
  have hzH := (mem_sdiff.mp (hXsub hz)).1
  exact private_triple_meets_two_realized_rows hSsub hSafe hxH hzH hyHS hxy hzy (hCard x hx) (hCard z hz) A hA hA3

#print axioms private_triple_meets_two_realized_rows
#print axioms three_marks_seventeen_low_private_triple_two_rows
end Erdos151.Order67.AfterIsolation
