import Order67ThirteenHighTwelveThreeMarksUniversalFifteenLowReservoir
import Order67ThirteenHighTwelveEightHighDisjointSafeLowBound

/-! Compatible omitted highs force bare contacts between every pair of private triples. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem compatible_private_triples_bare_cross
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (S : Finset (Fin 67)) (hSsub : S ⊆ H) (hSind : G.IsIndepSet S) (hScard : S.card = 8)
    (hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S)
    {x y : Fin 67} (hx : x ∈ H \ S) (hy : y ∈ H \ S) (hxy : x ≠ y)
    (A B : Finset (Fin 67)) (hA : A ⊆ highBarePrivateFiber G H x)
    (hB : B ⊆ highBarePrivateFiber G H y) (hAcard : A.card = 3) (hBcard : B.card = 3) :
    ∃ a ∈ A, ∃ b ∈ B, Bare G a b := by
  let D := (lows H).filter fun l => bareContacts G S l = 0
  have hOrd := (three_marks_universal_fifteen_low_reservoir ctx hH hAlpha hP h hm hRows S hSsub hScard hMarks).2
  have hSub (z : Fin 67) (hz : z ∈ H \ S) : highBarePrivateFiber G H z ⊆ D := by
    intro l hl
    obtain ⟨hlLow,hzBare,hUnique⟩ := mem_filter.mp hl
    have hZero : bareContacts G S l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hkS := (mem_filter.mp hk).1
      have hlk := (mem_filter.mp hk).2
      have hkz : k = z := hUnique k (hSsub hkS) (flipBare hlk)
      exact (mem_sdiff.mp hz).2 (hkz ▸ hkS)
    exact mem_filter.mpr ⟨hlLow,hZero⟩
  have hAD : A ⊆ D := hA.trans (hSub x hx)
  have hBD : B ⊆ D := hB.trans (hSub y hy)
  have hAind : G.IsIndepSet A := by
    intro a ha b hb hab hadj
    have haP := hA ha
    have hbP := hA hb
    have haL := (mem_filter.mp haP).1
    have hbL := (mem_filter.mp hbP).1
    have haX := (mem_filter.mp haP).2.1
    have hbX := (mem_filter.mp hbP).2.1
    exact (bareNeighbors_independent G (lows H) x) (mem_filter.mpr ⟨haL,haX⟩)
      (mem_filter.mpr ⟨hbL,hbX⟩) hab hadj
  have hBind : G.IsIndepSet B := by
    intro a ha b hb hab hadj
    have haP := hB ha
    have hbP := hB hb
    have haL := (mem_filter.mp haP).1
    have hbL := (mem_filter.mp hbP).1
    have haY := (mem_filter.mp haP).2.1
    have hbY := (mem_filter.mp hbP).2.1
    exact (bareNeighbors_independent G (lows H) y) (mem_filter.mpr ⟨haL,haY⟩)
      (mem_filter.mpr ⟨hbL,hbY⟩) hab hadj
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro l hlA hlB
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp (hA hlA)
    obtain ⟨_,hyBare,_⟩ := mem_filter.mp (hB hlB)
    exact hxy (hUnique y (mem_sdiff.mp hy).1 hyBare).symm)
  by_contra hNo
  have hCross (a : Fin 67) (ha : a ∈ A) (b : Fin 67) (hb : b ∈ B) : ¬ Bare G a b := by
    intro hab
    exact hNo ⟨a,ha,b,hb,hab⟩
  have hSafe : Safe G (A ∪ B) := by
    constructor
    · intro a ha b hb c hc hTri
      obtain ⟨hab,hac,hbc⟩ := hTri
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB <;>
        rcases mem_union.mp hc with hcA | hcB
      · exact hAind haA hbA hab.ne hab
      · exact hAind haA hbA hab.ne hab
      · exact hAind haA hcA hac.ne hac
      · exact hBind hbB hcB hbc.ne hbc
      · exact hAind hbA hcA hbc.ne hbc
      · exact hBind haB hcB hac.ne hac
      · exact hBind haB hbB hab.ne hab
      · exact hBind haB hbB hab.ne hab
    · intro a ha b hb hab
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
      · exact hAind haA hbA hab.1.ne hab.1
      · exact hCross a haA b hbB hab
      · exact hCross b hbA a haB (flipBare hab)
      · exact hBind haB hbB hab.1.ne hab.1
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (fun z hzS hzD =>
    (mem_sdiff.mp ((mem_filter.mp hzD).1)).2 (hSsub hzS))
  have hBound := eight_independent_highs_disjoint_safe_low_bound ctx.no14 S D (A ∪ B)
    hSind hScard hDis (union_subset hAD hBD) hSafe (fun s hs l hl => hOrd l hl s hs)
  rw [card_union_of_disjoint hAB,hAcard,hBcard] at hBound
  omega

#print axioms compatible_private_triples_bare_cross
end Erdos151.Order67.AfterIsolation
