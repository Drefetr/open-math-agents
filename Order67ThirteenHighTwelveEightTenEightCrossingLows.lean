import Order67ThirteenHighTwelveEightSpokesCrossing
import Order67ThirteenHighTwelveEightTenIsolateTerminal

/-! Eight pure high crossings exhaust the two nonexclusive low rows of an isolate. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_eight_crossing_lows_nonexclusive
    {G : SimpleGraph (Fin 67)} {H W : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hv8 : spokes G H v = 8)
    (hExclusive : 6 ≤ (exclusiveLows G H v).card)
    (hWH : W ⊆ H) (hvW : v ∉ W) (hW8 : W.card = 8)
    (hCross : ∀ x ∈ W, ∃ l ∈ bareRow G v \ H, Bare G x l) :
    ∀ l ∈ bareRow G v \ H, l ∉ exclusiveLows G H v →
      bareContacts G W l = 4 ∧ ∀ x ∈ H, x ≠ v → x ∉ W → ¬ Bare G x l := by
  let C := bareRow G v \ H
  let E := exclusiveLows G H v
  let B := C \ E
  let N (l : Fin 67) := W.filter (Bare G l)
  have hC : C.card = 8 := by
    have hEq : C = (lows H).filter (Bare G v) := by ext x; simp [C,bareRow,lows,and_comm]
    rw [hEq]
    exact hv8
  have hE : E ⊆ C := by
    intro l hl
    obtain ⟨hlL,hvl,_⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvl⟩,(mem_sdiff.mp hlL).2⟩
  have hB : B.card ≤ 2 := by
    change (C \ E).card ≤ _
    rw [card_sdiff_of_subset hE,hC]
    change 6 ≤ E.card at hExclusive
    omega
  have hN (l : Fin 67) (hl : l ∈ C) : (N l).card ≤ 4 := by
    have hvBare := flipBare (mem_filter.mp (mem_sdiff.mp hl).1).2
    have hSub : insert v (N l) ⊆ univ.filter (Bare G l) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,hvBare⟩) (fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
    have hvN : v ∉ N l := fun h => hvW (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hvN] at h
    change _ ≤ bareDegree G l at h
    have hb := ctx.lowGrade l (mem_sdiff.mp hl).2
    omega
  have hNB (x l : Fin 67) (hx : x ∈ W) (hl : l ∈ C) (hxl : Bare G x l) : l ∈ B := by
    refine mem_sdiff.mpr ⟨hl,?_⟩
    intro he
    exact hvW (((mem_filter.mp he).2.2 x (hWH hx) hxl) ▸ hx)
  have hCover : W ⊆ B.biUnion N := by
    intro x hx
    obtain ⟨l,hl,hxl⟩ := hCross x hx
    exact mem_biUnion.mpr ⟨l,hNB x l hx hl hxl,mem_filter.mpr ⟨hx,flipBare hxl⟩⟩
  have hMass := (card_le_card hCover).trans (card_biUnion_le : (B.biUnion N).card ≤ ∑ l ∈ B, (N l).card)
  rw [hW8] at hMass
  intro l hl hlNot
  have hlB : l ∈ B := mem_sdiff.mpr ⟨hl,hlNot⟩
  have hRest := sum_le_sum (s := B.erase l) (f := fun k => (N k).card) (g := fun _ => (4 : ℕ))
    (fun k hk => hN k (mem_sdiff.mp (mem_of_mem_erase hk)).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hlB] at hRest
  have hSummed := sum_erase_add B (fun k => (N k).card) hlB
  have hLoc := hN l hl
  have h4 : (N l).card = 4 := by omega
  refine ⟨h4,?_⟩
  intro y _ hyv hyW hyl
  have hvBare := flipBare (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hyN : y ∉ N l := fun h => hyW (mem_filter.mp h).1
  have hvN : v ∉ insert y (N l) := fun h => (mem_insert.mp h).elim hyv.symm (fun h => hvW (mem_filter.mp h).1)
  have hSub : insert v (insert y (N l)) ⊆ univ.filter (Bare G l) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,hvBare⟩) (insert_subset (mem_filter.mpr ⟨mem_univ _,flipBare hyl⟩)
      (fun _ hn => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩))
  have h := card_le_card hSub
  rw [card_insert_of_notMem hvN,card_insert_of_notMem hyN,h4] at h
  change 6 ≤ bareDegree G l at h
  have hb := ctx.lowGrade l (mem_sdiff.mp hl).2
  omega

open Classical in
theorem rank_twelve_eight_ten_eight_crossing_lows
    {G : SimpleGraph (Fin 67)} {H W : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hv8 : spokes G H v = 8)
    (hExclusive : 6 ≤ (exclusiveLows G H v).card)
    (hWH : W ⊆ H) (hvW : v ∉ W) (hW8 : W.card = 8)
    (hCross : ∀ x ∈ W, ∃ l ∈ bareRow G v \ H, Bare G x l) :
    ∀ l ∈ bareRow G v \ H, (∃ x ∈ W, Bare G x l) →
      bareContacts G W l = 4 ∧ ∀ x ∈ H, x ≠ v → x ∉ W → ¬ Bare G x l := by
  intro l hl hMeet
  obtain ⟨x,hx,hxl⟩ := hMeet
  have hn : l ∉ exclusiveLows G H v := fun he => hvW (((mem_filter.mp he).2.2 x (hWH hx) hxl) ▸ hx)
  exact rank_twelve_eight_ten_eight_crossing_lows_nonexclusive ctx hv8 hExclusive hWH hvW hW8 hCross l hl hn

#print axioms rank_twelve_eight_ten_eight_crossing_lows_nonexclusive
#print axioms rank_twelve_eight_ten_eight_crossing_lows
end Erdos151.Order67
