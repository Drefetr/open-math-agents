import Order67ThirteenHighTwelveEightTenEightCrossingLows
import Order67ThirteenHighThirteenQEmpty

/-! Low contacts between disjoint bare four-cycles must respect both bipartitions. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (exclusiveLows)

structure BareFourCycle (G : SimpleGraph (Fin 67)) (A B : Finset (Fin 67)) : Prop where
  left_card : A.card = 2
  right_card : B.card = 2
  disjoint : Disjoint A B
  cross : ∀ a ∈ A, ∀ b ∈ B, Bare G a b

namespace BareFourCycle

variable {G : SimpleGraph (Fin 67)} {A B : Finset (Fin 67)}

theorem card_four (h : BareFourCycle G A B) : (A ∪ B).card = 4 := by
  rw [card_union_of_disjoint h.disjoint,h.left_card,h.right_card]

open Classical in
theorem contacts_subset_left (h : BareFourCycle G A B) {l x : Fin 67}
    (hx : x ∈ A) (hlx : Bare G l x) : (A ∪ B).filter (Bare G l) ⊆ A := by
  intro y hy
  obtain ⟨hy,hly⟩ := mem_filter.mp hy
  rcases mem_union.mp hy with hy | hy
  · exact hy
  · exact (hlx.2 ⟨y,hly.1.symm,(h.cross x hx y hy).1.symm⟩).elim

theorem contacts_le_two (h : BareFourCycle G A B) (l : Fin 67) :
    bareContacts G (A ∪ B) l ≤ 2 := by
  classical
  by_cases hA : ∃ x ∈ A, Bare G l x
  · obtain ⟨x,hx,hxl⟩ := hA
    exact (card_le_card (h.contacts_subset_left hx hxl)).trans h.left_card.le
  · have hSub : (A ∪ B).filter (Bare G l) ⊆ B := by
      intro y hy
      obtain ⟨hy,hly⟩ := mem_filter.mp hy
      exact (mem_union.mp hy).resolve_left (fun h => hA ⟨y,h,hly⟩)
    exact (card_le_card hSub).trans h.right_card.le

theorem hits_left_of_four {C D : Finset (Fin 67)}
    (h : BareFourCycle G A B) (hOther : BareFourCycle G C D)
    (hDisj : Disjoint (A ∪ B) (C ∪ D)) {l x : Fin 67}
    (hFour : bareContacts G ((A ∪ B) ∪ (C ∪ D)) l = 4)
    (hx : x ∈ A) (hlx : Bare G l x) : ∀ y ∈ A, Bare G l y := by
  classical
  rw [ThirteenHighThirteen.bareContacts_union_disjoint hDisj] at hFour
  have hCap := hOther.contacts_le_two l
  have hEq : (A ∪ B).filter (Bare G l) = A := by
    apply eq_of_subset_of_card_le (h.contacts_subset_left hx hlx)
    rw [h.left_card]
    change 2 ≤ bareContacts G (A ∪ B) l
    omega
  intro y hy
  exact (mem_filter.mp (hEq.symm ▸ hy)).2

end BareFourCycle

open Classical in
theorem rank_twelve_eight_ten_two_pair_cycles_impossible
    {G : SimpleGraph (Fin 67)} {H A B C D E F : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H)
    (hu : u ∈ A) (hv : v ∈ C)
    (hU : spokes G H u = 8) (hV : spokes G H v = 8)
    (huEx : 6 ≤ (exclusiveLows G H u).card) (hvEx : 6 ≤ (exclusiveLows G H v).card)
    (hAB : BareFourCycle G A B) (hCD : BareFourCycle G C D) (hEF : BareFourCycle G E F)
    (hAH : A ∪ B ⊆ H) (hCH : C ∪ D ⊆ H) (hEH : E ∪ F ⊆ H)
    (hAC : Disjoint (A ∪ B) (C ∪ D))
    (hAE : Disjoint (A ∪ B) (E ∪ F)) (hCE : Disjoint (C ∪ D) (E ∪ F))
    (hUCross : ∀ x ∈ (C ∪ D) ∪ (E ∪ F), ∃ l ∈ bareRow G u \ H, Bare G x l)
    (hVCross : ∀ x ∈ (A ∪ B) ∪ (E ∪ F), ∃ l ∈ bareRow G v \ H, Bare G x l) : False := by
  have huA : u ∈ A ∪ B := mem_union_left _ hu
  have hvC : v ∈ C ∪ D := mem_union_left _ hv
  have hvW : v ∉ (A ∪ B) ∪ (E ∪ F) :=
    fun h => (mem_union.mp h).elim (fun h => Finset.disjoint_left.mp hAC h hvC)
      (fun h => Finset.disjoint_left.mp hCE hvC h)
  have huW : u ∉ (C ∪ D) ∪ (E ∪ F) :=
    fun h => (mem_union.mp h).elim (Finset.disjoint_left.mp hAC huA)
      (Finset.disjoint_left.mp hAE huA)
  have hV8 : ((A ∪ B) ∪ (E ∪ F)).card = 8 := by
    rw [card_union_of_disjoint hAE,hAB.card_four,hEF.card_four]
  have hU8 : ((C ∪ D) ∪ (E ∪ F)).card = 8 := by
    rw [card_union_of_disjoint hCE,hCD.card_four,hEF.card_four]
  obtain ⟨l,hlU,hvl⟩ := hUCross v (mem_union_left _ hvC)
  have hlV : l ∈ bareRow G v \ H := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hvl⟩,(mem_sdiff.mp hlU).2⟩
  have hul := (mem_filter.mp (mem_sdiff.mp hlU).1).2
  have hLC := rank_twelve_eight_ten_eight_crossing_lows ctx hU huEx (union_subset hCH hEH) huW hU8
    hUCross l hlU ⟨v,mem_union_left _ hvC,hvl⟩
  have hLA := rank_twelve_eight_ten_eight_crossing_lows ctx hV hvEx (union_subset hAH hEH) hvW hV8
    hVCross l hlV ⟨u,mem_union_left _ huA,hul⟩
  obtain ⟨w,hw,hwu⟩ := exists_mem_ne (by rw [hAB.left_card]; decide : 1 < A.card) u
  have hwl := flipBare (hAB.hits_left_of_four hEF hAE hLA.1 hu (flipBare hul) w hw)
  have hwA : w ∈ A ∪ B := mem_union_left _ hw
  have hwW : w ∉ (C ∪ D) ∪ (E ∪ F) :=
    fun h => (mem_union.mp h).elim (Finset.disjoint_left.mp hAC hwA)
      (Finset.disjoint_left.mp hAE hwA)
  exact hLC.2 w (hAH hwA) hwu hwW hwl

#print axioms rank_twelve_eight_ten_two_pair_cycles_impossible
end Erdos151.Order67.RankTwelveCrossing
