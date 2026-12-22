import Order67ThirteenHighTwelvePhysicalMarkDrop

/-! Count the designated low-pure highs that can meet a mark only through its discarded lows. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (retained highMask)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem marked_discard_capacity {G : SimpleGraph (Fin 67)} {H J Q : Finset (Fin 67)}
    (h : AfterIsolation.Conclusion G H) {x : Fin 67} (hx : x ∈ H) (h8 : spokes G H x=8)
    (hQ : Q ⊆ H) (hPure : ∀ y ∈ Q, ∀ l ∉ H, G.Adj y l → Bare G y l)
    (hRet : ∀ l ∈ retained G H J x, Disjoint (highMask G H l) Q)
    (hOne : ∀ l ∈ lows H, Bare G x l → bareContacts G Q l ≤ 1) :
    Q.card + (retained G H J x).card ≤ 8 := by
  let A := (lows H).filter (Bare G x)
  let D := A \ J
  have hA : A.card=8 := h8
  have hR : A ∩ J = retained G H J x := by
    ext z
    simp [A,lows,retained,and_comm,and_left_comm,and_assoc]
  have hN := card_sdiff_add_card_inter A J
  rw [hR,hA] at hN
  have hMeet (y : Fin 67) (hy : y ∈ Q) : 1 ≤ bareContacts G D y := by
    obtain ⟨l,hl,hxl,hyl⟩ := (h.1 x hx h8).2 y (hQ hy)
    have hB := hPure y hy l (mem_sdiff.mp hl).2 hyl
    have hLA : l ∈ A := mem_filter.mpr ⟨hl,hxl⟩
    refine card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hLA,?_⟩,hB⟩⟩
    intro hJ
    have hlR : l ∈ retained G H J x := hR ▸ mem_inter.mpr ⟨hLA,hJ⟩
    exact disjoint_left.mp (hRet l hlR) (mem_filter.mpr ⟨hQ hy,flipBare hB⟩) hy
  have hLB := sum_le_sum hMeet
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hLB
  have hUB := sum_le_sum (s := D) (fun l hl =>
    hOne l (mem_filter.mp (mem_sdiff.mp hl).1).1 (mem_filter.mp (mem_sdiff.mp hl).1).2)
  rw [sum_const,smul_eq_mul,mul_one] at hUB
  change D.card + (retained G H J x).card = 8 at hN
  omega

#print axioms marked_discard_capacity
end Erdos151.Order67.RankTwelveMask
