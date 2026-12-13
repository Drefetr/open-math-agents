import Order67ThirteenHighTwelveTwoMarkPrivateLowPool
import Order67ThirteenHighTwelvePoolFifteen

/-! Private low fibres outside an independent eight-high support count toward its missed pool. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem pure_eight_support_omitted_private_sum {G : SimpleGraph (Fin 67)} {H S P : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum ≤ 12)
    (hSH : S ⊆ H) (hi : G.IsIndepSet S) (hS : S.card=8) (hP : P ⊆ H \ S)
    (hPure : ∀ z ∈ S, ∀ l ∉ H, G.Adj z l → Bare G z l) :
    (∑ y ∈ P,(privateHighLows G H y).card) ≤ 15 := by
  let D := P.biUnion (privateHighLows G H)
  have hDH : D ⊆ lows H := by
    intro l hl
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hy).1
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (fun l hl hD =>
    (mem_sdiff.mp (hDH hD)).2 (hSH hl))
  have hOrd (z : Fin 67) (hz : z ∈ S) (l : Fin 67) (hl : l ∈ D) : ¬ G.Adj z l := by
    intro he
    obtain ⟨y,hy,hlp⟩ := mem_biUnion.mp hl
    have hb := hPure z hz l (mem_sdiff.mp (hDH hl)).2 he
    have hz1 : z ∈ H.filter (Bare G l) := mem_filter.mpr ⟨hSH hz,flipBare hb⟩
    rw [(mem_filter.mp hlp).2,mem_singleton] at hz1
    exact (mem_sdiff.mp (hP hy)).2 (hz1 ▸ hz)
  have hCap := Reservoir.anticomplete_eight_pool_bound_fifteen hG hn ha hi hS hDis hOrd
  have hFib (y : Fin 67) (_ : y ∈ P) (z : Fin 67) (_ : z ∈ P) (hyz : y ≠ z) :
      Disjoint (privateHighLows G H y) (privateHighLows G H z) := private_high_lows_disjoint hyz
  exact (card_biUnion hFib).symm.trans_le hCap

#print axioms pure_eight_support_omitted_private_sum
end Erdos151.Order67.AfterIsolation
