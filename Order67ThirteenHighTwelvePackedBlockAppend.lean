import Order67ThirteenHighTwelvePackedCut

/-! Join checked trace blocks without reducing their numeric elements. -/
namespace Erdos151.Order67.RankTwelveSupport

theorem packed_blocks_append {r core : Nat} (a b : List (List (Nat × Nat)))
    (ha : ∀ s p, (s,p) ∈ a.flatten → packedCutCheck r core s p = true)
    (hb : ∀ s p, (s,p) ∈ b.flatten → packedCutCheck r core s p = true) :
    ∀ s p, (s,p) ∈ (a++b).flatten → packedCutCheck r core s p = true := by
  intro s p h
  rw [List.flatten_append,List.mem_append] at h
  exact h.elim (ha s p) (hb s p)

#print axioms packed_blocks_append
end Erdos151.Order67.RankTwelveSupport
