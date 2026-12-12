import Order67ThirteenHighTwelveCutEnumeration

/-! A successful table lookup gives an actual trace in the certified blocks. -/
namespace Erdos151.Order67.RankTwelveSupport

def packedFound (blocks : List (List (Nat × Nat))) (s : Nat) : Bool :=
  blocks.any (fun block => block.any (fun z => z.1 == s))

theorem packedFound_sound {blocks : List (List (Nat × Nat))} {s : Nat}
    (h : packedFound blocks s = true) : ∃ picks, (s,picks) ∈ blocks.flatten := by
  obtain ⟨block,hb,h⟩ := List.any_eq_true.mp h
  obtain ⟨⟨t,picks⟩,ht,he⟩ := List.any_eq_true.mp h
  have hs : t = s := beq_iff_eq.mp he
  exact ⟨picks,hs ▸ List.mem_flatten.mpr ⟨block,hb,ht⟩⟩

#print axioms packedFound_sound
end Erdos151.Order67.RankTwelveSupport
