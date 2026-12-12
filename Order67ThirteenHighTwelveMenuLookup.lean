import Order67ThirteenHighTwelveCutEnumerationCounts
import Order67ThirteenHighTwelvePackedLookup

/-! Check an indexed block lookup and split a tally computation into independently certified subtrees. -/
namespace Erdos151.Order67.RankTwelveSupport

def bucketFound (blocks : List (List (Nat × Nat))) (bucket : Nat → Nat) (s : Nat) : Bool :=
  (blocks[bucket s]?.getD []).any (fun z => z.1 == s)

theorem bucketFound_sound {blocks : List (List (Nat × Nat))} {bucket : Nat → Nat} {s : Nat}
    (h : bucketFound blocks bucket s = true) : ∃ picks, (s,picks) ∈ blocks.flatten := by
  unfold bucketFound at h
  cases hb : blocks[bucket s]? with
  | none => simp [hb] at h
  | some block =>
    simp only [hb,Option.getD_some] at h
    obtain ⟨⟨k,p⟩,hp,hk⟩ := List.any_eq_true.mp h
    have he : k = s := beq_iff_eq.mp hk
    exact ⟨p,he ▸ List.mem_flatten.mpr ⟨block,List.mem_of_getElem? hb,hp⟩⟩

theorem tallyRows_by_children (r core : Nat) (found : Nat → Bool) (menu : List MenuRow)
    (k first budget leaves : Nat) (t : ColumnTally) (rev : List Nat) (children : List MenuRow)
    (coverage : ∀ o ∈ menu, first ≤ o.mask → o.cost ≤ budget → o ∈ children)
    (checked : ∀ o ∈ children, tallyRows r core found menu k o.mask (budget-o.cost)
      (leaves+o.leaf) (t.add o.tally) (o.mask::rev) = true) :
    tallyRows r core found menu (k+1) first budget leaves t rev = true := by
  rw [tallyRows]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro o ho
    split
    next hv => exact checked o (coverage o ho hv.1 hv.2)
    next => rfl

#print axioms bucketFound_sound
#print axioms tallyRows_by_children
end Erdos151.Order67.RankTwelveSupport
