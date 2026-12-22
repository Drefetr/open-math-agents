import Order67SmallResidualAtlasSound
import Order67SmallResidualAtlasData
import Order67SmallRamseyDegreeInterval

/-! Apply an exhaustive extension interval to the original graph. -/
namespace Erdos151.Order67.ResidualAtlas
open Finset SimpleGraph
open scoped Classical

theorem covers_of_family_interval {n : Nat} {parents next : Array (Array Nat)}
    (prev : Covers n parents) (all : familyInterval n parents next 0 parents.size) :
    Covers (n+1) next := by
  apply covers_step prev
  intro i k B h
  change Model (atlasInsertGraph (atlasGraphOfRows (n:=n) parents[i]) (atlasMaskOfNat n k.val)) at h
  obtain ⟨c,check⟩ := all i.val (Nat.zero_le _) i.isLt k.val (Nat.zero_le _) k.isLt
  simp only [Array.getElem?_eq_getElem i.isLt,Option.getD_some] at check
  change Model (atlasInsertGraph (atlasGraphOfRows (n:=n) parents[i.val]) (atlasMaskOfNat n k.val)) at h
  exact witness_check_sound check h

theorem covers_first : Covers 1 reps1 := by
  intro G _
  let i : Fin reps1.size := ⟨0,by decide⟩
  refine ⟨i,⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩⟩
  intro a b
  obtain rfl := Subsingleton.elim a b
  exact ⟨fun h => False.elim (h.ne rfl),fun h => False.elim (h.ne rfl)⟩

theorem residual_cap_three_four_of_last (last : Covers 10 reps10) : ResidualOrderCap 3 4 9 := by
  apply residual_order_cap_of_first_exclusion
  intro G hG ha hs
  obtain ⟨i,_⟩ := last G ⟨hG,fun I hI => hI.card_le_indepNum.trans ha,hs⟩
  exact Nat.not_lt_zero _ i.isLt

#print axioms covers_of_family_interval
#print axioms covers_first
#print axioms residual_cap_three_four_of_last
end Erdos151.Order67.ResidualAtlas
