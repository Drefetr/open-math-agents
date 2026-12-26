import PriceGenerator

namespace Erdos151.PriceCheck
open Erdos151.Cap19

-- A zero seed cannot pass the strict test. A unit change can.
private def tiny : Model := ⟨9,10,2,16,fun _ _ _ => 0,fun _ => 0⟩
private def zeroBid : Bid := ⟨0,0,0,0,0,0,0,0,0,0,0,[]⟩

example : estimate [-2,-4,-5] = -2 := by decide +kernel
example : (generate tiny 2 0 1 [] [1]).isSome = false := by decide +kernel
example : (generate tiny 2 0 1 [zeroBid] []).isSome = false := by decide +kernel
private theorem stepped : (generate tiny 2 0 1 [zeroBid] [1]).isSome = true := by
  decide +kernel

theorem tinyWitness : ∃ b l, tiny.Fits b 2 0 1 l := by
  let w := (generate tiny 2 0 1 [zeroBid] [1]).get stepped
  exact ⟨w.val.1,w.val.2,w.property⟩

#print axioms tinyWitness
end Erdos151.PriceCheck
