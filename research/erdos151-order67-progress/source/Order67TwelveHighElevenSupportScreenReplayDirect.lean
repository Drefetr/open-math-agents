import Order67TwelveHighElevenSupportScreenReplayCore

/-! Direct Boolean row encoding for the kernel replay, with the same checked graph semantics. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

open Finset

def packedRowsDirect (shape : Nat) (edges : List TailEdge) : Array Nat :=
  Array.ofFn fun p : Fin 12 =>
    (BitVec.ofBoolListLE (List.ofFn fun q : Fin 12 =>
      cutAdj shape edges (label.symm p) (label.symm q))).toNat

theorem packedRowsDirect_eq (shape : Nat) (edges : List TailEdge) :
    packedRowsDirect shape edges = packedRows shape edges := by
  unfold packedRowsDirect packedRows
  apply congrArg (Array.ofFn (n := 12))
  funext p
  unfold rootMaskCode
  apply congrArg (fun r : List Bool => (BitVec.ofBoolListLE r).toNat)
  apply congrArg (List.ofFn (n := 12))
  funext q
  cases h : cutAdj shape edges (label.symm p) (label.symm q) <;> simp [h]

def checkCompletionChunkDirect (shape : Fin 12) (chunk : Fin 16) : Bool :=
  let allowed := tailOptions shape.val
  let front := (((allowed.take 4).sublists)[chunk.val]?).getD []
  (allowed.drop 4).sublists.all fun back => rejects (packedRowsDirect shape.val (front ++ back))

theorem checkCompletionChunkDirect_eq (shape : Fin 12) (chunk : Fin 16) :
    checkCompletionChunkDirect shape chunk = checkCompletionChunk shape chunk := by
  simp only [checkCompletionChunkDirect, checkCompletionChunk, packedRowsDirect_eq]

#print axioms checkCompletionChunkDirect_eq

end Erdos151.Order67.TwelveHighEleven.SupportScreen
