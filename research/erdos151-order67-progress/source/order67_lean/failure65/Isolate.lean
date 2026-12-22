import order67_lean.failure65.Codes

/-! Kernel restriction of the eleven-vertex exception list to graphs admitting
an isolated position. Padding on the host side must give a genuinely unused vertex. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

def tripleCodes : List Nat :=
  [32060620847422464,32060620864199680,8143526175153152,8425001151863808,
   8425001168641024,8425550907677696,8425550924717056,8425550924725248,
   8425553055161344,8425553072208896]

/-- Probe frequent neighbours first. The implication used below requires
only soundness of a successful neighbour test. -/
private def hasIsolate (code : Nat) : Bool :=
  (List.finRange 11).any fun i =>
    ([2,10,9,1,7,6,8,0,5,3,4] : List (Fin 11)).all fun j =>
      !(decide (i ≠ j) &&
        code.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem filtered : exceptions.filter hasIsolate = tripleCodes ++ [8707579966626880] := by
  decide +kernel

theorem isolate_codes {K : Host} {W : Set67} {code : Nat}
    (mem : code ∈ exceptions) (real : Realizes K W code)
    (iso : ∃ v, W v ∧ ¬ support K v) :
    code ∈ tripleCodes ∨ code = 8707579966626880 := by
  obtain ⟨f,_,cover,link⟩ := real
  obtain ⟨v,wv,nv⟩ := iso
  obtain ⟨i,rfl⟩ := (cover v).mp wv
  have hp : hasIsolate code = true := by
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_finRange i,List.all_eq_true.mpr ?_⟩
    intro j _
    have no := mt (link i j).mpr (fun e => nv ⟨f j,e⟩)
    simpa only [Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,decide_eq_true_eq] using no
  have h : code ∈ exceptions.filter hasIsolate := List.mem_filter.mpr ⟨mem,hp⟩
  rw [filtered,List.mem_append,List.mem_singleton] at h
  exact h

end Erdos151.Order67.Failure
