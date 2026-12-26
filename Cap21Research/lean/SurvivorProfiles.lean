import Paired20
import Paired21

/-! The archived assignments pair inactive vertices only. Even allowing
    arbitrary redistribution of both tagged sides among surviving active
    vertices cannot recover a joint assignment with these histograms. -/
open Erdos151.Adaptive.Trial

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem excluded (m : Marginals) (r : ℤ) {v : ℤ}
    (eq : m.deficit r = v) (pos : 0 < v) : ¬ m.Matched := by
  intro h
  have := h.cut r
  omega

namespace Erdos151.Cap20.Limit
open Role

def survivors (L : Profile) : Marginals :=
  ⟨fun f => ws (L.flatMap copies) fun y => if y.role = stay then f y.x else 0,
   fun g => ws (L.flatMap copies) fun y => if y.role = d1 then g y.d else 0⟩

theorem activeViolations20 :
    (survivors pairs160).deficit 11 = 23 ∧
    (survivors pairs161).deficit 12 = 42 := by decide +kernel

theorem noMatching20 :
    ¬ (survivors pairs160).Matched ∧ ¬ (survivors pairs161).Matched :=
  ⟨excluded _ _ activeViolations20.1 (by decide),
   excluded _ _ activeViolations20.2 (by decide)⟩

#print axioms activeViolations20
#print axioms noMatching20
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
open Role

def survivors (L : Profile) : Marginals :=
  ⟨fun f => ws (L.flatMap copies) fun y => if y.role = stay then f y.x else 0,
   fun g => ws (L.flatMap copies) fun y => if y.role = d1 then g y.d else 0⟩

/-- As in paired178, the last profile is in units of one quarter. -/
theorem activeViolations21 :
    (survivors pairs173).deficit 11 = 24 ∧
    (survivors pairs174).deficit 12 = 15 ∧
    (survivors pairs175).deficit 13 = 73 ∧
    (survivors pairs176).deficit 12 = 54 ∧
    (survivors pairs177).deficit 13 = 38 ∧
    (survivors pairs178).deficit 13 = 359 := by decide +kernel

theorem noMatching21 :
    ¬ (survivors pairs173).Matched ∧ ¬ (survivors pairs174).Matched ∧
    ¬ (survivors pairs175).Matched ∧ ¬ (survivors pairs176).Matched ∧
    ¬ (survivors pairs177).Matched ∧ ¬ (survivors pairs178).Matched := by
  obtain ⟨a,b,c,d,e,f⟩ := activeViolations21
  exact ⟨excluded _ _ a (by decide), excluded _ _ b (by decide),
    excluded _ _ c (by decide), excluded _ _ d (by decide),
    excluded _ _ e (by decide), excluded _ _ f (by decide)⟩

#print axioms activeViolations21
#print axioms noMatching21
end Erdos151.Cap21.Limit
