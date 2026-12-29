import GroupPair
import OuterCap

namespace Price58

open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ}
    {D : Design V h} {P : Grouped D U C}

/-- Separate contacts for the two old rows and the new star row. -/
structure StarChoice (P : Grouped D U C) where
  p : V → U
  q : V → U
  l : V → U
  c : U
  hp : ∀ i ∈ D.S, p i ∈ P.cls i
  hq : ∀ i ∈ D.S, q i ∈ P.cls i
  hl : ∀ i ∈ D.S, l i ∈ P.cls i
  hc : c ∈ P.cls D.zero
  pq : ∀ i ∈ D.S, p i ≠ q i
  pl : ∀ i ∈ D.S, p i ≠ l i
  ql : ∀ i ∈ D.S, q i ≠ l i

namespace Outer

/-- Use the same representatives for the pair and the star extension. -/
theorem choices (o : Outer P) : Nonempty (StarChoice P) := by
  obtain ⟨p,q,z,hp,hq,hz,pq,pz,qz⟩ := o.selectors3
  exact ⟨⟨p,q,z,z D.zero,fun i _ => hp i,fun i _ => hq i,fun i _ => hz i,hz _,
    fun i _ => pq i,fun i _ => pz i,fun i _ => qz i⟩⟩

theorem adjacent_pair [Fintype V] (o : Outer P) (rank : Ranked D)
    (tri : P.H.TriangleFree) :
    ∃ rows : Fin 2 → Finset U, P.H.Extension C Graph.joined rows := by
  obtain ⟨w⟩ := o.choices
  exact ⟨_,P.pair (o.traces rank) tri w.p w.q w.hp w.hq w.pq⟩

end Outer

end Price58
