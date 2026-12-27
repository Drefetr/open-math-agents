import CrossingPath

namespace Erdos151.Adaptive.Component.Five
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q G : SimpleGraph (Fin n)} {x a b c d e i j v w : Fin n}
  {L R K : Finset (Fin n)}

/-- Boolean extension along ab, bc, cd, de. The colours of ab and de
    can be fixed opposite to xb and xd respectively. The only required
    compatibility is the already coloured triangle xbd. -/
theorem extend_chain : ∀ xb bd dx ac ce : Bool, ¬ (xb = bd ∧ bd = dx) →
    ∃ q r : Bool, ¬ ((!xb) = q ∧ q = ac) ∧ ¬ (q = r ∧ r = bd) ∧
      ¬ (r = (!dx) ∧ (!dx) = ce) := by decide +kernel

variable (p : Chain Q x a b c d e L R)
include p

/-- Exactly the five triangles that can contain a crossing. -/
theorem Chain.triangles {i j k : Fin n} (il : i ∈ L) (jr : j ∈ R)
    (ij : Q.Adj i j) (jk : Q.Adj j k) (ki : Q.Adj k i) :
    (i = a ∧ j = b ∧ (k = x ∨ k = c)) ∨ (i = c ∧ j = b ∧ (k = a ∨ k = d)) ∨
    (i = c ∧ j = d ∧ (k = b ∨ k = e)) ∨ (i = e ∧ j = d ∧ (k = c ∨ k = x)) := by
  have main := p.onlyEdges (edge.mpr ⟨il,jr,ij⟩)
  have ae := p.ae
  have ac := p.ca.ne
  have ec := p.ce.ne
  have bd := p.bd.ne
  have kj := jk.ne
  have ik := ki.ne
  rcases p.cover k with eq|kl|kr
  · have := p.cold
    grind
  · have := p.onlyEdges (edge.mpr ⟨kl,jr,jk.symm⟩)
    grind
  · have := p.onlyEdges (edge.mpr ⟨il,kr,ki.symm⟩)
    grind

theorem Chain.ends : Q.Adj x b ∧ Q.Adj x d := by
  have ac := p.ca.ne
  have ec := p.ce.ne
  have ae := p.ae
  constructor
  · obtain ⟨u,v,uv,au,bu,av,bv⟩ := thirds p.minimal p.ab
    have hu := p.triangles p.al p.br p.ab bu au.symm
    have hv := p.triangles p.al p.br p.ab bv av.symm
    have : u = x ∨ v = x := by grind
    exact this.elim (fun h => h ▸ bu.symm) (fun h => h ▸ bv.symm)
  · obtain ⟨u,v,uv,eu,du,ev,dv⟩ := thirds p.minimal p.ed
    have hu := p.triangles p.el p.dr p.ed du eu.symm
    have hv := p.triangles p.el p.dr p.ed dv ev.symm
    have : u = x ∨ v = x := by grind
    exact this.elim (fun h => h ▸ du.symm) (fun h => h ▸ dv.symm)

omit p in
def crosses (L R : Finset (Fin n)) (i j : Fin n) :=
  i ∈ L ∧ j ∈ R ∨ j ∈ L ∧ i ∈ R

omit p in
def trimmed (Q : SimpleGraph (Fin n)) (L R : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := Q.Adj i j ∧ ¬ crosses L R i j
  symm.symm := fun _ _ h => ⟨h.1.symm,fun w => h.2 (Or.symm w)⟩
  loopless.irrefl := fun _ h => Q.irrefl h.1

#print axioms extend_chain
#print axioms Chain.triangles
end
end Erdos151.Adaptive.Component.Five
