import order67_lean.master.LateDouble

/-! Local reversal geometry for the equality case. Reverse every cycle
at one root together, using the second slot for the identity. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Floor125 Switch
namespace Orbit
variable {Q : Host} {a : Choice}

noncomputable def stars (Q : Host) (a : Choice) : Stars where
  cycle := On Q a
  sw := Sw Q a
  drop := Lost Q a
  inside := Interior Q a
  gain := Gain Q a
  tree := Tree Q a
  which := fun _ _ => false
  rev := fun y b => if b then a else rev Q a y

theorem allStars (h : Fits Q a) (k : K4Free Q) (o : ∀ a, Fits Q a → OddCycles Q a)
    (hi : ∀ x, degree Q x ≤ 12) : Local Q (Two Q) a (stars Q a) := by
  refine ⟨fun _ _ p => p.1,?_,fun _ => two_rings h,fun _ _ => double h k o,
    ?_,?_,fun x => interiors h k o (hi x),fun _ _ => feeds h,?_,?_,?_,?_,?_,
    fun _ _ _ => Gain.laminar h⟩
  · intro x p
    obtain ⟨y,q⟩ := someOn h p
    exact ring_mono (circle h q) (fun _ => On.along h q)
  · intro x y s
    change Sw Q a x y at s
    exact ⟨s.2.before,s.1,s.2.notTwo h (revFits h y) k o (hi x)⟩
  · intro x y s
    change Lost Q a x y at s
    exact ⟨s.2.1,s.1,Lost.before h s⟩
  · intro x one
    apply Mark.rooms h k o (hi x)
    intro y p
    rcases p with sw|lost|⟨u,q⟩
    · exact Sw.mark h sw
    · exact (one (Lost.before h lost)).elim
    exact interiorMark h k o (hi y) u q one
  · intro y b
    cases b
    · exact revFits h y
    exact h
  · intro x y s
    exact Lost.after h k o (hi x) s
  · intro x y b one t
    cases b
    · exact ⟨⟨one,t⟩,rfl⟩
    exact (one t).elim
  · intro x y s
    exact ⟨s.1,fun _ t => ⟨t.1,Gain.off h s t⟩,Gain.ring h s⟩

end Orbit

theorem reversals {Q : Host} (k : K4Free Q) (hi : ∀ x, degree Q x ≤ 12) :
    Reversals Q := by
  intro o
  exact ⟨Orbit.Two Q,fun _ h _ => ⟨_,Orbit.allStars h k o hi⟩⟩

end Erdos151.Order67.Master
