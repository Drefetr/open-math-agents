import order67_lean.hall27.Floors
import order67_lean.hall27.GroupContacts

/-! Construction of the comparison input on the actual complement.
W contains all unreached positions and the chosen marked singles. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

def baseW (G : Host) (S A : Set67) (J : V → Set67) (y : V) : Prop :=
  (complement S y ∧ into G A y = 0) ∨ inFibres A J y

variable {G F : Host} {S A : Set67} {J : V → Set67}

private theorem miss_no_hit {y x : V} (no : into G A y = 0) (ax : A x)
    (xy : G.adj x y) : False := by
  have le : count (fun i => i = x) ≤ into G A y :=
    count_mono (fun _ e => e.symm ▸ And.intro ax (G.symm xy))
  rw [count_singleton] at le
  omega

/-- Every comparison-independent subset of W and any i bare groups
can be extended safely by all the other anchors at once. -/
theorem make_groups (h : Local27 G S) (sub : ∀ x, A x → S x)
    (safe : Safe G A) (ok : ComparisonOK G (complement S) F) (inc : Sub F G)
    (chosen : ∀ x, A x → ∀ y, J x y → singM G S A x y)
    (ind : ∀ x, A x → Independent G (J x)) :
    GroupData F A (baseW G S A J) (singB G S A) := by
  refine ⟨ok.triangleFree,?_,?_,?_,?_,?_⟩
  · rintro x ax y b (no | ⟨z,az,j⟩)
    · exact miss_no_hit no.2 ax (G.symm b.2.2.1)
    · have m := chosen z az y j
      have eq := same_anchor b.2.1 ax az b.2.2.1 m.2.2.1
      exact b.2.2.2 (eq.symm ▸ m.2.2.2)
  · exact fun _ _ ax az _ b c => same_anchor b.2.1 ax az b.2.2.1 c.2.2.1
  · intro x _ i j a b e
    exact a.2.2.2 ⟨j,G.symm (inc e),b.2.2.1⟩
  · intro x ax
    have := single_limit h sub ax
    omega
  · intro I U inside cover independent
    let R := fun x => A x ∧ ¬ I x
    have ext (y) (uy : U y) : complement S y := by
      rcases cover y uy with (no | ⟨x,ax,j⟩) | ⟨x,_,b⟩
      · exact no.1
      · exact (chosen x ax y j).1
      · exact b.1
    have hit (x y) (rx : R x) (uy : U y) (xy : G.adj x y) : J x y := by
      rcases cover y uy with (no | ⟨z,az,j⟩) | ⟨z,iz,b⟩
      · exact (miss_no_hit no.2 rx.1 xy).elim
      · have m := chosen z az y j
        have eq := same_anchor m.2.1 az rx.1 m.2.2.1 (G.symm xy)
        exact eq ▸ j
      · have eq := same_anchor b.2.1 (inside z iz) rx.1 b.2.2.1 (G.symm xy)
        exact (rx.2 (eq ▸ iz)).elim
    have rSafe : Safe G R :=
      ⟨fun _ i _ j _ k => safe.1 _ i.1 _ j.1 _ k.1,
       fun _ i _ j => safe.2 _ i.1 _ j.1⟩
    have cap := private_independence h.cap ok rSafe
      (fun i ri t => t (sub i ri.1)) ext independent
      (fun x y rx uy xy =>
        (marked G).symm (chosen x rx.1 y (hit x y rx uy xy)).2.2)
      (fun x z y rx rz uy xy zy =>
        same_anchor (chosen x rx.1 y (hit x y rx uy xy)).2.1 rx.1 rz.1
          (G.symm xy) (G.symm zy))
      (fun x rx i j ui uj => ind x rx.1 i j (hit x i rx ui.1 ui.2) (hit x j rx uj.1 uj.2))
    have split := count_cover_le (S := R) (T := I) (U := A)
      (fun x ax => (Classical.em (I x)).symm.imp_left fun n => ⟨ax,n⟩)
    omega

end Erdos151.Order67.LocalHall
