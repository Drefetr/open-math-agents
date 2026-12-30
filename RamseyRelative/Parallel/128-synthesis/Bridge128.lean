import PaidRows
import Closure

namespace Erdos151.Round128
open Erdos151.JointRepair Erdos151.Return78 Erdos151.TwoReturn
variable {V : Type} {G : Graph V} {D I J K U : V → Prop} {p : Roots V} {s : Six V}

theorem rows (rc : G.adj p.r p.c) :
    Row G D U p ↔ Closure127.Row (vertex G D p) (Closure127.forced G D p.r p.c)
      (L G D p) (M G D p) U := by
  constructor
  · intro a
    refine ⟨a.sub, ?_, a.cover⟩
    rintro z ⟨hz,h|h⟩
    · exact a.forced z ⟨hz,.inl ⟨rc,hz.2,h⟩⟩
    · exact a.forced z ⟨hz,.inr h⟩
  · intro a
    refine ⟨a.inside, ?_, a.pair⟩
    rintro z ⟨hz,h|h⟩
    · exact a.forced z ⟨hz,.inl h.2.2⟩
    · exact a.forced z ⟨hz,.inr h⟩

def Clear (G : Graph V) (D : V → Prop) (p : Roots V) :=
  Closure127.Independent (L G D p)
    (Closure127.X (Closure127.forced G D p.r p.c) (L G D p) (M G D p))

theorem criterion (rc : G.adj p.r p.c) :
    (∃ U, Row G D U p) ↔ Clear G D p := by
  exact (exists_congr fun _ => rows rc).trans
    (Closure127.row_iff (Closure127.adapter G D p.r p.c))

theorem blocked
    (free : NoFour G (fun _ => True))
    (nd : s.all.Nodup) (hub : ∀ r ∈ s.all, G.adj s.hub r)
    (ux : G.adj s.u s.x) (yv : G.adj s.y s.v) (lw : G.adj s.l s.w)
    (ten : Paid G I s.u s.x) (left : Paid G J s.y s.v) (right : Paid G K s.l s.w)
    (uy : ∃ z, ¬ I z ∧ ¬ J z ∧ Triangle G s.u s.y z)
    (xl : ∃ z, ¬ I z ∧ ¬ K z ∧ Triangle G s.x s.l z)
    (vw : ∃ z, ¬ J z ∧ ¬ K z ∧ Triangle G s.v s.w z)
    {i j k total : List V} (ei : Enum I i) (ej : Enum J j) (ek : Enum K k)
    (et : Enum (fun z => I z ∨ J z ∨ K z) total)
    (ni : i.length = 10) (nj : j.length = 9) (nk : k.length = 9)
    (large : 19 ≤ total.length)
    {C : Nat} (capG : Cap G C) {vertices : List V}
    (allV : Enum (fun _ => True) vertices)
    (ram : Nat → Nat) (order : vertices.length = ram C + 1)
    (gap : 13 ≤ ram C - ram (C-3))
    (smaller : ∀ (g : Graph (Sum V Bool)) (d : Sum V Bool → Prop) (l : List (Sum V Bool)),
      Enum d l → NoFour g d →
      (∀ xs : List (Sum V Bool), xs.Nodup → SafeIn g d (fun z => z ∈ xs) → xs.length ≤ C-3) →
      l.length ≤ ram (C-3))
    : ¬ Clear G (fun z => ¬ J z ∧ ¬ K z) s.armU ∧
      ¬ Clear G (fun z => ¬ J z ∧ ¬ K z) s.armX := by
  have cu : G.adj s.armU.r s.armU.c := by
    obtain ⟨_,_,_,h⟩ := uy
    exact h.1
  have cx : G.adj s.armX.r s.armX.c := by
    obtain ⟨_,_,_,h⟩ := xl
    exact h.1
  have bad := fun row => mixed_rows_contradiction free nd hub ux yv lw ten left right
    uy xl vw ei ej ek et ni nj nk large row capG allV ram order gap smaller
  exact ⟨fun h => bad (.inl ((criterion cu).mpr h)), fun h => bad (.inr ((criterion cx).mpr h))⟩

#print axioms rows
#print axioms criterion
#print axioms blocked
end Erdos151.Round128
