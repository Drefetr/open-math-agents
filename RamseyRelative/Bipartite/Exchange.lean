import Candidates

/- Standalone draft for Exchange.md. No endpoint imports this file.
   V is the exterior type. The proof uses the cardinality laws for
   partitioning a predicate and adjoining a disjoint predicate. -/

namespace Erdos151.RamseyRelative.Bipartite
open Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {J : V → V → Prop} {m : (V → Prop) → Nat}
  {I X U O : V → Prop} {k : Nat}

abbrev Touch (J : V → V → Prop) (X : V → Prop) (i : V) : Prop :=
  ∃ x, X x ∧ J x i

abbrev Keep (J : V → V → Prop) (I X : V → Prop) (i : V) : Prop :=
  I i ∧ ¬ Touch J X i

abbrev Shift (J : V → V → Prop) (I X : V → Prop) (i : V) : Prop :=
  Keep J I X i ∨ X i

structure Additive (m : (V → Prop) → Nat) : Prop where
  cut : ∀ S T : V → Prop, m S = m (fun i => S i ∧ ¬ T i) + m (fun i => S i ∧ T i)
  join : ∀ S T : V → Prop, Apart S T → m (fun i => S i ∨ T i) = m S + m T

def Deficit (J : V → V → Prop) (m : (V → Prop) → Nat)
    (X U : V → Prop) : Prop :=
  ∀ S, Inside S (Touch J X) → Apart S U → Independent J S → m S < m X

theorem shift_free (sym : ∀ i j, J i j → J j i)
    (fi : Independent J I) (fx : Independent J X) :
    Independent J (Shift J I X) := by
  intro i j hi hj e
  rcases hi with h | h <;> rcases hj with g | g
  · exact fi i j h.1 g.1 e
  · exact h.2 ⟨j, g, sym i j e⟩
  · exact g.2 ⟨i, h, e⟩
  · exact fx i j h g e

theorem shift_gain (count : Additive m) (deficit : Deficit J m X U)
    (fi : Independent J I) (ix : Apart I X) (iu : Apart I U) :
    m I < m (Shift J I X) := by
  let R : V → Prop := fun i => I i ∧ Touch J X i
  have loss : m R < m X :=
    deficit R (fun _ h => h.2) (fun i h => iu i h.1)
      (fun i j hi hj => fi i j hi.1 hj.1)
  have old : m I = m (Keep J I X) + m R := count.cut I (Touch J X)
  have sep : Apart (Keep J I X) X := fun i h => ix i h.1
  have updated : m (Shift J I X) = m (Keep J I X) + m X :=
    count.join (Keep J I X) X sep
  omega

/-- Use O = all vertices, the complement of B, or the outside region.
    The respective original caps are b, b-1 and b-2. -/
theorem exchange_bound (sym : ∀ i j, J i j → J j i)
    (count : Additive m) (deficit : Deficit J m X U)
    (fi : Independent J I) (fx : Independent J X)
    (ix : Apart I X) (iu : Apart I U)
    (cap : Capped J m k O) (kept : Inside (Keep J I X) O)
    (added : Inside X O) : m I + 1 ≤ k := by
  have sub : Inside (Shift J I X) O := by
    intro i hi
    rcases hi with h | h
    · exact kept i h
    · exact added i h
  have bound := cap _ sub (shift_free sym fi fx)
  have gain := shift_gain count deficit fi ix iu
  omega

/-- Site arithmetic when U ∪ W meets every near set, as in Exchange.md.
    The letters stand for occupation indicators, and i is the exterior count. -/
theorem seven_bound (b i x y z u v w t : Nat) (cap : i ≤ b)
    (xy : x+y ≤ 1) (yz : y+z ≤ 1) (xv : x+v ≤ 1)
    (zv : z+v ≤ 1) (yt : y+t ≤ 1)
    (uv : u+v ≤ 1) (vw : v+w ≤ 1) (wt : w+t ≤ 1) (tu : t+u ≤ 1)
    (ax : x = 1 → i+1 ≤ b) (az : z = 1 → i+1 ≤ b)
    (xz : x+z = 2 → i+2 ≤ b)
    (yu : y+u = 2 → i+1 ≤ b) (yw : y+w = 2 → i+1 ≤ b)
    (yv : y+v = 2 → i+1 ≤ b) (vt : v+t = 2 → i+1 ≤ b)
    (uw : u+w = 2 → i+2 ≤ b)
    (lower : x+z+u+w = 4 → i+3 ≤ b) :
    i+x+y+z+u+v+w+t ≤ b+1 := by
  by_cases both : u+w = 2
  · have h := uw both
    by_cases four : x+z+u+w = 4
    · have h4 := lower four
      omega
    · omega
  · by_cases right : v+t = 2
    · have h := vt right
      omega
    · have one : u+v+w+t ≤ 1 := by
        by_cases eu : u = 1 <;> by_cases ew : w = 1 <;> omega
      by_cases ex : x = 1
      · have hx := ax ex
        by_cases ez : z = 1
        · have h := xz (by omega)
          omega
        · omega
      · by_cases ez : z = 1
        · have hz := az ez
          omega
        · by_cases ey : y = 1
          · by_cases eu : u = 1
            · have h := yu (by omega)
              omega
            · by_cases ew : w = 1
              · have h := yw (by omega)
                omega
              · by_cases ev : v = 1
                · have h := yv (by omega)
                  omega
                · omega
          · omega

#print axioms exchange_bound
#print axioms seven_bound
end Erdos151.RamseyRelative.Bipartite
