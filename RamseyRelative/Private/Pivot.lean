import Candidates

/-!
The exterior trace inequality for the seven-site construction in Pivot.md.
All site variables are natural numbers. The nine edge inequalities imply
each is zero or one. The exterior cap is b+1, the new cap is b+2.
Standalone draft, independent of the numerical endpoints.
-/

namespace Erdos151.RamseyRelative.PrivatePivot
open Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {H : V → V → Prop} {m : (V → Prop) → Nat}
  {P A Z L B I : V → Prop} {q : V} {b : Nat}

abbrev LeftRow (H : V → V → Prop) (q : V) (A : V → Prop) (i : V) :=
  i = q ∨ (A i ∧ ¬ H q i)

abbrev RestRow (q : V) (L : V → Prop) (i : V) :=
  L i ∧ i ≠ q

abbrev LastRow (H : V → V → Prop) (q : V) (L B : V → Prop) (i : V) :=
  B i ∧ ¬ H q i ∧ ¬ L i

def PrivateHits (H : V → V → Prop) (m : (V → Prop) → Nat)
    (b : Nat) (P L B : V → Prop) (q : V) : Prop :=
  ∀ I, Inside I P → Independent H I → m I = b →
    I q → (∀ i, I i → L i → i = q) → ∃ i, I i ∧ B i

theorem miss_top (cap : Capped H m (b+1) P) (hit : Hits H m (b+1) P A)
    (ip : Inside I P) (free : Independent H I) (avoid : Apart I A) :
    m I ≤ b := by
  have le := cap I ip free
  have ne : m I ≠ b+1 := by
    intro eq
    obtain ⟨i, hi, ai⟩ := hit I ip free eq
    exact avoid i hi ai
  omega

/-- Keeping track of the near set at the two ends of the path. -/
theorem anchor_cost (cap : Capped H m (b+1) P)
    (ha : Hits H m (b+1) P A) (hz : Hits H m (b+1) P Z)
    (near : Hits H m b P (fun i => A i ∨ Z i))
    (ip : Inside I P) (free : Independent H I)
    (x z : Nat) (lx : x ≤ 1) (lz : z ≤ 1)
    (ax : x = 1 → Apart I A) (az : z = 1 → Apart I Z) :
    m I + x + z ≤ b+1 := by
  have bound := cap I ip free
  by_cases ex : x = 1
  · have bx := miss_top cap ha ip free (ax ex)
    by_cases ez : z = 1
    · have ne : m I ≠ b := by
        intro eq
        obtain ⟨i, hi, hit⟩ := near I ip free eq
        rcases hit with ai | zi
        · exact ax ex i hi ai
        · exact az ez i hi zi
      omega
    · omega
  · by_cases ez : z = 1
    · have bz := miss_top cap hz ip free (az ez)
      omega
    · omega

/-- If u,w are both occupied, the old part can gain q. Even after
    this gain it still misses A, and misses Z if site z is used. -/
theorem first_pair (sym : ∀ i j, H i j → H j i) (irr : ¬ H q q)
    (count : Counts m) (cap : Capped H m (b+1) P)
    (ha : Hits H m (b+1) P A) (hz : Hits H m (b+1) P Z)
    (near : Hits H m b P (fun i => A i ∨ Z i))
    (qp : P q) (qa : ¬ A q) (qz : ¬ Z q)
    (ip : Inside I P) (free : Independent H I)
    (away : ∀ i, I i → ¬ H q i) (left : Apart I (LeftRow H q A))
    (x y z : Nat) (xy : x+y ≤ 1) (yz : y+z ≤ 1)
    (az : z = 1 → Apart I Z) :
    m I + x + y + z ≤ b := by
  have nq : ¬ I q := fun iq => left q iq (Or.inl rfl)
  have sub : Inside (Insert q I) P := by
    intro i hi
    rcases hi with e | h
    · subst i
      exact qp
    · exact ip i h
  have ind := ind_insert sym q irr free away
  have aa : Apart (Insert q I) A := by
    intro i hi ai
    rcases hi with e | h
    · subst i
      exact qa ai
    · exact left i h (Or.inr ⟨ai, away i h⟩)
  have zz : z = 1 → Apart (Insert q I) Z := by
    intro ez i hi zi
    rcases hi with e | h
    · subst i
      exact qz zi
    · exact az ez i h zi
  have cost := anchor_cost cap ha hz near sub ind 1 z (by omega) (by omega)
    (fun _ => aa) zz
  rw [count q I nq] at cost
  omega

/-- The other opposite pair leaves no path site available. -/
theorem second_pair (cap : Capped H m (b+1) P)
    (hl : Hits H m (b+1) P L) (support : PrivateHits H m (b+1) P L B q)
    (qb : ¬ B q) (ip : Inside I P) (free : Independent H I)
    (rest : Apart I (RestRow q L)) (last : Apart I (LastRow H q L B)) :
    m I ≤ b := by
  have bound := cap I ip free
  have ne : m I ≠ b+1 := by
    intro eq
    have onlyQ : ∀ i, I i → L i → i = q := by
      intro i hi li
      exact Classical.byContradiction (fun e => rest i hi ⟨li, e⟩)
    obtain ⟨i, hi, li⟩ := hl I ip free eq
    have iq : I q := (onlyQ i hi li) ▸ hi
    obtain ⟨j, hj, bj⟩ := support I ip free eq iq onlyQ
    refine last j hj ⟨bj, free q j iq hj, ?_⟩
    intro lj
    exact qb ((onlyQ j hj lj) ▸ bj)
  omega

theorem pivot_bound (sym : ∀ i j, H i j → H j i) (irr : ¬ H q q)
    (count : Counts m) (cap : Capped H m (b+1) P)
    (ha : Hits H m (b+1) P A) (hz : Hits H m (b+1) P Z)
    (hl : Hits H m (b+1) P L) (near : Hits H m b P (fun i => A i ∨ Z i))
    (support : PrivateHits H m (b+1) P L B q)
    (qp : P q) (qa : ¬ A q) (qz : ¬ Z q) (qb : ¬ B q)
    (ip : Inside I P) (free : Independent H I)
    (x y z u v w t : Nat)
    (xy : x+y ≤ 1) (yz : y+z ≤ 1) (xv : x+v ≤ 1)
    (zv : z+v ≤ 1) (yt : y+t ≤ 1)
    (uv : u+v ≤ 1) (vw : v+w ≤ 1) (wt : w+t ≤ 1) (tu : t+u ≤ 1)
    (ax : x = 1 → Apart I A) (ay : y = 1 → Apart I L)
    (az : z = 1 → Apart I Z)
    (au : u = 1 → ∀ i, I i → ¬ H q i)
    (av : v = 1 → Apart I (RestRow q L))
    (aw : w = 1 → Apart I (LeftRow H q A))
    (at' : t = 1 → Apart I (LastRow H q L B)) :
    m I + x + y + z + u + v + w + t ≤ b+2 := by
  have core : m I + x + y + z ≤ b+1 := by
    by_cases ey : y = 1
    · have bound := miss_top cap hl ip free (ay ey)
      omega
    · have bound := anchor_cost cap ha hz near ip free x z (by omega) (by omega) ax az
      omega
  by_cases pair : u+w = 2
  · have bound := first_pair sym irr count cap ha hz near qp qa qz ip free
      (au (by omega)) (aw (by omega)) x y z xy yz az
    omega
  · by_cases pair' : v+t = 2
    · have bound := second_pair cap hl support qb ip free (av (by omega)) (at' (by omega))
      omega
    · by_cases eu : u = 1 <;> by_cases ew : w = 1 <;> omega

#print axioms first_pair
#print axioms second_pair
#print axioms pivot_bound

end Erdos151.RamseyRelative.PrivatePivot
