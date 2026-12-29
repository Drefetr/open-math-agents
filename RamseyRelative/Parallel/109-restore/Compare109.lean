import Marks109
import Sites109
import Three109
import Cyclic109

/-! The first-failure interfaces. Only the order of a smaller-cap graph
is used. Equal cap uses minimum marks at exactly the original order. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap

variable {V I S : Type} {G : Graph V} {R : V → Prop}
  {d : Enumeration V} {C j h g : Nat}

def Smaller (C : Nat) : Prop :=
  ∀ q, q < C → ∀ {W : Type} (H : Graph W) (w : Enumeration W),
    K4Free H → Cap H w q → w.card allV ≤ M q

def Minimum (G : Graph V) (d : Enumeration V) (C : Nat) : Prop :=
  ∀ {W : Type} (H : Graph W) (w : Enumeration W),
    K4Free H → Cap H w C → w.card allV = d.card allV → mu G d ≤ mu H w

noncomputable def loss (d : Enumeration V) (R : V → Prop) := d.card (fun x => ¬ R x)

private theorem monoM {q : Nat} (le : q ≤ C) : M q ≤ M C := by
  obtain ⟨W, w, H, good, size⟩ := (maximum q).1
  exact (maximum C).2 _ ⟨W, w, H, ⟨good.1, good.2.1,
    fun A sub ind => Nat.le_trans (good.2.2 A sub ind) le⟩, size⟩

namespace Rows
variable {F : Sites I S} {e : Enumeration I} {f : Enumeration S}

/-- Strictly smaller cap. No optimization hypothesis. -/
theorem smaller_bound (D : Rows G R I) (p : Profile F e f h g)
    (k : K4Free G) (ord : d.card allV = M C + 1)
    (c : CapIn G d R (C-j)) (jc : j ≤ C) (lt : h < j) (sm : Smaller C) :
    1 + (M C - M (C-(j-h))) + g ≤ loss d R + d.card D.X := by
  have new := D.cap p c
  rw [show C-j+h = C-(j-h) by omega] at new
  have le := sm (C-(j-h)) (by omega) _ _ (D.k4 F k) new
  have mono := monoM (Nat.sub_le C (j-h))
  have size := D.order d p
  have split := card_comp d R
  unfold loss
  omega

/-- If the new graph reaches the original order at equal cap, even the
full loss of old marks must be covered by the extra copies. -/
theorem equal_test (D : Rows G R I) (p : Profile F e f h g)
    (k : K4Free G) (c : CapIn G d R (C-h)) (hc : h ≤ C) (mn : Minimum G d C)
    (cost : loss d R + d.card D.X ≤ g) : D.lost d ≤ h * D.sigma d e := by
  have size := D.order d p
  have split := card_comp d R
  unfold loss at cost
  have enough : d.card allV ≤ (D.enum d f).card allV := by omega
  have new := D.cap p c
  rw [Nat.sub_add_cancel hc] at new
  obtain ⟨W, H, w, free, small, n, fewer⟩ := trim (D.k4 F k) new enough
  have lower := mn H w free small n
  rw [marks_twice, marks_twice] at fewer
  have eq := D.mark_identity d p
  omega

theorem equal_bound (D : Rows G R I) (p : Profile F e f h g)
    (k : K4Free G) (c : CapIn G d R (C-h)) (hc : h ≤ C) (mn : Minimum G d C)
    (descent : h * D.sigma d e < m₀ G d R) :
    1 + g ≤ loss d R + d.card D.X := by
  have lo := D.exterior_le d
  have test := D.equal_test p k c hc mn
  omega

/-- A one-rank repair after a two-rank return. In particular, at loss
nine, deleting fewer than t-2 extra points is impossible. -/
theorem one_rank (D : Rows G R I) (e : Enumeration I)
    (k : K4Free G) (ord : d.card allV = M C + 1) (hc : 4 ≤ C)
    (c : CapIn G d R (C-2)) (sm : Smaller C) :
    e.card allV + 7 ≤ loss d R + d.card D.X := by
  have bound := D.smaller_bound (twinProfile e) k ord c (by omega) (by decide) sm
  have gap := ramsey_gap (q := C-1) (by omega)
  rw [show C-1+1 = C by omega] at gap
  rw [show 2-1 = (1 : Nat) from rfl] at bound
  omega

theorem two_rank (D : Rows G R (Fin 4))
    (k : K4Free G) (hc : 2 ≤ C) (c : CapIn G d R (C-2)) (mn : Minimum G d C)
    (descent : 2 * D.sigma d (indices 4) < D.lost d) :
    13 ≤ loss d R + d.card D.X := by
  have test := D.equal_test fourProfile k c hc mn
  omega

theorem loss_nine (D : Rows G R (Fin 4)) (k : K4Free G) (ord : d.card allV = M C + 1)
    (hc : 4 ≤ C) (c : CapIn G d R (C-2)) (sm : Smaller C) (mn : Minimum G d C)
    (nine : loss d R = 9) :
    2 ≤ d.card D.X ∧ (2 * D.sigma d (indices 4) < m₀ G d R → 4 ≤ d.card D.X) := by
  have first := D.one_rank (indices 4) k ord hc c sm
  rw [card_indices] at first
  refine ⟨by omega, fun descent => ?_⟩
  have second := D.equal_bound fourProfile k c (by omega) mn descent
  omega

theorem loss_fourteen (D : Rows G R (Fin 4)) (k : K4Free G) (ord : d.card allV = M C + 1)
    (hc : 4 ≤ C) (c : CapIn G d R (C-3)) (sm : Smaller C) (cost : loss d R = 14) :
    3 ≤ d.card D.X := by
  have bound := D.smaller_bound fourProfile k ord c (by omega) (by decide) sm
  have gap := ramsey_gap (q := C-1) (by omega)
  rw [show C-1+1 = C by omega] at gap
  rw [show 3-2 = (1 : Nat) from rfl] at bound
  omega

/-- All two-rank values from the site constructions of 94 §5. -/
noncomputable def gain (t : Nat) := if t = 3 then 10 else if t = 4 then 12 else 2*t+3

theorem two_profile (t : Nat) : ∃ (S : Type) (F : Sites (Fin t) S) (f : Enumeration S),
    Profile F (indices t) f 2 (gain t) := by
  by_cases a : t = 3
  · subst t
    exact ⟨_, _, _, threeProfile⟩
  by_cases b : t = 4
  · subst t
    exact ⟨_, _, _, fourProfile⟩
  simp only [gain, if_neg a, if_neg b]
  exact ⟨_, _, _, cyclicProfile t⟩

#check smaller_bound
#print axioms smaller_bound
#check equal_test
#print axioms equal_test
#check equal_bound
#print axioms equal_bound
#check one_rank
#print axioms one_rank
#check two_rank
#print axioms two_rank
#check loss_nine
#print axioms loss_nine
#check loss_fourteen
#print axioms loss_fourteen
#check two_profile
#print axioms two_profile
end Rows
end Erdos151.Restore109
