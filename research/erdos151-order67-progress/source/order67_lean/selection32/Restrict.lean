import order67_lean.selection32.JoinBits

/-! Rechoose the active colours on any surviving subset. The exterior bits
stay fixed and the crossing cost on that subset does not go up. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical

noncomputable def crossAt (G : Host) (R : Set67) (t : Paint) :=
  total fun u => total fun v => keep (active G u ∧ outside G v ∧
    (marked G).adj u v ∧ R u ∧ R v ∧ t u v = true) 1

def RestorePair (G : Host) (b f g : Paint) : Prop :=
  ∀ (R : Set67) (a : Paint), Good (inherited G (fun y => active G y ∧ R y)) a →
    ∃ u v : Paint, Good (inherited G R) u ∧ Good (inherited G R) v ∧
      agrees G (outside G) u b ∧ agrees G (outside G) v b ∧
      agrees G (active G) u a ∧ agrees G (active G) v (fun i j => !a i j) ∧
      crossAt G R u + crossAt G R v ≤ crossAt G R f + crossAt G R g

namespace Conflict

variable {G : Host} {x : V} {c : Triple} {a b : Paint} {d : Labels (Cross G)}

def Stable (d : Labels (Cross G)) (c : Triple) (w : Fin 3 → V → Nat) : Prop :=
  ∀ a : Paint, (∀ i j, a i j = a j i) → ∃ p q : Spokes,
    Legal (graph d) d.L (fun l => chord d a (c l)) p ∧
    Legal (graph d) d.L (fun l => chord d (fun x y => !a x y) (c l)) q ∧
    ∀ l j, d.L j → ((if p l j then 1 else 0 : Nat) + if q l j then 1 else 0) = w l j

def Budget (d : Labels (Cross G)) (w : Fin 3 → V → Nat) : Prop :=
  total (fun j => keep (d.L j) ((w 0 j : Int) + w 1 j + w 2 j)) ≤ 3 * (count d.L : Int)

theorem fixed_size (p q : V → Bool) (w : V → Nat)
    (cost : ∀ j, d.L j → ((if p j then 1 else 0 : Nat) + if q j then 1 else 0) = w j) :
    (Link.size d.L p : Int) + Link.size d.L q = total (fun j => keep (d.L j) (w j : Int)) := by
  unfold Link.size
  rw [← indicator,← indicator,← total_add]
  apply total_congr
  intro j
  by_cases h : d.L j
  · rw [← cost j h]
    cases u : p j <;> cases v : q j <;> simp [keep,h]
  · simp [keep,h]

theorem fixed_cost {f g u v : Paint} (R : Set67)
    (eq : ∀ i j, Cross G i j →
      ((if u i j then 1 else 0 : Nat) + if v i j then 1 else 0) =
      ((if f i j then 1 else 0 : Nat) + if g i j then 1 else 0)) :
    crossAt G R u + crossAt G R v = crossAt G R f + crossAt G R g := by
  unfold crossAt
  rw [← total_add,← total_add]
  apply total_congr
  intro i
  rw [← total_add,← total_add]
  apply total_congr
  intro j
  by_cases h : active G i ∧ outside G j ∧ (marked G).adj i j ∧ R i ∧ R j
  · obtain ⟨ai,oj,m,ri,rj⟩ := h
    have t := eq i j ⟨ai,oj,m⟩
    simp only [keep,ai,oj,m,ri,rj,true_and]
    have cast (y : Bool) : ((if y then 1 else 0 : Nat) : Int) = if y then 1 else 0 := by cases y <;> rfl
    simpa only [Int.natCast_add,cast] using congrArg (fun n : Nat => (n : Int)) t
  · have no (p : Paint) : ¬ (active G i ∧ outside G j ∧
        (marked G).adj i j ∧ R i ∧ R j ∧ p i j = true) :=
      fun e => h ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1⟩
    simp only [keep,if_neg (no _)]

private theorem same_outside (G : Host) (a b t : Paint) :
    agrees G (outside G) (join G a b t) b := by
  intro i j e
  have ni : ¬ active G i := e.2.1
  have nj : ¬ active G j := e.2.2
  simp [join,ni,nj]

private theorem same_active (G : Host) (a b t : Paint) :
    agrees G (active G) (join G a b t) a := by
  intro i j e
  simp [join,e.2.1,e.2.2]

theorem restore {w : Fin 3 → V → Nat} {f g : Paint} {l : Fin 3}
    (st : Stable d c w) (ad : Admissible G (outside G) c)
    (old : ∀ i j, Cross G i j →
      ((if f i j then 1 else 0 : Nat) + if g i j then 1 else 0) = w l (d.tag i j)) :
    RestorePair G (c l) f g := by
  intro R a ha
  obtain ⟨p,q,hp,hq,eq⟩ := st a ha.1
  have u := joint_good (Y := R) d ha (ad l) (p l) (hp l)
  have v := joint_good (Y := R) d (flip_good ha) (ad l) (q l) (hq l)
  refine ⟨_,_,u,v,same_outside _ _ _ _,same_outside _ _ _ _,same_active _ _ _ _,
    same_active _ _ _ _,Int.le_of_eq (fixed_cost R ?_)⟩
  intro i j ij
  have oj : ¬ active G j := ij.2.1
  rw [old i j ij]
  simpa only [join,if_pos ij.1,if_neg oj] using eq l (d.tag i j) (d.hit _ _ ij).1

end Conflict
end Erdos151.Order67.Selection32
