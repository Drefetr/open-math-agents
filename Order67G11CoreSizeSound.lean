import Order67G11CoreSizeCheck
import Order67G11CoreFacts

namespace Erdos151.Order67.G11Core.Orient
open Finset SimpleGraph
open scoped Classical
variable {m : Nat} {R : SimpleGraph (Fin m)}

theorem red_comm (w : Nat) (i j : Fin m) : red w i j = red w j i := Bool.or_comm _ _

structure Valid (R : SimpleGraph (Fin m)) (w : Nat) : Prop where
  triangle : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj k i →
    ¬ (red w i j = red w j k ∧ red w j k = red w k i)
  heads : ∀ i j, R.Adj i j → src w i ≠ i → src w j ≠ j → red w i j = false →
    src w i = src w j ∨ R.Adj i (src w j) ∨ R.Adj j (src w i)

def Matches (R : SimpleGraph (Fin m)) (yes no : Nat) : Prop :=
  (∀ i j, atBit yes i j = true → R.Adj i j) ∧
  (∀ i j, atBit no i j = true → ¬ R.Adj i j)

private theorem extend {b : Nat} {i j : Fin m} (small : m ≤ 8)
    {P : Fin m → Fin m → Prop} (old : ∀ x y, atBit b x y = true → P x y)
    (p : P i j) (q : P j i) : ∀ x y, atBit (put b i j) x y = true → P x y := by
  intro x y h
  simp only [atBit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact old x y h
  · unfold idx at h
    have e : x = i := Fin.ext (by omega)
    have f : y = j := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ p
  · unfold idx at h
    have e : x = j := Fin.ext (by omega)
    have f : y = i := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ q

private theorem ordered {w yes no : Nat} (matchR : Matches R yes no)
    (h : checkTriangles m no w = true) {i j k : Fin m} (ij : i < j) (jk : j < k)
    (a : R.Adj i j) (b : R.Adj j k) (c : R.Adj k i) :
    ¬ (red w i j = red w j k ∧ red w j k = red w k i) := by
  have neg {i j} (e : R.Adj i j) : atBit no i j = false :=
    Bool.eq_false_iff.mpr fun q => matchR.2 i j q e
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) j (List.mem_finRange _)
  simp only [ij,decide_true,Bool.not_true,neg a,Bool.false_or] at h'
  have z := List.all_eq_true.mp h' k (List.mem_finRange _)
  rw [red_comm w k i]
  simp [jk,neg b,neg c.symm] at z
  exact fun h => z.elim (fun p => p h.1) (fun p => p h.2)

theorem check_sound {yes no : Nat} (small : m ≤ 8) (h4 : R.CliqueFree 4)
    (t : Tree m) (mat : Matches R yes no) (ok : check yes no t = true) :
    ∃ w, Valid R w := by
  induction t generalizing yes no with
  | fork i j pos neg ih ik =>
    rw [check,Bool.and_eq_true] at ok
    by_cases h : R.Adj i j
    · exact ih ⟨extend small mat.1 h h.symm,mat.2⟩ ok.1
    · exact ik ⟨mat.1,extend small mat.2 h (fun q => h q.symm)⟩ ok.2
  | four i j k l =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
    exact False.elim (no_adj_on_common_pair h4 (mat.1 _ _ a) (mat.1 _ _ b)
      (mat.1 _ _ d) (mat.1 _ _ c) (mat.1 _ _ e) (mat.1 _ _ f))
  | leaf w =>
    rw [check,Bool.and_eq_true] at ok
    refine ⟨w,?_,?_⟩
    · rintro i j k a b c ⟨e,f⟩
      have turn {x y z} (xy : R.Adj x y) (yz : R.Adj y z) (zx : R.Adj z x)
          (p : red w x y = red w y z) (q : red w y z = red w z x) (lt : x < y) (lt' : x < z) : False := by
        rcases lt_or_gt_of_ne yz.ne with h | h
        · exact ordered mat ok.2 lt h xy yz zx ⟨p,q⟩
        · apply ordered mat ok.2 lt' h zx.symm yz.symm xy.symm
          rw [red_comm w x z,red_comm w z y,red_comm w y x]
          exact ⟨q.symm,p.symm⟩
      rcases lt_or_gt_of_ne a.ne with ij | ji
      · rcases lt_or_gt_of_ne c.ne with ki | ik
        · exact turn c a b (e.trans f).symm e ki (ki.trans ij)
        · exact turn a b c e f ij ik
      · rcases lt_or_gt_of_ne b.ne with jk | kj
        · exact turn b c a f (e.trans f).symm jk ji
        · exact turn c a b (e.trans f).symm e (kj.trans ji) kj
    · intro i j adj hi hj blue
      have h := List.all_eq_true.mp ok.1 i (List.mem_finRange _)
      simp only [Bool.or_eq_true,beq_iff_eq] at h
      have z := List.all_eq_true.mp (h.resolve_left hi) j (List.mem_finRange _)
      have ne := adj.ne
      have miss : atBit no i j = false := Bool.eq_false_iff.mpr fun q => mat.2 i j q adj
      simp only [Bool.or_eq_true,beq_iff_eq,ne,hj,blue,miss,Bool.false_eq_true,false_or] at z
      rcases z with (p|p)|p
      · exact Or.inl p
      · exact Or.inr (Or.inl (mat.1 _ _ p))
      · exact Or.inr (Or.inr (mat.1 _ _ p))

theorem initial_sound [NeZero m] (small : m ≤ 8) (h4 : R.CliqueFree 4)
    (t : Tree m) (ok : check (initial m) 0 t = true)
    (a : R.Adj 0 1) (b : R.Adj 0 2) (c : R.Adj 1 2) :
    ∃ w, Valid R w := by
  have nil (i j : Fin m) : atBit 0 i j = false := by simp [atBit]
  apply check_sound small h4 t _ ok
  exact ⟨extend small (extend small (extend small (by simp [nil]) a a.symm) b b.symm) c c.symm,
    by simp [nil]⟩

#print axioms initial_sound
end Erdos151.Order67.G11Core.Orient
