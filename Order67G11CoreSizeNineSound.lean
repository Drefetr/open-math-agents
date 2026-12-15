import Order67G11CoreSizeNineCheck
import Order67G11CoreFacts

namespace Erdos151.Order67.G11Core.Nine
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

private theorem extend {b : Nat} {i j : Fin m} (small : m ≤ 9)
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

theorem check_sound {yes no : Nat} (small : m ≤ 9) (h4 : R.CliqueFree 4)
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

theorem initial_sound [NeZero m] (small : m ≤ 9) (h4 : R.CliqueFree 4)
    (t : Tree m) (ok : check (initial m) 0 t = true)
    (a : R.Adj 0 1) (b : R.Adj 0 2) (c : R.Adj 1 2) :
    ∃ w, Valid R w := by
  have nil (i j : Fin m) : atBit 0 i j = false := by simp [atBit]
  apply check_sound small h4 t _ ok
  exact ⟨extend small (extend small (extend small (by simp [nil]) a a.symm) b b.symm) c c.symm,
    by simp [nil]⟩

private theorem code_le {a b : V → V → Bool}
    (le : ∀ i j, a i j = true → b i j = true) : code a ≤ code b := by
  have aux (ps : List (V × V)) (x y : Nat) (h : x ≤ y) :
      ps.foldl (fun z p => 2*z+(a p.1 p.2).toNat) x ≤
      ps.foldl (fun z p => 2*z+(b p.1 p.2).toNat) y := by
    induction ps generalizing x y with
    | nil => exact h
    | cons p ps ih =>
      apply ih
      have := le p.1 p.2
      cases ea : a p.1 p.2 <;> cases eb : b p.1 p.2 <;> simp [ea,eb] at * <;> omega
  exact aux pairs 0 0 le_rfl

noncomputable def weight (R : SimpleGraph V) := code (fun i j => decide (R.Adj i j))

def Maximal (R : SimpleGraph V) : Prop :=
  ∀ f : V → V, Function.Surjective f → R.Adj (f 0) (f 1) → R.Adj (f 0) (f 2) →
    R.Adj (f 1) (f 2) → weight (R.comap f) ≤ weight R

variable {yes no : Nat}

section Canonical
variable {R : SimpleGraph V}

private theorem not_greater (mat : Matches R yes no) (best : Maximal R)
    {p q} (improve : greater yes no p q = true) : False := by
  simp only [greater,Bool.and_eq_true,decide_eq_true_eq] at improve
  obtain ⟨⟨⟨⟨inverse,a⟩,b⟩,c⟩,lt⟩ := improve
  have onto : Function.Surjective (perm p) := fun i =>
    ⟨perm q i,beq_iff_eq.mp (List.all_eq_true.mp inverse i (List.mem_finRange i))⟩
  have bound := best (perm p) onto (mat.1 _ _ a) (mat.1 _ _ b) (mat.1 _ _ c)
  apply lt.not_ge
  refine le_trans ?_ (bound.trans ?_)
  · apply code_le
    intro i j h
    exact decide_eq_true (show (R.comap (perm p)).Adj i j from mat.1 _ _ h)
  · apply code_le
    intro i j h
    have e : R.Adj i j := of_decide_eq_true h
    simp [show atBit no i j = false from Bool.eq_false_iff.mpr fun a => mat.2 _ _ a e]

def Dense (J : SimpleGraph V) : Prop := ∀ i, 6 ≤ J.degree i

private theorem dense_of_check (mat : Matches R yes no)
    (ok : valid yes no .dense = true) : Dense R := by
  intro i
  have count := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_finRange _))
  let L := (List.finRange 9).filter (atBit yes i)
  have uniq : L.Nodup := (List.nodup_finRange 9).filter _
  have sub : L.toFinset ⊆ R.neighborFinset i := by
    intro j hj
    exact (R.mem_neighborFinset _ _).mpr (mat.1 _ _ (List.mem_filter.mp (List.mem_toFinset.mp hj)).2)
  have h := card_le_card sub
  rw [List.toFinset_card_of_nodup uniq,R.card_neighborFinset_eq_degree] at h
  exact le_trans count h

private theorem solve (h4 : R.CliqueFree 4) (best : Maximal R) (t : Plan)
    (mat : Matches R yes no) (ok : valid yes no t = true) :
    (∃ w, Valid R w) ∨ Dense R := by
  induction t generalizing yes no with
  | done t => exact Or.inl (check_sound (le_refl 9) h4 t mat ok)
  | dense => exact Or.inr (dense_of_check mat ok)
  | reject p q => exact (not_greater mat best (p:=p) (q:=q) ok).elim
  | fork i j pos neg ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases h : R.Adj i j
    · exact ih ⟨extend (le_refl 9) mat.1 h h.symm,mat.2⟩ ok.1
    · exact ik ⟨mat.1,extend (le_refl 9) mat.2 h (fun q => h q.symm)⟩ ok.2

theorem canonical_sound (t : Plan) (ok : valid (initial 9) 0 t = true)
    (h4 : R.CliqueFree 4) (best : Maximal R)
    (a : R.Adj 0 1) (b : R.Adj 0 2) (c : R.Adj 1 2) : (∃ w, Valid R w) ∨ Dense R := by
  have nil (i j : V) : atBit 0 i j = false := by simp [atBit]
  apply solve h4 best t _ ok
  exact ⟨extend (le_refl 9) (extend (le_refl 9) (extend (le_refl 9) (by simp [nil]) a a.symm) b b.symm) c c.symm,by simp [nil]⟩

#print axioms canonical_sound
end Canonical
end Erdos151.Order67.G11Core.Nine
