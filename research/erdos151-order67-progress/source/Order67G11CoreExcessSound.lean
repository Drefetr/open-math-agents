import Order67G11CoreSixCheck
import Order67G11CoreSizeNineSound

/-! Relabel a physical link at a maximum of the binary adjacency code.
The finite tree then gives local estimates on that same labelled link. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open Nine (atBit put src)
open scoped Classical
variable {m : Nat}

noncomputable def rel (A : SimpleGraph (Fin m)) (i j : Fin m) : Bool := decide (A.Adj i j)
def Profile (A : SimpleGraph (Fin m)) : Prop :=
  (if m == 8 then light (rel A) else heavy (rel A)) = true

variable {A : SimpleGraph (Fin m)}

theorem count_eq (p : Fin m → Bool) : count p = (univ.filter (fun i => p i = true)).card := by
  unfold count
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  congr 1
  ext i
  simp

theorem deg_eq (A : SimpleGraph (Fin m)) (i : Fin m) : deg (rel A) i = A.degree i := by
  rw [deg,count_eq,← card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp [rel]

private theorem code_le {a b : Fin m → Fin m → Bool}
    (le : ∀ i j, a i j = true → b i j = true) : code a ≤ code b := by
  have aux (ps : List (Fin m × Fin m)) (x y : Nat) (h : x ≤ y) :
      ps.foldl (fun z p => 2*z+(a p.1 p.2).toNat) x ≤
      ps.foldl (fun z p => 2*z+(b p.1 p.2).toNat) y := by
    induction ps generalizing x y with
    | nil => exact h
    | cons p ps ih =>
      apply ih
      have := le p.1 p.2
      cases ea : a p.1 p.2 <;> cases eb : b p.1 p.2 <;> simp [ea,eb] at * <;> omega
  exact aux (pairs m) 0 0 le_rfl

def Best (A : SimpleGraph (Fin m)) : Prop :=
  ∀ p : Equiv.Perm (Fin m), code (rel (A.comap p)) ≤ code (rel A)

private theorem extend {b : Nat} {i j : Fin m} (small : m ≤ 9)
    {P : Fin m → Fin m → Prop} (old : ∀ x y, atBit b x y = true → P x y)
    (p : P i j) (q : P j i) : ∀ x y, atBit (put b i j) x y = true → P x y := by
  intro x y h
  simp only [atBit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact old x y h
  · unfold Nine.idx at h
    have e : x = i := Fin.ext (by omega)
    have f : y = j := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ p
  · unfold Nine.idx at h
    have e : x = j := Fin.ext (by omega)
    have f : y = i := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ q

def Studied (A : SimpleGraph (Fin m)) : Prop :=
  ∃ y, rel A = (fun i j : Fin m => i != j && atBit y i j) ∧ studyRow y (rel A) = true

private theorem sound_aux (small : m ≤ 9) (tri : A.CliqueFree 3)
    (near : ¬ DegreeEight.NearBipartite A) (min : ∀ i, 2 ≤ A.degree i)
    (best : Best A) (t : Tree m) {y n : Nat}
    (mat : Nine.Matches A y n) (ok : valid y n t = true) : Profile A ∧ (study y t = true → Studied A) := by
  induction t generalizing y n with
  | fork i j a b ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases h : A.Adj i j
    · obtain ⟨row,study'⟩ := ih ⟨extend small mat.1 h h.symm,mat.2⟩ ok.1
      exact ⟨row,fun hs => study' (Bool.and_eq_true_iff.mp hs).1⟩
    · obtain ⟨row,study'⟩ := ik ⟨mat.1,extend small mat.2 h (fun q => h q.symm)⟩ ok.2
      exact ⟨row,fun hs => study' (Bool.and_eq_true_iff.mp hs).2⟩
  | reject p q =>
    simp only [valid,improve,Bool.and_eq_true,decide_eq_true_eq] at ok
    have surj : Function.Surjective (src (m:=m) p) := fun i =>
      ⟨src q i,beq_iff_eq.mp (List.all_eq_true.mp ok.1 i (List.mem_finRange i))⟩
    let e := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp surj)
    exfalso
    apply ok.2.not_ge
    refine le_trans ?_ ((best e).trans ?_)
    · apply code_le
      exact fun i j h => decide_eq_true (show (A.comap e).Adj i j from mat.1 _ _ h)
    · apply code_le
      intro i j h
      have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun t => mat.2 i j t (of_decide_eq_true h))
      simp [miss]
  | triangle i j k =>
    simp only [valid,Bool.and_eq_true] at ok
    exact (tri _ (is3Clique_triple_iff.mpr ⟨mat.1 _ _ ok.1.1,mat.1 _ _ ok.1.2,mat.1 _ _ ok.2⟩)).elim
  | near s a b =>
    exfalso
    refine near ⟨fun i => s.testBit i.val,a,b,?_⟩
    intro i j h eq
    have g := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange _)) j (List.mem_finRange _)
    have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun u => mat.2 _ _ u h)
    simpa [h.ne,eq,miss] using g
  | tiny i =>
    have hi := of_decide_eq_true (show decide _ = true from ok)
    rw [count_eq] at hi
    have sub : A.neighborFinset i ⊆ univ.filter (fun j => (i != j && !(atBit n i j)) = true) := by
      intro j hj
      have h := (A.mem_neighborFinset _ _).mp hj
      have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun u => mat.2 _ _ u h)
      simp [miss,h.ne]
    have up := card_le_card sub
    rw [card_neighborFinset_eq_degree] at up
    exact (hi.not_ge ((min i).trans up)).elim
  | profile =>
    rw [valid,Bool.and_eq_true] at ok
    have eq : (fun i j : Fin m => i != j && atBit y i j) = rel A := by
      funext i j
      have h := List.all_eq_true.mp (List.all_eq_true.mp ok.1 i (List.mem_finRange _)) j (List.mem_finRange _)
      by_cases a : A.Adj i j
      · have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun u => mat.2 _ _ u a)
        simp [a.ne,miss] at h
        simp [rel,a,a.ne,h]
      · have miss : atBit y i j = false := Bool.eq_false_iff.mpr (fun u => a (mat.1 _ _ u))
        simp [rel,a,miss]
    constructor
    · unfold Profile
      rw [← eq]
      exact ok.2
    · intro hs
      refine ⟨y,eq.symm,?_⟩
      rw [← eq]
      exact hs

theorem sound (small : m ≤ 9) (tri : A.CliqueFree 3)
    (near : ¬ DegreeEight.NearBipartite A) (min : ∀ i, 2 ≤ A.degree i)
    (best : Best A) (t : Tree m) (ok : valid 0 0 t = true) : Profile A :=
  (sound_aux small tri near min best t (by simp [Nine.Matches,atBit]) ok).1

theorem full_sound (small : m ≤ 9) (tri : A.CliqueFree 3)
    (near : ¬ DegreeEight.NearBipartite A) (min : ∀ i, 2 ≤ A.degree i)
    (best : Best A) (t : Tree m) (ok : valid 0 0 t = true) :
    Profile A ∧ (∀ p : Tree m, valid 0 0 p = true → study 0 p = true → Studied A) := by
  refine ⟨sound small tri near min best t ok,fun p hp => ?_⟩
  exact (sound_aux small tri near min best p (by simp [Nine.Matches,atBit]) hp).2

#print axioms sound
end Erdos151.Order67.G11Core.Excess
