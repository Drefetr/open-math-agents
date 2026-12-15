import Order67G11CoreExcessSound
import Order67Generalisation11SmallCoreColouring
import Order67G11ZeroAtlasCheck

/-! Choose a labelling with maximum adjacency code. The decision tree
certifies that every such labelling occurs in the listed representatives. -/
namespace Erdos151.Order67.G11.ZeroAtlas
open Finset SimpleGraph G11Core
open G11Core.Excess (Best rel code pairs improve)
open G11Core.Nine (atBit put src)
open scoped Classical
variable {m : Nat} {A : SimpleGraph (Fin m)}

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


private theorem sound_aux (small : m ≤ 9) (four : A.CliqueFree 4)
    (three : Aᶜ.CliqueFree 3) (best : Best A) (t : Cut m) {C : List Nat} {y n : Nat}
    (mat : Nine.Matches A y n) (ok : valid C y n t = true) :
    ∃ w ∈ C, rel A = fun i j => i != j && atBit w i j := by
  induction t generalizing y n with
  | fork i j a b ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases h : A.Adj i j
    · exact ih ⟨extend small mat.1 h h.symm,mat.2⟩ ok.1
    · exact ik ⟨mat.1,extend small mat.2 h (fun q => h q.symm)⟩ ok.2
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
  | four i j k l =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
    exact False.elim (no_adj_on_common_pair four (mat.1 _ _ a) (mat.1 _ _ b)
      (mat.1 _ _ d) (mat.1 _ _ c) (mat.1 _ _ e) (mat.1 _ _ f))
  | independent i j k =>
    simp only [valid,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
    exact False.elim (three _ (is3Clique_triple_iff.mpr
      ⟨⟨a,mat.2 _ _ d⟩,⟨b,mat.2 _ _ e⟩,⟨c,mat.2 _ _ f⟩⟩))
  | accept =>
    rw [valid,Bool.and_eq_true] at ok
    refine ⟨y,by simpa using ok.1,?_⟩
    have eq : (fun i j : Fin m => i != j && atBit y i j) = rel A := by
      funext i j
      have h := List.all_eq_true.mp (List.all_eq_true.mp ok.2 i (List.mem_finRange _)) j (List.mem_finRange _)
      by_cases a : A.Adj i j
      · have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun u => mat.2 _ _ u a)
        simp [a.ne,miss] at h
        simp [rel,a,a.ne,h]
      · have miss : atBit y i j = false := Bool.eq_false_iff.mpr (fun u => a (mat.1 _ _ u))
        simp [rel,a,miss]
    exact eq.symm

theorem covers_of_valid (small : m ≤ 9) (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4) (h3 : Gᶜ.CliqueFree 3)
    (C : List Nat) (t : Cut m) (ok : valid C 0 0 t = true) :
    ∃ p : Equiv.Perm (Fin m), ∃ c ∈ C, rel (G.comap p) = fun i j => i != j && atBit c i j := by
  obtain ⟨e,_,best⟩ := exists_max_image (s := univ)
    (fun p : Equiv.Perm (Fin m) => code (rel (G.comap p))) univ_nonempty
  have maxcode : Best (G.comap e) := fun p => best (p.trans e) (mem_univ _)
  have four : (G.comap e).CliqueFree 4 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨e.toEmbedding,le_rfl⟩) h4
  have three : (G.comap e)ᶜ.CliqueFree 3 := by
    apply CliqueFree.comap _ h3
    refine isContained_iff_exists_le_comap.mpr ⟨e.toEmbedding,?_⟩
    rintro i j ⟨ne,h⟩
    exact ⟨fun eq => ne (e.injective eq),h⟩
  exact ⟨e,sound_aux small four three maxcode t (by simp [Nine.Matches,atBit]) ok⟩

end Erdos151.Order67.G11.ZeroAtlas
