import Order67G11CoreEightCheck
import Order67G11CoreSixLocal

/-! Traverse the full link tree at the same maximal adjacency ordering.
Each surviving leaf is in the list used for the additional fee checks. -/
namespace Erdos151.Order67.G11Core.Eight
open Finset SimpleGraph Excess Six
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}
open Nine (atBit put src)
variable {A : SimpleGraph (Fin m)}

def Coverage (m : Nat) := ∃ (t : Tree m) (ys : List Nat), valid 0 0 t = true ∧
  validate ys 0 t = true ∧ ∀ y ∈ ys, verify (profile m y) = true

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

private theorem visit (ys : List Nat) (rows : ∀ y ∈ ys, verify (profile m y) = true) (small : m ≤ 9) (tri : A.CliqueFree 3)
    (near : ¬ DegreeEight.NearBipartite A) (min : ∀ i, 2 ≤ A.degree i)
    (best : Best A) (t : Tree m) {y n : Nat}
    (mat : Nine.Matches A y n) (ok : valid y n t = true) (extra : validate ys y t = true) :
    verify (rel A) = true := by
  induction t generalizing y n with
  | fork i j a b ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    rw [validate,Bool.and_eq_true] at extra
    by_cases h : A.Adj i j
    · exact ih ⟨extend small mat.1 h h.symm,mat.2⟩ ok.1 extra.1
    · exact ik ⟨mat.1,extend small mat.2 h (fun q => h q.symm)⟩ ok.2 extra.2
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
    rw [← eq]
    exact rows y (by simpa [validate] using extra)

theorem verified_chart (core : Critical G Q) (hv : v ∈ active Q) (hm : Q.degree v = m)
    (small : m ≤ 9) (cert : Coverage m) :
    ∃ ch : Chart Q v m, verify (rel (Q.comap ch.f)) = true := by
  let E := Fin m ≃ Q.neighborSet v
  have non : Nonempty E := ⟨Fintype.equivFinOfCardEq ((Q.card_neighborSet_eq_degree v).trans hm) |>.symm⟩
  let value (e : E) := code (rel (Q.comap (fun i => (e i).val)))
  obtain ⟨e,_,maximal⟩ := exists_max_image (s := univ) value (univ_nonempty_iff.mpr non)
  let f (i : Fin m) := (e i).val
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  have adj (i) : Q.Adj v (f i) := (e i).property
  have onto (x) (h : Q.Adj v x) : ∃ i, f i = x :=
    ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨t,ys,val,extra,rows⟩ := cert
  suffices h : (Q.comap f).CliqueFree 3 ∧ ¬DegreeEight.NearBipartite (Q.comap f) ∧
      (∀ i, 2 ≤ (Q.comap f).degree i) ∧ Best (Q.comap f) by
    obtain ⟨tri,near,min,best⟩ := h
    exact ⟨⟨f,inj,adj,onto,full_sound small tri near min best t val⟩,
      visit ys rows small tri near min best t (by simp [Nine.Matches,atBit]) val extra⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact FullNeighborhood.Case53Support.not_four_clique core.four (adj a) (adj b) (adj c) ab ac bc
  · rintro ⟨side,a,b,h⟩
    apply core.not_near hv
    refine ⟨fun z => side (e.symm z),e a,e b,?_⟩
    intro x y xy same
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    simp only [e.symm_apply_apply] at same
    simpa only [e.injective.eq_iff] using h i j xy same
  · intro i
    refine le_trans ?_ (cd_at inj adj onto i).ge
    obtain ⟨a,b,ne,va,ia,vb,ib⟩ := core.triangles _ _ (adj i)
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨(Q.mem_neighborFinset _ _).mpr va,ia⟩,
      b,mem_filter.mpr ⟨(Q.mem_neighborFinset _ _).mpr vb,ib⟩,ne⟩
  · intro p
    exact maximal (p.trans e) (mem_univ _)


#print axioms verified_chart
end Erdos151.Order67.G11Core.Eight
