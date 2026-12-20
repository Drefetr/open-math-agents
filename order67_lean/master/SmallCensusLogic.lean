import Order67G11CoreExcessCheck
import order67_lean.lowerdensity.Links
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

/-! Traverse the project decision tree on an abstract triangle-free link.
At each profile leaf, a second check identifies the exact matrix in the
density catalogue, including a permutation of its labels. -/
namespace Erdos151.Order67.Master
open Reduction LowerDensity
open G11Core.Excess (Tree valid code improve pairs)
open G11Core.Nine (atBit put src)
open scoped Classical
variable {m : Nat}

/-- Both directions of a permutation are packed in base 16, as in the
rejection branches of the original census tree. -/
structure SmallMap where
  row : Small.Case
  mask : Nat
  forward : Nat
  backward : Nat

def SmallMap.verify (c : SmallMap) : Bool :=
  let n := c.row.rows.length
  let f := src (m := n) c.forward
  let g := src (m := n) c.backward
  (List.finRange n).all fun i => g (f i) == i && f (g i) == i &&
    (List.finRange n).all fun j =>
      (c.row.rows.get i).testBit j.val == (f i != f j && atBit c.mask (f i) (f j))

def smallLeaves (maps : List SmallMap) (y : Nat) : Tree m → Bool
  | .fork i j a b => smallLeaves maps (put y i j) a && smallLeaves maps y b
  | .profile => maps.any fun c => c.mask == y && c.row.rows.length == m
  | _ => true

private theorem code_mono {a b : Fin m → Fin m → Bool}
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
  exact aux (pairs m) 0 0 (Nat.le_refl _)

private theorem extend_bits {b : Nat} {i j : Fin m} (small : m ≤ 9)
    {P : Fin m → Fin m → Prop} (old : ∀ x y, atBit b x y = true → P x y)
    (p : P i j) (q : P j i) : ∀ x y, atBit (put b i j) x y = true → P x y := by
  intro x y h
  simp only [atBit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact old x y h
  · unfold G11Core.Nine.idx at h
    have e : x = i := Fin.ext (by omega)
    have f : y = j := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ p
  · unfold G11Core.Nine.idx at h
    have e : x = j := Fin.ext (by omega)
    have f : y = i := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ q

private noncomputable def arrangement (L : Graph (Fin m)) (e : Equiv.Perm (Fin m)) :=
  code (fun i j => decide (L.adj (e i) (e j)))

private theorem trace_leaf {L : Graph (Fin m)} (e : Equiv.Perm (Fin m))
    (best : ∀ f, arrangement L f ≤ arrangement L e)
    (small : m ≤ 9) (sh : Ten.Shape L) (maps : List SmallMap)
    (t : Tree m) {y n : Nat}
    (yes : ∀ i j, atBit y i j = true → L.adj (e i) (e j))
    (no : ∀ i j, atBit n i j = true → ¬ L.adj (e i) (e j))
    (ok : valid y n t = true) (rows : smallLeaves maps y t = true) :
    ∃ c ∈ maps, c.row.rows.length = m ∧ ∀ i j,
      (i != j && atBit c.mask i j) = true ↔ L.adj (e i) (e j) := by
  induction t generalizing y n with
  | fork i j a b ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    rw [smallLeaves,Bool.and_eq_true] at rows
    by_cases h : L.adj (e i) (e j)
    · exact ih (extend_bits small yes h (L.symm h)) no ok.1 rows.1
    · exact ik yes (extend_bits small no h (fun q => h (L.symm q))) ok.2 rows.2
  | reject p q =>
    simp only [valid,improve,Bool.and_eq_true,decide_eq_true_eq] at ok
    have surj : Function.Surjective (src (m:=m) p) := fun i =>
      ⟨src q i,beq_iff_eq.mp (List.all_eq_true.mp ok.1 i (List.mem_finRange i))⟩
    let f := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp surj)
    exfalso
    apply ok.2.not_ge
    refine le_trans ?_ ((best (f.trans e)).trans ?_)
    · apply code_mono
      exact fun i j h => decide_eq_true (yes _ _ h)
    · apply code_mono
      intro i j h
      have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun t => no i j t (of_decide_eq_true h))
      simp [miss]
  | triangle i j k =>
    simp only [valid,Bool.and_eq_true] at ok
    exact (sh.triangle _ _ _ ⟨yes _ _ ok.1.1,yes _ _ ok.2,L.symm (yes _ _ ok.1.2)⟩).elim
  | near s a b =>
    exfalso
    apply sh.cut
    let side := fun t => s.testBit (e.symm t).val
    have pair {u v} (h : L.adj u v) (eq : side u = side v) :
        (u = e a ∧ v = e b) ∨ (u = e b ∧ v = e a) := by
      obtain ⟨i,rfl⟩ := e.surjective u
      obtain ⟨j,rfl⟩ := e.surjective v
      have g := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange _)) j (List.mem_finRange _)
      have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun u => no _ _ u h)
      have ne : i ≠ j := fun t => L.loopless _ (t ▸ h)
      simp only [side,e.symm_apply_apply] at eq
      simpa [ne,eq,miss] using g
    refine ⟨side,?_⟩
    intro i j k l _ _ h hi _ _ t ht
    rcases pair h hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases pair t ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  | tiny i =>
    have hi := of_decide_eq_true (show decide _ = true from ok)
    let F := fun j => i != j && !(atBit n i j)
    let D := ((List.finRange m).filter F).map e
    have nd : D.Nodup := ((List.nodup_finRange m).filter F).map e.injective
    have up : degree L (e i) ≤ D.length := by
      rw [← count_eq_length (S := fun x => x ∈ D) D nd (fun _ => Iff.rfl)]
      apply count_mono
      intro v hv
      obtain ⟨j,rfl⟩ := e.surjective v
      have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun h => no _ _ h hv)
      have ne : i ≠ j := fun t => L.loopless _ (t ▸ hv)
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _, by simp [F,ne,miss]⟩,rfl⟩
    rw [show D.length = G11Core.Excess.count F from List.length_map e] at up
    exact (hi.not_ge ((sh.minimum (e i)).trans up)).elim
  | profile =>
    rw [valid,Bool.and_eq_true] at ok
    rw [smallLeaves] at rows
    obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp rows
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    refine ⟨c,hc,eq.2,?_⟩
    intro i j
    rw [eq.1,Bool.and_eq_true]
    constructor
    · exact fun h => yes _ _ h.2
    intro h
    have ne : i ≠ j := fun t => L.loopless _ (t ▸ h)
    have p := List.all_eq_true.mp (List.all_eq_true.mp ok.1 i (List.mem_finRange _)) j (List.mem_finRange _)
    have miss : atBit n i j = false := Bool.eq_false_iff.mpr (fun u => no _ _ u h)
    simp [ne,miss] at p
    exact ⟨bne_iff_ne.mpr ne,p⟩

theorem small_census_of_tree (small : m ≤ 9) (maps : List SmallMap)
    (listed : maps.map SmallMap.row = Small.cases89)
    (ok : maps.all SmallMap.verify = true) (tree : Tree m)
    (validTree : valid 0 0 tree = true) (cover : smallLeaves maps 0 tree = true)
    (L : Graph (Fin m)) (sh : Ten.Shape L) :
    ∃ c ∈ Small.cases89, Nonempty (Ten.Relabel L c.rows) := by
  obtain ⟨e,_,h⟩ := Finset.exists_max_image Finset.univ (arrangement L) Finset.univ_nonempty
  obtain ⟨c,hc,sz,leaf⟩ := trace_leaf e (fun f => h f (Finset.mem_univ _)) small sh
    maps tree (by simp [atBit]) (by simp [atBit]) validTree cover
  have mem : c.row ∈ Small.cases89 := listed ▸ List.mem_map_of_mem hc
  have checks := List.all_eq_true.mp ok c hc
  subst m
  let f := src (m := c.row.rows.length) c.forward
  let g := src (m := c.row.rows.length) c.backward
  have rules i := List.all_eq_true.mp checks i (List.mem_finRange _)
  simp only [Bool.and_eq_true,beq_iff_eq] at rules
  have left (i) : g (f i) = i := (rules i).1.1
  have right (i) : f (g i) = i := (rules i).1.2
  refine ⟨c.row,mem,⟨⟨e ∘ f,fun h => Function.LeftInverse.injective left (e.injective h),
    fun j => ⟨g (e.symm j),by simp [right]⟩,?_⟩⟩⟩
  intro i j
  rw [beq_iff_eq.mp (List.all_eq_true.mp (rules i).2 j (List.mem_finRange _))]
  exact leaf _ _

end Erdos151.Order67.Master
