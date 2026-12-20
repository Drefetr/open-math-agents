import order67_lean.master.FloorPairCost

/-! Replace two neighbours of a root by a single vertex on a
restriction of the exterior. If their combined exterior neighbourhood
is independent, this gives a new triangle-free comparison. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P R U : Set67} {x y z : V} {s n m b : Nat} {r t : List Nat}

def sideSet (F : Host) (R : Set67) (y z : V) (i : V) : Prop :=
  R i ∧ (F.adj y i ∨ F.adj z i)

/-- Adjoin the absent vertex x with prescribed open neighbourhood U. -/
def adjoin (F : Host) (R U : Set67) (x : V) (off : ¬ R x) (sub : ∀ i, U i → R i) :
    Host where
  adj i j := (cut F R).adj i j ∨ i = x ∧ U j ∨ j = x ∧ U i
  symm := by
    rintro i j (e|a|a)
    · exact .inl ((cut F R).symm e)
    · exact .inr (.inr a)
    exact .inr (.inl a)
  loopless := by
    rintro i (e|⟨rfl,u⟩|⟨rfl,u⟩)
    · exact (cut F R).loopless _ e
    · exact off (sub _ u)
    exact off (sub _ u)

def addOne (R : Set67) (x i : V) := R i ∨ i = x

theorem add_count (off : ¬ R x) : count (addOne R x) = count R + 1 := by
  rw [←count_singleton x]
  exact Nat.le_antisymm (count_cover_le fun _ p => p)
    (count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr)
      (fun _ p e => off (e ▸ p)))

theorem add_free (off : ¬ R x) (sub : ∀ i, U i → R i)
    (tf : TF F) (ind : Independent F U) : TF (adjoin F R U x off sub) := by
  let H := adjoin F R U x off sub
  have xadj {i} (e : H.adj x i) : U i := by
    rcases e with e|e|e
    · exact (off e.2.1).elim
    · exact e.2
    exact (off (sub _ e.2)).elim
  have one {i j} (t : Tri H x i j) : False := by
    have a := xadj t.1
    have b := xadj (H.symm t.2.2)
    rcases t.2.1 with e|e|e
    · exact ind i j a b e.1
    · exact off (e.1 ▸ sub _ a)
    exact off (e.1 ▸ sub _ b)
  intro i j k h
  by_cases ai : i = x
  · subst i; exact one h
  by_cases aj : j = x
  · subst j; exact one h.rotate
  by_cases ak : k = x
  · subst k; exact one h.rotate.rotate
  have project {i j} (a : i ≠ x) (b : j ≠ x) (e : H.adj i j) : F.adj i j :=
    (e.resolve_right (fun d => d.elim (fun r => a r.1) (fun r => b r.1))).1
  exact tf i j k ⟨project ai aj h.1,project aj ak h.2.1,project ak ai h.2.2⟩

theorem add_mass (off : ¬ R x) (sub : ∀ i, U i → R i) (F : Host) :
    mass (adjoin F R U x off sub) (addOne R x) (addOne R x) =
      mass F R R + 2*(count U : Int) := by
  let H := adjoin F R U x off sub
  have xadj : into H (addOne R x) x = count U := by
    apply Nat.le_antisymm
    · apply count_mono
      rintro i ⟨_,e|e|e⟩
      · exact (off e.2.1).elim
      · exact e.2
      exact (off (sub _ e.2)).elim
    exact count_mono fun i t => ⟨.inl (sub i t),.inr (.inl ⟨rfl,t⟩)⟩
  have same : without (addOne R x) x = R := by
    funext i
    exact propext ⟨fun h => h.1.resolve_right h.2,
      fun t => ⟨.inl t,fun e => off (e ▸ t)⟩⟩
  have old : mass H R R = mass F R R := by
    rw [mass_edges,mass_edges]
    have eq : cut H R = cut F R := by
      apply Graph.ext
      · rintro i j ⟨e|e|e,a,b⟩
        · exact e
        · exact (off (e.1 ▸ a)).elim
        exact (off (e.1 ▸ b)).elim
      exact fun _ _ h => ⟨.inl h,h.2⟩
    rw [eq]
  have q := (erase_identity (P := addOne R x) (x := x) (.inr rfl) H).2
  rw [same,xadj,old] at q
  exact q

theorem independent_plus (ind : Independent F R) (no : ∀ i, R i → ¬ F.adj x i) :
    Independent F (addOne R x) := by
  rintro i j (a|rfl) (b|rfl)
  · exact ind _ _ a b
  · exact fun e => no _ a (F.symm e)
  · exact no _ b
  exact F.loopless _

def FoldTest (F : Host) (P : Set67) (r : List Nat) : Prop :=
  ∀ x y z, P x → F.adj x y → F.adj x z → y ≠ z →
    ∀ R, (∀ i, R i → far F P x i) → Independent F (sideSet F R y z) →
    2 * (val r (count R + 1) : Int) ≤ mass F R R + 2 * (count (sideSet F R y z) : Int)

theorem fold_test (f : FloorCore F P (s+1)) (ok : Valid s r) : FoldTest F P r := by
  intro x y z _ xy xz ne S sub ind
  have no : ¬ S x := fun h => (sub x h).2.1 rfl
  let U := sideSet F S y z
  have inc : ∀ i, U i → S i := fun _ h => h.1
  let H := adjoin F S U x no inc
  have free := add_free no inc f.triangleFree ind
  have short : Bound H (addOne S x) s := by
    intro I ii ai
    let A := fun i => I i ∧ S i
    have a : Independent F A :=
      fun i j p q e => ai _ _ p.1 q.1 (.inl ⟨e,p.2,q.2⟩)
    by_cases h : I x
    · have avoid (i) (hi : A i) : ¬ U i := fun e =>
        ai x i h hi.1 (.inr (.inl ⟨rfl,e⟩))
      have iy : Independent F (addOne A y) :=
        independent_plus a (fun i hi e => avoid _ hi ⟨hi.2,.inl e⟩)
      have yz : ¬ F.adj z y := fun e => f.triangleFree _ _ _ ⟨xz,e,F.symm xy⟩
      have iz : Independent F (addOne (addOne A y) z) :=
        independent_plus iy (by
          rintro i (hi|rfl)
          · exact fun e => avoid _ hi ⟨hi.2,.inr e⟩
          exact yz)
      have gb := f.bound _ (by
        rintro i ((hi|rfl)|rfl)
        · exact (sub i hi.2).1
        · exact (f.onSet _ _ xy).2
        exact (f.onSet _ _ xz).2) iz
      have ny : ¬ A y := fun u => (sub _ u.2).2.2 xy
      have nz : ¬ addOne A y z := fun u => u.elim (fun v => (sub _ v.2).2.2 xz) ne.symm
      rw [add_count nz,add_count ny] at gb
      have size : count I ≤ count A + count (fun i => i = x) :=
        count_cover_le fun i hi => (ii i hi).imp_left (fun e => ⟨hi,e⟩)
      rw [count_singleton] at size
      omega
    have inc' : ∀ i, I i → S i := fun i hi =>
      (ii i hi).resolve_right (fun e => h (e ▸ hi))
    exact shrink f.bound (f.onSet _ _ xy).1 I (fun i hi => sub i (inc' i hi))
      (fun i j p q => a i j ⟨p,inc' i p⟩ ⟨q,inc' j q⟩)
  have v := ok (count S + 1) H free _ short (add_count no)
  rw [add_mass] at v
  exact v

end Erdos151.Order67.Master.Sparse
