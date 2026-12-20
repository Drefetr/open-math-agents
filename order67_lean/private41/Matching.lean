import order67_lean.private41.Collision

/-! The three-edge base in the four-quad test. Every conclusion below
depends only on edges meeting W and therefore survives pair minimisation. -/

namespace Erdos151.Order67.Private41.FourQuads
open Reduction Exterior41

variable {F M : Host} {A W I : Set67} {D : V → Set67}

/-- Whenever a second group pays at the same point as a cost-two group,
it also pays at both endpoints of a different edge of the matching. -/
def Matching (M : Host) (W I : Set67) (D : V → Set67) : Prop :=
  edges (cut M W) = 3 →
  ∀ x u, I x → I u → x ≠ u → cost M W (D x) = 2 →
    ∀ y, W y → 2 ≤ into M (D x) y → 2 ≤ into M (D u) y →
      ∃ a b, W a ∧ W b ∧ a ≠ y ∧ b ≠ y ∧ M.adj a b ∧
        2 ≤ into M (D u) a ∧ 2 ≤ into M (D u) b

/-- In particular two distinct cost-two groups cannot both charge y. -/
theorem Matching.separate (test : Matching M W I D) (m : edges (cut M W) = 3)
    {x u y : V} (ix : I x) (iu : I u)
    (cx : cost M W (D x) = 2) (cu : cost M W (D u) = 2)
    (wy : W y) (dx : 2 ≤ into M (D x) y) (du : 2 ≤ into M (D u) y) : x = u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,wa,wb,ay,by',ab,ha,hb⟩ := test m x u ix iu ne cx y wy dx du
  let H := FiveQuads.heavy M W (D u)
  let T := fun v => H v ∧ v ≠ y
  have bound : (count H : Int) ≤ cost M W (D u) := by
    rw [← indicator]
    unfold cost over
    apply total_le
    intro v
    by_cases wv : W v <;> simp [keep,H,FiveQuads.heavy,wv]
    split <;> omega
  have lt := count_lt (S := T) (T := H) (fun _ h => h.1) (v := y)
    ⟨wy,du⟩ (fun h => h.2 rfl)
  have eq := one (A := T) (x := a) (y := b) (by omega) ⟨⟨wa,ha⟩,ay⟩ ⟨⟨wb,hb⟩,by'⟩
  exact M.loopless b (eq ▸ ab)

theorem Row.matching (r : Row F A W I D) : Matching F W I D := by
  intro m x u ix iu ne
  have reg (y : V) (wy : W y) : into F W y = 1 := by
    apply Classical.byContradiction
    intro no
    have ls := r.degreeCounts
    dsimp only at ls
    have := r.six
    have := count_lt (S := leafSet F W) (T := W) (fun _ h => h.1) wy (fun h => no h.2)
    omega
  exact FiveQuads.collision FiveQuads.clash r.fam r.size r.six reg x u
    (r.sub x ix) (r.sub u iu) ne (r.quads x ix) (r.quads u iu)

theorem Matching.transfer (test : Matching F W I D) (le : Sub M F) (fix : Fixed F M W) :
    Matching M W I D := by
  have same (y) (wy : W y) (S : Set67) : into M S y = into F S y := by
    exact congrArg count (funext fun i => propext
      ⟨fun h => ⟨h.1,le h.2⟩,fun h => ⟨h.1,fix y i wy h.2⟩⟩)
  have cutEq : cut M W = cut F W :=
    Graph.ext (fun _ _ h => ⟨le h.1,h.2⟩) (fun i j h => ⟨fix i j h.2.1 h.1,h.2⟩)
  intro m x u ix iu ne cx y wy dx du
  have price : cost M W (D x) = cost F W (D x) := by
    unfold cost over
    apply total_congr
    intro v
    by_cases wv : W v <;> simp [keep,wv,same]
  rw [cutEq] at m
  rw [price] at cx
  rw [same y wy] at dx du
  obtain ⟨a,b,wa,wb,ay,by',ab,ha,hb⟩ := test m x u ix iu ne cx y wy dx du
  exact ⟨a,b,wa,wb,ay,by',fix a b wa ab,by rwa [same a wa],by rwa [same b wb]⟩

def RefinedTest : Prop :=
  ∀ {M : Host} {A W I : Set67} {D : V → Set67}, Candidate M A W D →
    count A = 10 → count W = 6 → (∀ x, I x → A x) → count I = 4 →
    (∀ x, I x → count (D x) = 4) → (∀ x, ¬ I x → count (D x) = 0) →
    Sparse M A W I D → Matching M W I D → False

theorem refined (test : RefinedTest) : Excludes 10 6 3 [(4,4)] := by
  intro F A W D f a z b n mem shape
  obtain ⟨I,J,ij,ja,bi,nj,quads,_,empty⟩ := shape
  simp at mem
  have sub (x) (ix : I x) := ja x (ij x ix)
  have row : Row F A W I D := ⟨f,a,z,sub,by omega,quads⟩
  obtain ⟨M,le,fix,c⟩ := minimisePairs f
  apply test c a z sub row.four quads _ (row.sparse.transfer le fix)
    (row.matching.transfer le fix)
  intro x hx
  apply empty
  intro jx
  have := count_lt ij jx hx
  omega

theorem ofSparse (test : SparseTest) : RefinedTest := by
  intro M A W I D c a z sub n big empty sparse _
  exact test c a z sub n big empty sparse

end Erdos151.Order67.Private41.FourQuads
