import order67_lean.private41.FourQuads

/-! At (10,5) six full groups would force two to four edges.
An isolated vertex forces exactly two and leaves at most four single
hits. These deductions take place before the search over cross edges. -/
namespace Erdos151.Order67.Private41.SixQuads
open Reduction Exterior41 FourQuads

variable {F M : Host} {A W I : Set67} {D : V → Set67}

def cheap (F : Host) (W I : Set67) (D : V → Set67) (x : V) : Prop :=
  I x ∧ cost F W (D x) = 1

structure Profile (F : Host) (A W I : Set67) (D : V → Set67) : Prop where
  sub : ∀ x, I x → A x
  n : count I = 6
  size : ∀ x, I x → count (D x) = 4
  range : 2 ≤ edges (cut F W) ∧ edges (cut F W) ≤ 4
  singles : ∀ y, W y → into F W y + 3 ≤ count (single F I D y)
  isolated : ∀ y, W y → into F W y = 0 →
    edges (cut F W) = 2 ∧ count (single F I D y) ≤ 4
  tight : 2 * edges (cut F W) - 3 ≤ (count (cheap F W I D) : Int)

structure Row (F : Host) (A W I : Set67) (D : V → Set67) : Prop where
  fam : Family F A W D
  size : count A = 10
  five : count W = 5
  sub : ∀ x, I x → A x
  six : count I = 6
  quads : ∀ x, I x → count (D x) = 4

namespace Row
variable (r : Row F A W I D) {y : V}
include r

/-- Every nonsingle pays at least one at y. -/
theorem manySingles (y : V) :
    into F W y + 3 ≤ count (single F I D y) := by
  have h : (count I : Int) - count (single F I D y) ≤
      over A (fun x => max 0 ((into F (D x) y : Int) - 1)) := by
    rw [← indicator,← indicator,← total_sub]
    apply total_le
    intro x
    by_cases i : I x
    · simp only [keep,single,i,true_and,if_true,if_pos (r.sub x i)]
      split <;> omega
    · simp only [keep,single,i,false_and,if_false]
      split <;> omega
  have := charge r.fam y
  have := r.size
  have := r.six
  omega

/-- Forcing y first leaves a full triple for every single at y.
Use their costs on the same residual base. -/
theorem after (wy : W y) :
    (count (single F I D y) : Int) * ((count (remote F W y) : Int) - 3) ≤
      (count (remote F W y) : Int) * 2 - 2 * edges (cut F (remote F W y)) := by
  have a := r.size
  obtain ⟨B,inc,n,g⟩ := familyAfter r.fam (by omega) wy
  have sub (x) (h : single F I D y x) := inc x (r.sub x h.1)
  have three (x) (h : single F I D y x) : count (restGroup F A D y x) = 3 := by
    have := restCount F A D (r.sub x h.1) y
    have := g.size x (sub x h)
    have := h.2
    have := r.quads x h.1
    omega
  have hi := costLimit g sub ((count (remote F W y) : Int) - 3)
    (fun x i => by rw [n,a,three x i]) (fun x i => by rw [three x i]; exact Int.le_refl _)
  rw [n,a] at hi
  exact hi

theorem isolate (wy : W y) (zero : into F W y = 0) :
    edges (cut F W) = 2 ∧ count (single F I D y) ≤ 4 := by
  have z := r.five
  have ren : count (remote F W y) = 4 := by have := remote_count F wy; omega
  have a := r.size
  have alpha (S : Set67) (s : ∀ i, S i → W i) (ind : Independent F S) :
      count S ≤ 3 := by have := r.fam.base S s ind; omega
  have low := edgeAtLeast (F := F) (W := remote F W y) (k := 1) (fun i hi => by
    have := degree2 r.fam.tf (remote_bound alpha wy) hi
    omega)
  have high := r.after wy
  have e := remoteEdges r.fam.tf wy
  have empty : ∀ u, ¬ (W u ∧ F.adj y u) := by
    intro u h
    have pos : count (fun i => i = u) ≤ into F W y :=
      count_mono fun _ eq => eq.symm ▸ h
    rw [count_singleton] at pos
    omega
  simp [over,keep,empty] at e
  rw [ren] at high low
  have := r.manySingles y
  omega

theorem profile : Profile F A W I D := by
  have n := r.six
  have a := r.size
  have z := r.five
  have high := costLimit r.fam r.sub 1
    (fun x i => by rw [r.quads x i,a]) (fun x i => by rw [r.quads x i,z]; decide)
  rw [n,a,z] at high
  refine ⟨r.sub,n,r.quads,⟨?_,by omega⟩,fun y _ => r.manySingles y,
    fun _ h => r.isolate h,?_⟩
  · by_cases h : ∃ y, W y ∧ into F W y = 0
    · obtain ⟨y,wy,d⟩ := h
      exact Int.le_of_eq (r.isolate wy d).1.symm
    · have := edgeAtLeast (F := F) (W := W) (k := 1)
        (fun y wy => Nat.one_le_iff_ne_zero.mpr (fun e => h ⟨y,wy,e⟩))
      omega
  · have low : (count I : Int) * 2 - count (cheap F W I D) ≤
        over A (fun x => cost F W (D x)) := by
      rw [← total_keep,← indicator,← total_sub]
      unfold over
      apply total_le
      intro x
      by_cases ix : I x
      · have := saturatedCost r.fam (r.sub x ix) (by rw [a,r.quads x ix])
        rw [r.quads x ix,z] at this
        simp only [keep,cheap,ix,true_and,if_true,if_pos (r.sub x ix)]
        split <;> omega
      · have := cost_nonneg F W (D x)
        simp only [keep,cheap,ix,false_and,if_false]
        split <;> omega
    have c := charges r.fam
    rw [deficit_eq,a,z] at c
    omega

end Row

theorem Profile.transfer (p : Profile F A W I D) (le : Sub M F) (fix : Fixed F M W) :
    Profile M A W I D := by
  have same (y) (wy : W y) (S : Set67) : into M S y = into F S y :=
    congrArg count (funext fun i => propext
      ⟨fun h => ⟨h.1,le h.2⟩,fun h => ⟨h.1,fix y i wy h.2⟩⟩)
  have cutEq : cut M W = cut F W :=
    Graph.ext (fun _ _ h => ⟨le h.1,h.2⟩) (fun i j h => ⟨fix i j h.2.1 h.1,h.2⟩)
  have si (y) (wy : W y) : single M I D y = single F I D y := by
    funext x
    simp only [single,same y wy]
  have costEq (x) : cost M W (D x) = cost F W (D x) := by
    unfold cost over
    apply total_congr
    intro y
    by_cases h : W y <;> simp [keep,h,same]
  refine ⟨p.sub,p.n,p.size,by rw [cutEq]; exact p.range,?_,?_,?_⟩
  · intro y wy
    rw [si y wy,same y wy]
    exact p.singles y wy
  · intro y wy h
    rw [si y wy,cutEq]
    exact p.isolated y wy (by rwa [← same y wy])
  · rw [cutEq]
    have eq : cheap M W I D = cheap F W I D := by
      funext x
      unfold cheap
      rw [costEq]
    rw [eq]
    exact p.tight

def Test : Prop :=
  ∀ {M : Host} {A W I : Set67} {D : V → Set67}, Candidate M A W D →
    count A = 10 → count W = 5 → (∀ x, ¬ I x → count (D x) = 0) →
    Profile M A W I D → False

theorem excludes (test : Test) : Excludes 10 5 3 [(6,6)] := by
  intro F A W D f a z b n mem shape
  obtain ⟨I,J,ij,ja,bi,nj,quads,_,empty⟩ := shape
  simp at mem
  have sub (x) (ix : I x) := ja x (ij x ix)
  have row : Row F A W I D := ⟨f,a,z,sub,by omega,quads⟩
  obtain ⟨M,le,fix,c⟩ := minimisePairs f
  apply test c a z _ (row.profile.transfer le fix)
  intro x hx
  apply empty
  intro jx
  have := count_lt ij jx hx
  omega

end Erdos151.Order67.Private41.SixQuads
