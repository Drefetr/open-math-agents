import order67_lean.hall27.TenTrial

/-! Kernel-checked reduction to minimal cross-edge choices of fortyTwo.cpp.
All adjacencies incident to the base remain unchanged. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

/-- A six-position demand at two groups. The union has no edges except
possibly edges between the two group subsets. -/
def Demand6 (F : Host) (I W : Set67) (B : V → Set67) (C D : Set67) : Prop :=
  ∃ x z X, I x ∧ I z ∧ x ≠ z ∧ (∀ t, C t → B x t) ∧ (∀ t, D t → B z t) ∧
    (∀ t, X t → W t) ∧ Independent F X ∧ avoids F C X ∧ avoids F D X ∧
    count C + count D + count X = 6

/-- Removing either orientation means removing the unordered edge. -/
def Essential (F : Host) (I W : Set67) (B : V → Set67) : Prop :=
  ∀ v w, F.adj v w → ¬ W v → ¬ W w →
    ∃ C D, Demand6 F I W B C D ∧ ∀ i j, C i → D j → F.adj i j →
      (i = v ∧ j = w) ∨ (i = w ∧ j = v)

def SameBase (F H : Host) (W : Set67) : Prop :=
  ∀ i j, W j → (F.adj i j ↔ H.adj i j)

variable {F H : Host} {I W : Set67} {B : V → Set67}

theorem SameBase.into_eq (e : SameBase F H W) (x : V) : into F W x = into H W x := by
  unfold into
  exact congrArg count (funext fun j => propext
    ⟨fun h => ⟨h.1,(e x j h.1).mp h.2⟩,fun h => ⟨h.1,(e x j h.1).mpr h.2⟩⟩)

theorem SameBase.edges_eq (e : SameBase F H W) : cut F W = cut H W :=
  Graph.ext (fun _ _ t => ⟨(e _ _ t.2.2).mp t.1,t.2⟩)
    (fun _ _ t => ⟨(e _ _ t.2.2).mpr t.1,t.2⟩)

theorem SameBase.row_eq (e : SameBase F H W) (R : Set67) (x : V) (wx : W x) :
    into F R x = into H R x := by
  unfold into
  exact congrArg count (funext fun j => propext
    ⟨fun h => ⟨h.1,H.symm ((e j x wx).mp (F.symm h.2))⟩,
     fun h => ⟨h.1,F.symm ((e j x wx).mpr (H.symm h.2))⟩⟩)

/-- The six-position tests suffice for every larger pair demand. -/
private theorem trial_of_six (t : Trial F I W B) (sub : Sub H F) (same : SameBase F H W)
    (six : ∀ C D, Demand6 F I W B C D → ∃ i j, C i ∧ D j ∧ H.adj i j) :
    Trial H I W B := by
  have ind {X : Set67} (wx : ∀ i, X i → W i) (a : Independent H X) : Independent F X :=
    fun i j u v e => a i j u v ((same i j (wx j v)).mp e)
  have avoid {C X : Set67} (wx : ∀ i, X i → W i) (a : avoids H C X) : avoids F C X :=
    fun i j u v e => a i j u v ((same i j (wx j v)).mp e)
  refine ⟨fun _ _ _ tri => t.tf _ _ _ (tri.mono sub),
    fun U wx h => t.alpha U wx (ind wx h),t.separate,t.unique,
    fun x ix i j a b e => t.indep x ix i j a b (sub e),
    fun x ix C X c wx h no => t.single x ix C X c wx (ind wx h) (avoid wx no),?_,?_⟩
  · intro x z ix iz ne C D X c b wx indep m n big
    obtain ⟨P,p,hp⟩ := select (P := C) (k := min 6 (count C)) (by omega)
    obtain ⟨Q,q,hq⟩ := select (P := D) (k := min (6 - count P) (count D)) (by omega)
    obtain ⟨R,r,hr⟩ := select (P := X) (k := 6 - (count P + count Q)) (by omega)
    obtain ⟨i,j,pi,qj,e⟩ := six P Q ⟨x,z,R,ix,iz,ne,
      fun i u => c i (p i u),fun i u => b i (q i u),fun i u => wx i (r i u),
      fun i j u v => ind wx indep i j (r i u) (r j v),
      fun i j u v => avoid wx m i j (p i u) (r j v),
      fun i j u v => avoid wx n i j (q i u) (r j v),by omega⟩
    exact ⟨i,j,p i pi,q j qj,e⟩
  · intro y hy
    rw [← same.into_eq]
    apply Int.le_trans _ (t.charge y hy)
    apply total_le
    intro x
    have le : into H (B x) y ≤ into F (B x) y := count_mono fun _ a => ⟨a.1,sub a.2⟩
    by_cases ix : I x <;> simp [keep,ix] <;> omega

/-- Minimise all pairs simultaneously. Each retained cross edge must
meet some demand on its own. Both charge bounds can only improve. -/
theorem minimise_trial (t : Trial F I W B) :
    ∃ H, Sub H F ∧ SameBase F H W ∧ Trial H I W B ∧ Essential H I W B := by
  let P := fun H => Sub H F ∧ SameBase F H W ∧ Trial H I W B
  obtain ⟨H,⟨sub,same,tr⟩,least⟩ := minimise (fun H : Host => pairs H.adj) P F
    ⟨fun _ _ e => e,fun _ _ _ => Iff.rfl,t⟩
  refine ⟨H,sub,same,tr,?_⟩
  intro v w vw nv nw
  let J := withoutEdge H v w
  have le : Sub J H := fun _ _ e => e.1
  have eq : SameBase H J W := by
    intro i j wj
    exact ⟨fun e => ⟨e,fun m => m.elim
      (fun k => nw (k.2 ▸ wj)) (fun k => nv (k.2 ▸ wj))⟩,fun e => e.1⟩
  apply Classical.byContradiction
  intro no
  apply least J
  · refine ⟨le.trans sub,fun i j u => (same i j u).trans (eq i j u),trial_of_six tr le eq ?_⟩
    intro C D need
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨C,D,need,?_⟩
    intro i j c b e
    exact Classical.byContradiction fun keepEdge => none ⟨i,j,c,b,e,keepEdge⟩
  · exact le.proper_iff.mp fun rev => (rev vw).2 (.inl ⟨rfl,rfl⟩)

end Erdos151.Order67.LocalHall
