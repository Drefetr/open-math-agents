import order67_lean.private41.Charge
import order67_lean.private41.Shapes

/-! Kernel-checked reductions for the joint tests. Start with a fixed
family and minimise all cross edges simultaneously, preserving the base,
the masks and every demand on at most two groups. Extra edges can only
come from the triangle and charge compatible pairs. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

def PairBounds (M : Host) (A W : Set67) (D : V → Set67) : Prop :=
  ∀ I : Set67, (∀ x, I x → A x) → count I ≤ 2 → ∀ S : Set67,
    (∀ y, S y → zone W I D y) → Independent M S → count A + count S ≤ 13 + count I

noncomputable def used (M : Host) (A : Set67) (D : V → Set67) (y : V) : Int :=
  over A fun x => max 0 ((into M (D x) y : Int) - 1)

def Fixed (M R : Host) (W : Set67) : Prop :=
  ∀ x y, W x → M.adj x y → R.adj x y

def MinimalPairs (M : Host) (A W : Set67) (D : V → Set67) : Prop :=
  ∀ R, Sub R M → Fixed M R W → PairBounds R A W D → Sub M R

/-- A second hit into a group needs a unit of slack. Check this at both ends. -/
def Spare (M : Host) (A W : Set67) (D : V → Set67) (i j : V) : Prop :=
  ∀ x, A x → D x j → 0 < into M (D x) i →
    used M A D i < 13 - (count A : Int) - (into M W i : Int)

def possible (M : Host) (A W : Set67) (D : V → Set67) (i j : V) : Prop :=
  M.adj i j ∨ (¬ W i ∧ ¬ W j ∧ ¬ Common M i j ∧
    Spare M A W D i j ∧ Spare M A W D j i ∧
    ∀ x, A x → D x i → ¬ D x j)

/-- Check the independence condition in the enlarged graph. There is
no requirement that this enlarged graph itself be triangle-free. -/
def Envelope (M : Host) (A W : Set67) (D : V → Set67) : Prop :=
  ∀ I : Set67, (∀ x, I x → A x) → ∀ S : Set67,
    (∀ y, S y → zone W I D y) → (∀ i j, S i → S j → ¬ possible M A W D i j) →
    count A + count S ≤ 13 + count I

structure Candidate (M : Host) (A W : Set67) (D : V → Set67) : Prop where
  tf : ∀ i j k, ¬ Tri M i j k
  dis : ∀ x y, A x → D x y → ¬ W y
  unique : ∀ x x' y, A x → A x' → D x y → D x' y → x = x'
  ind : ∀ x, A x → Independent M (D x)
  small : ∀ x, A x → count (D x) ≤ 5
  pairs : PairBounds M A W D
  minimal : MinimalPairs M A W D
  room : ∀ y, used M A D y ≤ 13 - (count A : Int) - (into M W y : Int)
  enlarged : Envelope M A W D

variable {F M : Host} {A W : Set67} {D : V → Set67} {i j : V}

theorem into_mono (le : Sub M F) (S : Set67) (y : V) :
    into M S y ≤ into F S y :=
  count_mono fun _ h => ⟨h.1,le h.2⟩

theorem used_mono (le : Sub M F) (A : Set67) (D : V → Set67) (i : V) :
    used M A D i ≤ used F A D i := by
  unfold used over
  apply total_le
  intro x
  have := into_mono le (D x) i
  simp only [keep]
  split <;> omega

theorem spare_of_edge (f : Family F A W D) (le : Sub M F) (e : F.adj i j)
    (off : ¬ M.adj i j) : Spare M A W D i j := by
  intro x ax dj pos
  have delta : into M (D x) i < into F (D x) i :=
    count_lt (fun _ h => ⟨h.1,le h.2⟩) (v := j) ⟨dj,e⟩ (fun h => off h.2)
  have save : used M A D i + 1 ≤ used F A D i := by
    have eq : (1 : Int) = total (fun u => keep (u = x) 1) := by
      rw [indicator,count_singleton]; rfl
    apply Int.le_trans (Int.add_le_add_left (Int.le_of_eq eq) _)
    unfold used over
    rw [← total_add]
    apply total_le
    intro u
    by_cases h : u = x
    · subst u
      simp only [keep,if_pos ax,if_true]
      omega
    · have := into_mono le (D u) i
      simp only [keep,if_neg h]
      split <;> omega
  have := into_mono le W i
  have upper : used F A D i ≤ _ := charge f i
  omega

theorem possible_of_edge (f : Family F A W D) (le : Sub M F)
    (fixed : Fixed F M W) (e : F.adj i j) : possible M A W D i j := by
  by_cases m : M.adj i j
  · exact .inl m
  have off : ¬ M.adj j i := fun h => m (M.symm h)
  refine .inr ⟨fun a => m (fixed i j a e),fun a => off (fixed j i a (F.symm e)),?_,
    spare_of_edge f le e m,spare_of_edge f le (F.symm e) off,?_⟩
  · rintro ⟨k,a,b⟩
    exact f.tf k i j ⟨le a,e,F.symm (le b)⟩
  · exact fun x a u v => f.ind x a i j u v e

theorem minimisePairs (f : Family F A W D) :
    ∃ M, Sub M F ∧ Fixed F M W ∧ Candidate M A W D := by
  let P := fun R : Host => Sub R F ∧ Fixed F R W ∧ PairBounds R A W D
  have start : P F := ⟨fun _ _ h => h,fun _ _ _ h => h,fun I s _ => f.bound I s⟩
  obtain ⟨M,⟨le,fix,pairs⟩,least⟩ := minimise (fun R => Reduction.pairs R.adj) P F start
  refine ⟨M,le,fix,fun _ _ _ t => f.tf _ _ _ (t.mono le),f.dis,f.unique,
    fun x h i j u v e => f.ind x h i j u v (le e),f.small,pairs,?_,?_,?_⟩
  · intro R sub base check
    have pr : P R := ⟨sub.trans le,fun i j w e => base i j w (fix i j w e),check⟩
    exact Classical.byContradiction fun no => least R pr (sub.proper_iff.mp no)
  · intro y
    have := used_mono le A D y
    have := into_mono le W y
    have upper : used F A D y ≤ _ := charge f y
    omega
  · intro I sub S incl free
    exact f.bound I sub S incl (fun _ _ a b e => free _ _ a b (possible_of_edge f le fix e))

/-- Each selected cross edge is the sole edge hitting a demand, of size
six for ten anchors. Its two endpoint groups are exactly the two used. -/
theorem Candidate.essential (c : Candidate M A W D) {x y : V}
    (ax : A x) (ay : A y) (di : D x i) (dj : D y j) (e : M.adj i j) :
    ∃ I S : Set67, (∀ u, I u → A u) ∧ I x ∧ I y ∧ count I = 2 ∧
      (∀ u, S u → zone W I D u) ∧ S i ∧ S j ∧ count A + count S = 16 ∧
      Independent (withoutEdge M i j) S := by
  let L := withoutEdge M i j
  have nx := c.dis x i ax di
  have ny := c.dis y j ay dj
  have ne : x ≠ y := fun eq => c.ind x ax i j di (eq.symm ▸ dj) e
  have fixed : Fixed M L W := by
    intro u v wu uv
    exact ⟨uv,fun p => p.elim (fun h => nx (h.1 ▸ wu)) (fun h => ny (h.1 ▸ wu))⟩
  have bad : ¬ PairBounds L A W D := by
    intro good
    have h := c.minimal L (fun _ _ t => t.1) fixed good e
    exact h.2 (.inl ⟨rfl,rfl⟩)
  unfold PairBounds at bad
  obtain ⟨I,b⟩ := Classical.not_forall.mp bad
  obtain ⟨s,b⟩ := Classical.not_imp.mp b
  obtain ⟨two,b⟩ := Classical.not_imp.mp b
  obtain ⟨S,b⟩ := Classical.not_forall.mp b
  obtain ⟨incl,b⟩ := Classical.not_imp.mp b
  obtain ⟨ind,more⟩ := Classical.not_imp.mp b
  have both : S i ∧ S j := by
    apply Classical.byContradiction
    intro no
    apply more
    apply c.pairs I s two S incl
    intro u v hu hv uv
    apply ind u v hu hv
    exact ⟨uv,fun p => p.elim (fun h => no ⟨h.1 ▸ hu,h.2 ▸ hv⟩)
      (fun h => no ⟨h.2 ▸ hv,h.1 ▸ hu⟩)⟩
  have get (a u : V) (ha : A a) (d : D a u) (su : S u) : I a := by
    obtain ⟨k,ik,dk⟩ := (incl u su).resolve_left (c.dis a u ha d)
    exact c.unique k a u (s k ik) ha dk d ▸ ik
  have ix := get x i ax di both.1
  have iy := get y j ay dj both.2
  have n : count I = 2 := by
    have small : ¬ count I ≤ 1 := fun h => ne (one (A := I) h ix iy)
    omega
  let T := fun u => S u ∧ u ≠ i
  have upper := c.pairs I s two T (fun u h => incl u h.1) (by
    intro u v hu hv uv
    exact ind u v hu.1 hv.1 ⟨uv,fun p => p.elim (fun a => hu.2 a.1) (fun a => hv.2 a.2)⟩)
  have cover := count_cover_le (U := S) (S := T) (T := fun u => u = i)
    (fun u h => (Classical.em (u = i)).symm.imp_left fun t => ⟨h,t⟩)
  rw [count_singleton] at cover
  exact ⟨I,S,s,ix,iy,n,incl,both.1,both.2,by omega,ind⟩

/-- One graph of simultaneous minimal choices with the prescribed
group sizes. It includes the base and all its group incidences. -/
def JointTest (a z k : Nat) (tests : List (Nat × Nat)) : Prop :=
  ∀ {M : Host} {A W : Set67} {D : V → Set67}, Candidate M A W D →
    count A = a → count W = z → ∀ b n, (b,n) ∈ tests → ¬ ExactShape A D k b n

theorem JointTest.excludes {a z k : Nat} {tests : List (Nat × Nat)}
    (test : JointTest a z k tests) : Excludes a z k tests := by
  intro F A W D f d w
  obtain ⟨M,_,_,c⟩ := minimisePairs f
  exact test c d w

/-- A compatible pair must pass even when every cross edge with
disjoint masks is added. Only this weaker test is needed at (9,11). -/
def maskEdge (F : Host) (A W : Set67) (D : V → Set67) (u v : V) : Prop :=
  (W u ∨ W v) ∧ F.adj u v ∨
    ¬ W u ∧ ¬ W v ∧ (∀ x, A x → D x u → ¬ D x v) ∧
      ∀ y, W y → F.adj y u → ¬ F.adj y v

structure PairTested (F : Host) (A W : Set67) (D : V → Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  dis : ∀ x y, A x → D x y → ¬ W y
  unique : ∀ x x' y, A x → A x' → D x y → D x' y → x = x'
  room : ∀ y, W y → used F A D y ≤ 13 - (count A : Int) - (into F W y : Int)
  pair : ∀ I : Set67, (∀ x, I x → A x) → count I ≤ 2 → ∀ S : Set67,
    (∀ y, S y → zone W I D y) →
    (∀ i j, S i → S j → ¬ maskEdge F A W D i j) → count A + count S ≤ 13 + count I

def masks (F : Host) (W : Set67) : Host where
  adj u v := (W u ∨ W v) ∧ F.adj u v
  symm := fun h => ⟨h.1.symm,F.symm h.2⟩
  loopless := fun i h => F.loopless i h.2

theorem projectPair (f : Family F A W D) : PairTested (masks F W) A W D := by
  have le : Sub (masks F W) F := fun _ _ h => h.2
  refine ⟨fun _ _ _ t => f.tf _ _ _ (t.mono le),f.dis,f.unique,?_,?_⟩
  · intro y _
    have := used_mono le A D y
    have := into_mono le W y
    have hi : used F A D y ≤ _ := charge f y
    omega
  · intro I sub _ S inc ind
    apply f.bound I sub S inc
    intro i j a b e
    apply ind i j a b
    by_cases w : W i ∨ W j
    · exact .inl ⟨w,w,e⟩
    · exact .inr ⟨fun u => w (.inl u),fun v => w (.inr v),
        fun x ax u v => f.ind x ax _ _ u v e,
        fun y _ u v => f.tf y i j ⟨u.2,e,F.symm v.2⟩⟩

def PairTest (a z k : Nat) (tests : List (Nat × Nat)) : Prop :=
  ∀ {M : Host} {A W : Set67} {D : V → Set67}, PairTested M A W D →
    (∀ u v, M.adj u v → W u ∨ W v) → count A = a → count W = z →
      ∀ b n, (b,n) ∈ tests → ¬ ExactShape A D k b n

theorem PairTest.excludes {a z k : Nat} {tests : List (Nat × Nat)}
    (test : PairTest a z k tests) : Excludes a z k tests :=
  fun f => test (projectPair f) (fun _ _ e => e.1)

end Erdos151.Order67.Private41
