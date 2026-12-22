import order67_lean.failure65.Head
import order67_lean.failure65.Labels

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

def ClassSet (K : Host) (A : Set67) : Prop := ∀ ⦃i j⦄, A i → A j → ¬ K.adj i j
def Joined (K : Host) (A B : Set67) : Prop := ∀ ⦃i j⦄, A i → B j → K.adj i j
def Group (K : Host) (X A B : Set67) (u : V) : Prop :=
  X u ∧ ∃ i j, A i ∧ B j ∧ K.adj i j ∧ K.adj u i ∧ K.adj u j

def Pick (K : Host) (X A B : Set67) (f : V → Bool) (u i : V) : Prop :=
  Group K X A B u ∧ (A i ∧ f u = true ∨ B i ∧ f u = false)

def Side (K : Host) (X A B : Set67) (f : V → Bool) : Prop :=
  ∀ u v i, K.adj u v → K.adj u i → K.adj v i →
    Pick K X A B f u i → Pick K X A B f v i → False

variable {K : Host} {X W A B C : Set67}

theorem pick_hit (f : V → Bool) {u i j : V} (xu : X u) (ai : A i) (bj : B j)
    (ij : K.adj i j) (ui : K.adj u i) (uj : K.adj u j) :
    Pick K X A B f u i ∨ Pick K X A B f u j := by
  have g : Group K X A B u := ⟨xu,i,j,ai,bj,ij,ui,uj⟩
  cases h : f u with
  | true => exact .inl ⟨g,.inl ⟨ai,h⟩⟩
  | false => exact .inr ⟨g,.inr ⟨bj,h⟩⟩

theorem pick_avoid (ca : ClassSet K A) (cb : ClassSet K B) {f : V → Bool}
    {u i j : V} (pi : Pick K X A B f u i) (pj : Pick K X A B f u j) : ¬ K.adj i j := by
  rcases pi.2 with ⟨ai,hi⟩|⟨bi,hi⟩ <;> rcases pj.2 with ⟨aj,hj⟩|⟨bj,hj⟩
  · exact ca ai aj
  · exact Bool.noConfusion (hi.symm.trans hj)
  · exact Bool.noConfusion (hi.symm.trans hj)
  · exact cb bi bj

private theorem pick_same {u v i : V} {f : V → Bool} (dis : ∀ i, A i → ¬ B i)
    (p : Pick K X A B f u i) (q : Pick K X A B f v i) : f u = f v := by
  rcases p.2 with ⟨ai,hi⟩|⟨bi,hi⟩ <;> rcases q.2 with ⟨aj,hj⟩|⟨bj,hj⟩
  · exact hi.trans hj.symm
  · exact (dis i ai bj).elim
  · exact (dis i aj bi).elim
  · exact hi.trans hj.symm

theorem side_four (tf : NoTriangle K X) (dis : ∀ i, A i → ¬ B i)
    (small : count (Group K X A B) ≤ 4 ∨ edges (cut K (Group K X A B)) ≤ 4) :
    ∃ f, Side K X A B f := by
  let S := Group K X A B
  have le : order (cut K S) ≤ count S := count_mono (fun i h => h.choose_spec.2.1)
  have no : ∀ i j k, ¬ Tri (cut K S) i j k := fun i j k t =>
    tf i j k t.1.2.1.1 t.2.1.2.1.1 t.2.2.2.1.1 (t.mono (cut_sub ..))
  obtain ⟨f,proper⟩ := two_of_four no
    (small.symm.imp_right (fun h => Nat.le_trans le h))
  exact ⟨f,fun u v i uv _ _ p q => proper u v ⟨uv,p.1,q.1⟩ (pick_same dis p q)⟩

/-- On a complete pair of classes a common endpoint on both sides
would complete a four-clique. If one uncut edge has a conflict,
flipping the entire cut is therefore sufficient. -/
theorem side_seven (h4 : K4Free K) (tf : NoTriangle K X) (joined : Joined K A B)
    (small : count (Group K X A B) ≤ 7) : ∃ f, Side K X A B f := by
  have dis : ∀ i, A i → ¬ B i := fun i a b => K.loopless i (joined a b)
  have no : WitnessCore.TriangleFreeOn K (Group K X A B) :=
    fun i j k a b c => tf i j k a.1 b.1 c.1
  obtain ⟨f,one⟩ := WitnessCore.split_of_le_seven no small
  let g := fun i => !(f i)
  by_cases conflict : ∃ u v i, K.adj u v ∧ K.adj u i ∧ K.adj v i ∧
      Pick K X A B f u i ∧ Pick K X A B f v i
  case neg => exact ⟨f,fun u v i a b c p q => conflict ⟨u,v,i,a,b,c,p,q⟩⟩
  obtain ⟨u,v,i,uv,ui,vi,p,q⟩ := conflict
  have opposite {x y : V} (a : Pick K X A B g x y) (eq : f x = f u) : K.adj i y := by
    rcases p.2 with ⟨ai,hi⟩|⟨bi,hi⟩ <;> rcases a.2 with ⟨aj,hj⟩|⟨bj,hj⟩
    · simp [g,eq,hi] at hj
    · exact joined ai bj
    · exact K.symm (joined aj bi)
    · simp [g,eq,hi] at hj
  refine ⟨g,?_⟩
  intro x y j xy xj yj a b
  have eq : f x = f y := by simpa [g] using pick_same dis a b
  rcases one p.1 q.1 uv (pick_same dis p q) a.1 b.1 xy eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h4 _ _ _ _ uv ui xj ⟨vi,opposite a rfl,K.symm yj⟩
  · exact h4 _ _ _ _ uv ui yj ⟨vi,opposite b rfl,K.symm xj⟩

/-- On a tripartite complement, use a single red class pair. -/
theorem tripartite_blue (tf : NoTriangle K X)
    (cover : ∀ i, support K i → ¬ X i → W i)
    (parts : ∀ i, W i → A i ∨ B i ∨ C i)
    (a : ClassSet K A) (b : ClassSet K B) (c : ClassSet K C)
    (dis : ∀ i, A i → ¬ B i) {f : V → Bool} (side : Side K X A B f) : Blue K X := by
  let red := fun i j => A i ∧ B j ∨ B i ∧ A j
  let paint := fun i j => decide (¬ red i j)
  have sym (i j) : paint i j = paint j i := by
    simp [paint,red,and_comm,Bool.and_comm]
  have red_of {i j} (h : paint i j = false) : red i j := by
    simpa [paint] using h
  have next {i j} (wi : A i ∨ B i) (wj : W j) (ij : K.adj i j) (blue : paint i j = true) :
      C j := by
    have no : ¬ red i j := of_decide_eq_true blue
    rcases parts j wj with aj|bj|cj
    · exact (wi.elim (fun ai => a ai aj ij) (fun bi => no (.inr ⟨bi,aj⟩))).elim
    · exact (wi.elim (fun ai => no (.inl ⟨ai,bj⟩)) (fun bi => b bi bj ij)).elim
    · exact cj
  have same {i j k} (wi : W i) (wj : W j) (wk : W k)
      (ij : K.adj i j) (jk : K.adj j k) (ki : K.adj k i)
      (p : paint i j = true) (q : paint k i = true) : C i := by
    rcases or_assoc.mpr (parts i wi) with ci | ci
    · exact (c (next ci wj ij p) (next ci wk (K.symm ki) ((sym i k).trans q)) jk).elim
    · exact ci
  have good : Good (cut K W) paint := by
    refine ⟨sym,?_⟩
    rintro i j k ⟨ij,wi,wj⟩ ⟨jk,_,wk⟩ ⟨ki,_,_⟩ ⟨p,q⟩
    cases h : paint i j with
    | false =>
      rcases red_of h with ⟨ai,bj⟩|⟨bi,aj⟩ <;>
        rcases red_of (p.symm.trans h) with ⟨aj',bk⟩|⟨bj',ak⟩
      · exact dis j aj' bj
      · exact a ak ai ki
      · exact b bk bi ki
      · exact dis j aj bj'
    | true =>
      exact c (same wi wj wk ij jk ki h ((p.trans q).symm.trans h))
        (same wj wk wi jk ki ij (p.symm.trans h) h) ij
  apply blue_of_rows (A := Pick K X A B f) tf cover good
  constructor
  · intro u i j xu _ _ ui uj ij h
    rcases red_of h with ⟨ai,bj⟩|⟨bi,aj⟩
    · exact pick_hit f xu ai bj ij ui uj
    · exact (pick_hit f xu aj bi (K.symm ij) uj ui).symm
  · exact fun _ _ _ _ _ _ _ _ ij _ pi pj => pick_avoid a b pi pj ij
  · exact fun u v i _ _ _ => side u v i

/-- A failed extension forces many rows and many prescribed edges for
each class pair. A complete join forces at least eight rows. -/
theorem tripartite_bounds (h4 : K4Free K) (tf : NoTriangle K X) (bad : ¬ Blue K X)
    (cover : ∀ i, support K i → ¬ X i → W i)
    (parts : ∀ i, W i → A i ∨ B i ∨ C i)
    (a : ClassSet K A) (b : ClassSet K B) (c : ClassSet K C) (dis : ∀ i, A i → ¬ B i) :
    5 ≤ count (Group K X A B) ∧ 5 ≤ edges (cut K (Group K X A B)) ∧
      (Joined K A B → 8 ≤ count (Group K X A B)) := by
  have no : ¬ ∃ f, Side K X A B f := by
    rintro ⟨_,side⟩
    exact bad (tripartite_blue tf cover parts a b c dis side)
  have small := mt (side_four (A := A) (B := B) tf dis) no
  refine ⟨by omega,by omega,?_⟩
  intro join
  have := mt (side_seven h4 tf join) no
  omega

end Erdos151.Order67.Failure
