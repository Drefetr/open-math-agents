import order67_lean.failure65.Five

/-! If each supported outside vertex sees a prescribed edge, label it by
one such edge.  With at most three possible labels a proper colouring
uses two colours on the prescription and three on its complement. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

variable {K : Host} {X : Set67}

/-- One entry per edge, always in increasing order. -/
noncomputable def edgeList (K : Host) : List (V × V) :=
  (List.finRange 67).flatMap fun i =>
    ((List.finRange 67).filter fun j =>
      @decide _ (Classical.propDecidable (K.adj i j ∧ i < j))).map fun j => (i,j)

theorem mem_edgeList {i j : V} : (i,j) ∈ edgeList K ↔ K.adj i j ∧ i < j := by
  simp [edgeList]

theorem edgeList_length (K : Host) : ((edgeList K).length : Int) = edges K := by
  unfold edgeList edges pairs
  rw [List.length_flatMap]
  simp only [List.length_map, count]

private def TwoColours (K : Host) : Prop :=
  ∃ f : V → Bool, ∀ i j, K.adj i j → f i ≠ f j

private theorem restore_leaf {x y : V} (xy : K.adj x y)
    (small : degree K x ≤ 1) (done : TwoColours (minus K x)) : TwoColours K := by
  obtain ⟨f,col⟩ := done
  let g := fun i => if i = x then !(f y) else f i
  have star (v) (xv : K.adj x v) : g x ≠ g v := by
    have eq : v = y := by
      apply Classical.byContradiction
      intro ne
      have t := count_lt (S := fun i => i = y) (T := K.adj x)
        (fun _ e => e.symm ▸ xy) xv ne
      rw [count_singleton] at t
      unfold degree at small
      omega
    have ne : y ≠ x := fun e => K.loopless x (e ▸ xy)
    simp [g,eq,ne]
  refine ⟨g,?_⟩
  intro i j ij
  by_cases ix : i = x
  · subst i; exact star j ij
  by_cases jx : j = x
  · subst j; exact Ne.symm (star i (K.symm ij))
  simpa [g,ix,jx] using col i j ⟨ij,ix,jx⟩

/-- A minimal failure of bipartiteness has positive degrees at least
two. Across an edge, triangle-freeness makes the two neighbourhoods
disjoint. They cover the support if there are at most four vertices or
four edges, so then the two neighbourhoods are the required parts. -/
theorem two_of_four (tf : ∀ x y z, ¬ Tri K x y z) (size : edges K ≤ 4 ∨ order K ≤ 4) :
    ∃ f : V → Bool, ∀ i j, K.adj i j → f i ≠ f j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨J,⟨sub,bad⟩,least⟩ := minimise (fun H => pairs H.adj)
    (fun H => Sub H K ∧ ¬ TwoColours H) K ⟨fun _ _ e => e,no⟩
  have two (i) (si : support J i) : 2 ≤ degree J i := by
    obtain ⟨j,ij⟩ := si
    apply Classical.byContradiction
    intro small
    have le : Sub (minus J i) J := cut_sub ..
    exact least _ ⟨le.trans sub,fun h => bad (restore_leaf ij (by omega) h)⟩
      (le.proper_iff.mp fun rev => (rev ij).2.1 rfl)
  have edge : ∃ i j, J.adj i j := by
    apply Classical.byContradiction
    intro empty
    exact bad ⟨fun _ => false,fun i j ij => (empty ⟨i,j,ij⟩).elim⟩
  obtain ⟨i,j,ij⟩ := edge
  have di := two i ⟨j,ij⟩
  have dj := two j ⟨i,J.symm ij⟩
  have upper := total_le (f := fun x => keep (support J x) 2)
      (g := fun x => (degree J x : Int)) (by
    intro x
    by_cases sx : support J x
    · simpa [keep,sx] using (show (2 : Int) ≤ degree J x by have := two x sx; omega)
    · simp [keep,sx])
  rw [total_keep,sum_degree] at upper
  have le := twice_mono sub
  rw [twice_edges K] at le
  have small : count (support J) ≤ 4 := by
    rcases size with size|size
    · omega
    · apply Nat.le_trans _ size
      exact count_mono (by intro x hx; obtain ⟨y,e⟩ := hx; exact ⟨y,sub e⟩)
  have cover (x) (hx : support J x) (miss : ¬ J.adj i x) : J.adj j x := by
    apply Classical.byContradiction
    intro miss'
    let A := fun z => J.adj i z ∨ J.adj j z
    have both := count_disjoint_le (U := A) (S := J.adj i) (T := J.adj j)
      (fun _ h => .inl h) (fun _ h => .inr h)
      (fun z iz jz => tf i j z ⟨sub ij,sub jz,sub (J.symm iz)⟩)
    change degree J i + degree J j ≤ _ at both
    have lt := count_lt (S := A) (T := support J)
      (fun _ h => h.elim (fun e => ⟨i,J.symm e⟩) (fun e => ⟨j,J.symm e⟩))
      hx (fun h => h.elim miss miss')
    omega
  apply bad
  refine ⟨fun x => decide (J.adj i x),?_⟩
  intro x y xy eq
  have same : J.adj i x ↔ J.adj i y := decide_eq_decide.mp eq
  by_cases ix : J.adj i x
  · exact tf i x y ⟨sub ix,sub xy,sub (J.symm (same.mp ix))⟩
  · exact tf j x y ⟨sub (cover x ⟨y,xy⟩ ix),sub xy,
      sub (J.symm (cover y ⟨x,J.symm xy⟩ (mt same.mpr ix)))⟩

theorem two_of_three (tf : ∀ x y z, ¬ Tri K x y z) (size : edges K ≤ 3) :
    ∃ f : V → Bool, ∀ i j, K.adj i j → f i ≠ f j :=
  two_of_four tf (.inl (by omega))

/-- The index of one prescribed edge seen by each supported outside
vertex is a proper colouring of the outside, even when several labels
are possible. The bound on an index is needed only on the support. -/
theorem index_colouring (h4 : K4Free K)
    (seen : ∀ v, support K v → ¬ X v →
      ∃ i j, X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j) :
    ∃ g : V → Nat, (∀ v, support K v → ¬ X v → (g v : Int) < edges (cut K X)) ∧
      (∀ u v, ¬ X u → ¬ X v → K.adj u v → g u ≠ g v) := by
  let L := edgeList (cut K X)
  have has (v) (hv : support K v ∧ ¬ X v) :
      ∃ p : Fin L.length, K.adj (L.get p).1 (L.get p).2 ∧
        K.adj v (L.get p).1 ∧ K.adj v (L.get p).2 := by
    obtain ⟨i,j,xi,xj,ij,vi,vj⟩ := seen v hv.1 hv.2
    by_cases lt : i < j
    · have mem : (i,j) ∈ L := mem_edgeList.mpr ⟨⟨ij,xi,xj⟩,lt⟩
      obtain ⟨p,e⟩ := List.mem_iff_get.mp mem
      exact ⟨p,by rw [e]; exact ⟨ij,vi,vj⟩⟩
    · have ne : i ≠ j := fun e => K.loopless j (e ▸ ij)
      have mem : (j,i) ∈ L := mem_edgeList.mpr ⟨⟨K.symm ij,xj,xi⟩,
        Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun h => ne (Fin.ext h.symm))⟩
      obtain ⟨p,e⟩ := List.mem_iff_get.mp mem
      exact ⟨p,by rw [e]; exact ⟨K.symm ij,vj,vi⟩⟩
  let g := fun v => if hv : support K v ∧ ¬ X v then (has v hv).choose.val else 0
  refine ⟨g,?_,?_⟩
  · intro v sv nv
    rw [← edgeList_length]
    simp only [g,dif_pos (show support K v ∧ ¬ X v from ⟨sv,nv⟩)]
    exact Int.ofNat_lt.mpr (has v ⟨sv,nv⟩).choose.isLt
  · intro u v nu nv uv eq
    have a := has u ⟨⟨v,uv⟩,nu⟩
    have b := has v ⟨⟨u,K.symm uv⟩,nv⟩
    have e : a.choose = b.choose := by
      apply Fin.ext
      simpa only [g,dif_pos (show support K u ∧ ¬ X u from ⟨⟨v,uv⟩,nu⟩),
        dif_pos (show support K v ∧ ¬ X v from ⟨⟨u,K.symm uv⟩,nv⟩)] using eq
    have hu := a.choose_spec
    rw [e] at hu
    exact label_independent h4 hu.1 hu.2.1 hu.2.2 b.choose_spec.2.1 b.choose_spec.2.2 uv

theorem four_edges (h4 : K4Free K) (tf : NoTriangle K X) (bad : ¬ Blue K X)
    (seen : ∀ v, support K v → ¬ X v →
      ∃ i j, X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j) :
    4 ≤ edges (cut K X) := by
  apply Classical.byContradiction
  intro small
  have no : ∀ i j k, ¬ Tri (cut K X) i j k :=
    fun i j k t => tf i j k t.1.2.1 t.1.2.2 t.2.1.2.2 (t.mono (cut_sub ..))
  obtain ⟨a,proper⟩ := two_of_three no (by omega)
  obtain ⟨g,bound,sep⟩ := index_colouring h4 seen
  let f := fun i => if X i then (if a i then 1 else 0 : Fin 5)
    else (⟨g i % 3 + 2,by omega⟩ : Fin 5)
  have inside (i j) (xi : X i) (xj : X j) (ij : K.adj i j) :
      f i ≠ f j ∧ cycleBlue (f i) (f j) = true := by
    have h := proper i j ⟨ij,xi,xj⟩
    cases hi : a i <;> cases hj : a j <;>
      simp [hi,hj,xi,xj,f,cycleBlue] at h ⊢
  apply bad
  apply five_blue f _ (fun i j xi xj ij => (inside i j xi xj ij).2)
  intro i j ij
  by_cases xi : X i
  · by_cases xj : X j
    · exact (inside i j xi xj ij).1
    · simp only [f,if_pos xi,if_neg xj]
      split <;> simp [Fin.ext_iff] <;> omega
  by_cases xj : X j
  · simp only [f,if_neg xi,if_pos xj]
    split <;> simp [Fin.ext_iff] <;> omega
  have bi := bound i ⟨j,ij⟩ xi
  have bj := bound j ⟨i,K.symm ij⟩ xj
  have ne := sep i j xi xj ij
  simp only [f,if_neg xi,if_neg xj,ne_eq,Fin.ext_iff]
  omega

end Erdos151.Order67.Failure
