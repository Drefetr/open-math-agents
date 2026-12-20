import order67_lean.private41.TwoQuad
import order67_lean.private41.Joint

/-! The remaining ten-group configuration at seven positions.
Count charges on the base and at the members of the four in one
comparison before minimising cross edges. -/
namespace Erdos151.Order67.Private41.OneQuad
open Reduction Exterior41 Eighteen

variable {F M : Host} {A W L : Set67} {D : V → Set67} {x y : V}

/-- There is a common choice of the four and of the retained triples.
The centre can depend on the triple. -/
structure Residue (M : Host) (A W : Set67) (D : V → Set67) (x : V) (L : Set67) : Prop where
  candidate : Candidate M A W D
  ten : count A = 10
  seven : count W = 7
  shape : ExactShape A D 3 1 10
  quad : A x
  size : count (D x) = 4
  cases : (edges (cut M W) = 8 ∧ 5 ≤ count L) ∨ (edges (cut M W) = 9 ∧ 7 ≤ count L)
  triple : ∀ i, L i → A i ∧ count (D i) = 3
  masks : ∀ i, L i → ∀ p, W p ∨ D x p → into M (D i) p ≤ 1
  centre : ∀ i, L i → ∃ r, W r ∧ (∀ p, D i p → ¬ M.adj p r) ∧ into M W r = 3
  minCost : 3 ≤ cost M W (D x)
  tightQuad : cost M W (D x) = 3 →
    let S := fun i => W i ∧ into M (D x) i ≤ 1
    count S = 4 ∧ 3 ≤ edges (cut M S)
  costW : cost M W (D x) ≤ 21 - 2 * edges (cut M W)
  costAll : 2 * cost M W (D x) + 2 * edges (cut M W) ≤ (count L : Int) + 17

def Test : Prop :=
  ∀ {M : Host} {A W : Set67} {D : V → Set67} {x : V} {L : Set67},
    Residue M A W D x L → False

private theorem baseEqual (s : Sub M F) (fix : Fixed F M W) :
    cut M W = cut F W :=
  Graph.ext (fun _ _ h => ⟨s h.1,h.2⟩) (fun _ _ h => ⟨fix _ _ h.2.1 h.1,h.2⟩)

private theorem keepDegree (s : Sub M F) (fix : Fixed F M W) (B : Set67) (w : W x) :
    into M B x = into F B x :=
  Nat.le_antisymm (into_mono s _ _) (count_mono fun _ h => ⟨h.1,fix _ _ w h.2⟩)

private theorem lowerEdges (f : Family F A W D) (a : count A = 10) (z : count W = 7) :
    6 ≤ edges (cut F W) := by
  have top (S) (sub : ∀ i, S i → W i) (ind : Independent F S) : count S ≤ 3 := by
    have := f.base S sub ind
    omega
  by_cases ge : ∀ i, W i → 2 ≤ into F W i
  · have := edgeAtLeast ge
    omega
  obtain ⟨i,fail⟩ := Classical.not_forall.mp ge
  obtain ⟨wi,l⟩ := Classical.not_imp.mp fail
  have lo (u) (wu : W u) : 1 ≤ into F W u := by
    have := degree3 f.tf top wu
    omega
  have := lo i wi
  have := remote_count F wi
  have := edgeAtLeast (k := 2) (W := remote F W i) (F := F)
    (fun j h => by have := degree2 f.tf (remote_bound top wi) h; omega)
  have s := sumIntoMin lo (fun j => W j ∧ F.adj i j) (fun _ h => h.1)
  change (into F W i : Int) * 1 ≤ _ at s
  have := remoteEdges f.tf wi
  omega

/-- All contacts into the four, measured from W, count against its
own members' charges when the other groups are tested. -/
private theorem spent (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (ax : A x) (q : count (D x) = 4) :
    over A (fun i => cost F (D x) (D i)) + cost F W (D x) ≤ 5 := by
  have raw : (count W : Int) + cost F W (D x) ≤ over W (fun i => (into F (D x) i : Int)) := by
    unfold cost over
    rw [← indicator,← total_add]
    apply total_le
    intro y
    by_cases wy : W y
    · have pos := saturatedExchange f ax (by omega) (S := fun i => i = y)
        (R := fun i => D x i ∧ F.adj y i) (fun _ e => e.symm ▸ wy)
        (by rintro _ _ rfl rfl; exact F.loopless _) (fun _ _ e h t => ⟨h,e ▸ t⟩)
      rw [count_singleton] at pos
      change 1 ≤ into F (D x) y at pos
      simp only [keep,if_pos wy]
      omega
    · simp [keep,wy]
  rw [swap] at raw
  have top : over A (fun i => cost F (D x) (D i)) + over (D x) (fun i => (into F W i : Int)) ≤
      (count (D x) : Int) * 3 := by
    unfold cost over
    simp only [take_out]
    rw [transpose, ← total_keep, ← total_add]
    apply total_le
    intro y
    have u := charge f y
    by_cases dy : D x y
    · simp only [keep,if_pos dy]
      simp only [over,keep] at u
      omega
    · simp [keep,dy]
  omega

private theorem separate {U : Set67} (t : count (D y) = 3)
    (h : cost F U (D y) ≤ 0) (p : V) (u : U p) : into F (D y) p ≤ 1 := by
  obtain ⟨T,ss,s,oneT⟩ := extract_masks (B := D y) (F := F) (W := U) (by omega)
  have eq : T = D y := by
    funext j
    exact propext ⟨ss j,fun hj => Classical.byContradiction fun no =>
      (show ¬ count T < count (D y) by omega) (count_lt ss hj no)⟩
  subst T
  exact oneT p u

/-- At cost three, four single hits and three double hits are forced.
The latter represent three distinct edges among the former. -/
private theorem tightBase (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (ax : A x) (q : count (D x) = 4) (c : cost F W (D x) = 3) :
    let S := fun i => W i ∧ into F (D x) i ≤ 1
    count S = 4 ∧ 3 ≤ edges (cut F S) := by
  let S := fun i => W i ∧ into F (D x) i ≤ 1
  let T := fun i => W i ∧ 1 < into F (D x) i
  have full : count A + count (D x) = 14 := by omega
  have ns : count S = 4 := by
    have up : count S ≤ count (D x) := saturatedSingles f ax full
    have lo : (count W : Int) ≤ count S + cost F W (D x) := keep_single_cost F W (D x)
    omega
  have nt : 3 ≤ count T := by
    have cov := count_cover_le (U := W) (S := S) (T := T) (fun i h => by
      by_cases le : into F (D x) i ≤ 1
      · exact .inl ⟨h,le⟩
      · exact .inr ⟨h,Nat.lt_of_not_ge le⟩)
    omega
  have big (i) (hi : T i) : W i ∧ into F (D x) i = 2 := by
    have le (j) (_ : W j) : keep (T j) 1 ≤ max 0 ((into F (D x) j : Int) - 1) := by
      unfold keep
      split
      · have := (show T j by assumption).2
        omega
      · omega
    have eq : over W (fun j => keep (T j) 1) = count T := by
      rw [← indicator]
      apply total_congr
      intro j
      by_cases w : W j <;> simp [keep,T,w]
    have h := tight le (by rw [eq]; change cost F W (D x) ≤ _; omega) i hi.1
    rw [show keep (T i) 1 = 1 by simp [keep,hi]] at h
    exact ⟨hi.1,by omega⟩
  have e := Quad.distinctEdges f ax full (S := S) (fun _ h => h) (by omega) big
  exact ⟨ns,Int.le_trans (Int.ofNat_le.mpr nt) e⟩

theorem reduce (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (shape : ExactShape A D 3 1 10) : ∃ M x L, Residue M A W D x L := by
  obtain ⟨I,J,ij,ja,bi,nj,quads,triples,_⟩ := show ExactShape A D 3 1 10 from shape
  obtain ⟨x,ix⟩ := pick (S := I) (by omega)
  have ax := ja x (ij x ix)
  have q : count (D x) = 4 := quads x ix
  let L := fun i => J i ∧ ¬ I i ∧ cost F W (D i) + cost F (D x) (D i) ≤ 0
  have tl (i) (h : L i) : A i ∧ count (D i) = 3 := ⟨ja i h.1,triples i h.1 h.2.1⟩
  have sum : (count J : Int) + cost F W (D x) ≤ (count I : Int) + count L +
      over A (fun i => cost F W (D i)) + over A (fun i => cost F (D x) (D i)) := by
    have eq : cost F W (D x) = total (fun i => keep (i = x) (cost F W (D x))) := by
      rw [total_keep,count_singleton]
      simp
    rw [eq,← indicator,← indicator,← indicator]
    unfold over
    rw [← total_add,← total_add,← total_add,← total_add]
    apply total_le
    intro i
    have nn := cost_nonneg F W (D i)
    have mm := cost_nonneg F (D x) (D i)
    by_cases same : i = x
    · subst i
      simp [keep,ij x ix,ix,L,ax]
      omega
    by_cases ji : J i
    · have ni : ¬ I i := fun h => same (one (Nat.le_of_eq bi) h ix)
      simp [keep,same,ji,ja i ji,L,ni]
      split <;> omega
    · have ni : ¬ I i := fun t => ji (ij i t)
      by_cases ai : A i <;> simp [keep,same,ji,ni,ai,L] <;> omega
  have hi := charges f
  rw [deficit_eq,a,z] at hi
  have s := spent f a z ax q
  have c := saturatedCost f ax (by omega)
  have l := lowerEdges f a z
  have qmax : cost F W (D x) ≤ over A (fun i => cost F W (D i)) := by
    have eq : cost F W (D x) = total (fun i => keep (i = x) (cost F W (D x))) := by
      rw [total_keep,count_singleton]
      simp
    rw [eq]
    apply total_le
    intro i
    by_cases e : i = x
    · subst i
      simp [keep,ax]
    · have := cost_nonneg F W (D i)
      by_cases ai : A i <;> simp [keep,e,ai,this]
  have countBound : 2 * cost F W (D x) + 2 * edges (cut F W) ≤ (count L : Int) + 17 := by omega
  have sep (i) (h : L i) (p : V) (u : W p ∨ D x p) : into F (D i) p ≤ 1 := by
    have := cost_nonneg F W (D i)
    have := cost_nonneg F (D x) (D i)
    have := h.2.2
    exact u.elim (separate (tl i h).2 (by omega) p) (separate (tl i h).2 (by omega) p)
  have centres (i) (h : L i) : ∃ r, W r ∧ (∀ p, D i p → ¬ F.adj p r) ∧ into F W r = 3 := by
    have := cost_nonneg F (D x) (D i)
    have := h.2.2
    exact TwoQuad.centre f a z (tl i h).1 (tl i h).2 (by omega)
  have lo : 8 ≤ edges (cut F W) := by
    apply Int.le_of_not_gt
    intro small
    obtain ⟨i,li⟩ := pick (S := L) (by omega)
    obtain ⟨r,wr,miss,d⟩ := centres i li
    have eq := (TwoQuad.centreEdges f a z wr d (by omega)).1
    exact TwoQuad.ZeroPair.impossible ⟨f,a,z,eq,ax,(tl i li).1,q,(tl i li).2,wr,d,miss,sep i li⟩
  obtain ⟨M,le,fix,cand⟩ := minimisePairs f
  have keepCost : cost M W (D x) = cost F W (D x) := by
    unfold cost over
    apply total_congr
    intro i
    by_cases wi : W i
    · simp only [keepDegree le fix (D x) wi]
    · simp [keep,wi]
  refine ⟨M,x,L,cand,a,z,shape,ax,q,?_,tl,?_,?_,?_,?_,?_,?_⟩
  · rw [baseEqual le fix]
    omega
  · intro i li p h
    exact Nat.le_trans (into_mono le _ _) (sep i li p h)
  · intro i li
    obtain ⟨r,wr,miss,d⟩ := centres i li
    exact ⟨r,wr,fun p h e => miss p h (le e),(keepDegree le fix _ wr).trans d⟩
  · rw [keepCost]
    omega
  · intro eq
    rw [keepCost] at eq
    let S := fun i => W i ∧ into F (D x) i ≤ 1
    have fixed : Fixed F M S := fun i j h => fix i j h.1
    have same : (fun i => W i ∧ into M (D x) i ≤ 1) = S := by
      funext i
      by_cases wi : W i
      · simp [S,wi,keepDegree le fix _ wi]
      · simp [S,wi]
    dsimp only
    rw [same,baseEqual le fixed]
    exact tightBase f a z ax q eq
  · rw [baseEqual le fix,keepCost]
    omega
  · rw [baseEqual le fix,keepCost]
    exact countBound

theorem excludes (test : Test) : Excludes 10 7 3 [(1,10)] := by
  intro F A W D f a z b n mem shape
  simp at mem
  obtain ⟨rfl,rfl⟩ := mem
  obtain ⟨_,_,_,res⟩ := reduce f a z shape
  exact test res

end Erdos151.Order67.Private41.OneQuad
