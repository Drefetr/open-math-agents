import GroupProfile

/-!
The use of a single support avoiding all contaminated tags simplifies
the projection in the paper. Only W and class zero require a separate
insertion guard in the final near. All rows share the same near.
-/
namespace Price58.Grouped

open Finset Graph

variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ} {D : Design V h}
variable (P : Grouped D U C) {K : Graph U} {E : Finset (U × U)}

structure Clean (P : Grouped D U C) (E : Finset (U × U)) (t : Finset V) (i : V) : Prop where
  a : D.A t
  away : Disjoint t (damage P.tag E)
  hi : i ∈ D.S
  home : D.home i ∈ t
  unique : ∀ j ∈ D.S, D.home j ∈ t → j = i

theorem chooseClean (bound : E.card ≤ h) : ∃ t i, P.Clean E t i := by
  obtain ⟨t,ht,dis,i,hi,home,uniq⟩ := D.avoid (damage P.tag E) (damage_card bound)
  exact ⟨t,i,ht,dis,hi,home,uniq⟩

namespace Clean

variable {P} {t : Finset V} {i : V}

theorem size (a : P.Clean E t i) : (t.biUnion P.cls).card + P.k = C := by
  have one : (active D t).card = 1 := by
    apply card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    simp only [active, mem_filter, mem_singleton]
    exact ⟨fun hj => a.unique j hj.1 hj.2, fun eq => eq.symm ▸ And.intro a.hi a.home⟩
  simpa [one] using P.a_size a.a

theorem layer (a : P.Clean E t i) (changes : P.H.Covers K E)
    {x : U} (hx : x ∈ P.layer i) (y : U) : P.H.adj x y ↔ K.adj x y :=
  changes.clean (tag := P.tag) (by rw [P.layer_tag i a.hi x hx]
                                   exact disjoint_left.mp a.away a.home) y

theorem classes (a : P.Clean E t i) {x : U} (hx : x ∈ t.biUnion P.cls) :
    P.tag x ∉ damage P.tag E := by
  obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hx
  rw [P.cls_tag j x mem]
  exact disjoint_left.mp a.away hj

/-- Append an intact layer witness of size k or k+1, possibly using core points. -/
theorem append (a : P.Clean E t i) (changes : P.H.Covers K E)
    {B : Finset U} (inLayer : B ⊆ P.M ∪ P.layer i) (free : K.Free B) :
    K.Free (t.biUnion P.cls ∪ B) ∧
    (t.biUnion P.cls ∪ B).card = (t.biUnion P.cls).card + B.card := by
  constructor
  · refine (changes.cleanFree (P.a_free t a.a) (fun _ => a.classes)).union free ?_
    intro x hx y hy e
    exact P.a_cross t a.a i a.hi a.home x hx y (inLayer hy)
      ((changes.clean (a.classes hx) y).mpr e)
  · exact card_union_of_disjoint (Disjoint.mono_right inLayer (P.layer_classes i a.hi t))

theorem links (a : P.Clean E t i) (bound : E.card ≤ h) (changes : P.H.Covers K E)
    (tri : K.TriangleFree) (cap : K.Cap C) :
    ∀ x y, P.link x y → (P.H.adj x y ↔ K.adj x y) := by
  intro x y link
  by_cases old : P.H.adj x y
  · refine iff_of_true old ?_
    by_contra del
    obtain ⟨Z,big,good⟩ := P.witness i a.hi x y link old
    have away (z : U) (hz : z ∈ Z) : z ≠ x ∧ z ≠ y :=
      ⟨(good z hz).1, (good z hz).2.1⟩
    obtain ⟨z,hz,xz,yz⟩ := changes.legs bound (fun eq => del (eq.mp old)) big away
    obtain ⟨_,_,hx,hy,B,bl,bm,sz,sole⟩ := good z hz
    have free3 : K.Free {x,y,z} := by
      have cx : ¬ K.adj x z := fun e => hx (xz.mpr e)
      have cy : ¬ K.adj y z := fun e => hy (yz.mpr e)
      intro u hu v hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
      all_goals first | exact K.loop _ | assumption | intro e; have := K.symm e; contradiction
    have fb : K.Free B := by
      intro u hu v hv e
      exact sole u hu v (mem_union_left _ hv) ((a.layer changes (bl hu) v).mpr e)
    have free : K.Free (B ∪ {x,y,z}) := by
      refine fb.union free3 ?_
      intro u hu v hv e
      exact sole u hu v (mem_union_right _ hv) ((a.layer changes (bl hu) v).mpr e)
    obtain ⟨allFree,total⟩ := a.append changes
      (union_subset (bl.trans (subset_union_right)) (bm.trans (subset_union_left))) free
    have upper := cap _ allFree
    rw [total,sz] at upper
    have := a.size
    omega
  · exact iff_of_false old (changes.block bound tri (P.opposite x y link old))

/-- The layer response forces a row to touch the classes of any intact
special support. The chosen support is common to all candidate rows. -/
theorem represented (a : P.Clean E t i) (bound : E.card ≤ h) (changes : P.H.Covers K E)
    (tri : K.TriangleFree) (cap : K.Cap C) {R : Finset U} (cand : K.Candidate C R) :
    ∃ u ∈ R, u ∈ t.biUnion P.cls := by
  obtain ⟨B,inside,sizeB,fb,apart⟩ := P.response i a.hi K tri
    (fun _ hx y _ => a.layer changes hx y) (a.links bound changes tri cap)
    (R ∩ (P.M ∪ P.layer i)) inter_subset_right (cand.1.mono inter_subset_left)
  have d : Disjoint R B := disjoint_left.mpr (fun _ hu hb =>
    disjoint_left.mp apart (mem_inter.mpr ⟨hu,inside hb⟩) hb)
  by_contra miss
  have dc : Disjoint R (t.biUnion P.cls) :=
    disjoint_left.mpr (fun x hx hy => miss ⟨x,hx,hy⟩)
  obtain ⟨free,sz⟩ := a.append changes inside fb
  have bad := cand.2 _ free (disjoint_union_right.mpr ⟨dc,d⟩)
  rw [sz,sizeB,a.size] at bad
  exact Nat.lt_irrefl _ bad

end Clean

/-- A row cannot meet any outside class whose tag avoided the edits.
Its point would still have C neighbours, now necessarily independent. -/
theorem no_outside (changes : P.H.Covers K E) (tri : K.TriangleFree)
    {R : Finset U} (cand : K.Candidate C R) {j : V} (outside : j ∉ D.S)
    (clean : j ∉ damage P.tag E) : Disjoint R (P.cls j) := by
  refine disjoint_left.mpr ?_
  intro u hu hclass
  obtain ⟨B,sz,all⟩ := P.outside_neighbours outside hclass
  have free : P.tag u ∉ damage P.tag E := by rw [P.cls_tag j u hclass]; exact clean
  have legs (x : U) (hx : x ∈ B) : K.adj u x := (changes.clean free x).mp (all x hx)
  have fb : K.Free B := fun x hx y hy => tri (legs x hx) (legs y hy)
  have dr : Disjoint R B := disjoint_left.mpr fun x hr hb => cand.1 u hu x hr (legs x hb)
  exact Nat.lt_irrefl C (sz ▸ cand.2 _ fb dr)

/-- In particular each row has a clean contact over S.  This one contact
alone excludes the entire class zero and all of W. -/
theorem avoids_zero (bound : E.card ≤ h) (changes : P.H.Covers K E) (tri : K.TriangleFree)
    (cap : K.Cap C) {R : Finset U} (cand : K.Candidate C R) :
    Disjoint R (P.cls D.zero ∪ P.W) := by
  obtain ⟨t,i,a⟩ := P.chooseClean bound
  obtain ⟨u,hu,inClass⟩ := a.represented bound changes tri cap cand
  obtain ⟨j,hj,same⟩ := mem_biUnion.mp inClass
  have sj : j ∈ D.S := by
    by_contra bad
    exact disjoint_left.mp (P.no_outside changes tri cand bad
      (disjoint_left.mp a.away hj)) hu same
  have hz : D.zero ∈ D.N j := (D.symmetric ..).mpr (by rw [D.origin]; exact sj)
  refine disjoint_left.mpr ?_
  intro v hv hh
  apply cand.1 u hu v hv
  apply (changes.clean (a.classes inClass) v).mp
  rcases mem_union.mp hh with h0|hw
  · exact P.cls_edges j _ hz u same v h0
  · exact P.sees_W j sj u same v hw

/-- A single near missed by *every* candidate at once. No assumption of
different or disjoint rows and no preselected graph on new sites. -/
theorem common_near (bound : E.card ≤ h) (changes : P.H.Covers K E)
    (tri : K.TriangleFree) (cap : K.Cap C) :
    ∃ T : Finset U, K.Free T ∧ T.card + 1 = C ∧
      ∀ R : Finset U, K.Candidate C R → Disjoint R T := by
  obtain ⟨t,b,away,ds⟩ := D.near ((damage P.tag E).erase D.zero)
    (card_erase_le.trans (damage_card bound)) (notMem_erase _ _)
  have clean (j : V) (hj : j ∈ t) (ne : j ≠ D.zero) : j ∉ damage P.tag E :=
    fun e => disjoint_left.mp away hj (mem_erase.mpr ⟨ne,e⟩)
  let T := t.biUnion P.cls ∪ P.W
  have either (u : U) (hu : u ∈ T) :
      u ∈ P.cls D.zero ∪ P.W ∨ P.tag u ∉ damage P.tag E := by
    rcases mem_union.mp hu with hc|hw
    · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hc
      by_cases ne : j = D.zero
      · exact Or.inl (mem_union_left _ (ne ▸ hx))
      · exact Or.inr (by rw [P.cls_tag j u hx]; exact clean j hj ne)
    · exact Or.inl (mem_union_right _ hw)
  refine ⟨T,?_,P.b_size b,?_⟩
  · intro x hx y hy edge
    apply P.b_free t b x hx y hy
    rcases either x hx with guard|fresh
    · rcases either y hy with guard'|fresh'
      · by_cases eq : x = y
        · exact False.elim (K.loop _ (eq ▸ edge))
        · exact False.elim (changes.block bound tri (P.guards x guard y guard' eq) edge)
      · exact P.H.symm ((changes.clean fresh' x).mpr (K.symm edge))
    · exact (changes.clean fresh y).mpr edge
  · intro R cand
    have avoids := P.avoids_zero bound changes tri cap cand
    refine disjoint_left.mpr ?_
    intro x hx hit
    rcases mem_union.mp hit with hc|hw
    · obtain ⟨j,hj,hu⟩ := mem_biUnion.mp hc
      by_cases eq : j = D.zero
      · exact disjoint_left.mp avoids hx (mem_union_left _ (eq ▸ hu))
      · exact disjoint_left.mp (P.no_outside changes tri cand
          (disjoint_left.mp ds hj) (clean j hj eq)) hx hu
    · exact disjoint_left.mp avoids hx (mem_union_right _ hw)

/-- The upper bound on gain after arbitrary changes of at most h old pairs.
Only one final old graph is used, including when the rows are reselected. -/
theorem no_triple {K : Graph U} (cheap : P.H.Affordable K h)
    (L : Graph (Fin 3)) (row : Fin 3 → Finset U) : ¬ K.Extension C L row := by
  intro ext
  obtain ⟨E,bound,changes⟩ := cheap
  obtain ⟨_,free,size,miss⟩ := P.common_near bound changes ext.old ext.cap
  have clique (i j : Fin 3) (ne : i ≠ j) : L.adj i j :=
    ext.forced ne free size.ge (miss _ (ext.candidate i)) (miss _ (ext.candidate j))
  exact ext.sites (clique 0 1 (by decide)) (clique 0 2 (by decide)) (clique 1 2 (by decide))

end Price58.Grouped
