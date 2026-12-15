import Order67G11CoreFacts

/-! At least four core neighbours must be omitted by any independent
retention. Otherwise the spokes can be restored to a good colouring
after removing their centre. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Generalisation12.Luna G12
open scoped Classical

variable {n s : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

private theorem restore_spokes (f : Fin n → Bool) (c : Fin n → Fin n → Bool)
    (hc : GoodEdgeColoring (Q.deleteIncidenceSet v) c)
    (good : ∀ a ∈ Q.neighborFinset v, ∀ b ∈ Q.neighborFinset v, Q.Adj a b →
      f a = f b → f a ≠ c a b) :
    ∃ co, GoodEdgeColoring Q co := by
  let co (a b : Fin n) := if a=v then f b else if b=v then f a else c a b
  have keep (a b : Fin n) (ha : a≠v) (hb : b≠v) : co a b=c a b := by simp [co,ha,hb]
  have root (a b : Fin n) (va : Q.Adj v a) (ab : Q.Adj a b) (vb : Q.Adj v b) :
      ¬ (co v a = co a b ∧ co a b = co b v) := by
    rintro ⟨e,d⟩
    apply good a ((Q.mem_neighborFinset _ _).mpr va) b ((Q.mem_neighborFinset _ _).mpr vb) ab
    · simpa [co,vb.ne.symm] using e.trans d
    · simpa [co,va.ne.symm,vb.ne.symm] using e
  refine ⟨co,?_,?_⟩
  · intro a b
    by_cases ha : a=v <;> by_cases hb : b=v <;> simp [co,ha,hb,hc.1 a b]
  · rintro a b z ab bz za ⟨p,q⟩
    by_cases ha : a=v
    · subst a; exact root b z ab bz za.symm ⟨p,q⟩
    by_cases hb : b=v
    · subst b; exact root z a bz za ab.symm ⟨q,(p.trans q).symm⟩
    by_cases hz : z=v
    · subst z; exact root a b za ab bz.symm ⟨(p.trans q).symm,p⟩
    exact hc.2 a b z (deleteIncidenceSet_adj.mpr ⟨ab,ha,hb⟩)
      (deleteIncidenceSet_adj.mpr ⟨bz,hb,hz⟩) (deleteIncidenceSet_adj.mpr ⟨za,hz,ha⟩)
      ⟨by rwa [keep a b ha hb,keep b z hb hz] at p,by rwa [keep b z hb hz,keep z a hz ha] at q⟩

/-- Without a path of length two, a three-vertex set contains at most
one edge. Its colour fixes the choice of colour for all omitted spokes. -/
private theorem same_colour (B : Finset (Fin n)) (size : B.card ≤ 3)
    (c : Fin n → Fin n → Bool) (symm : ∀ a b, c a b = c b a)
    (no : ¬ ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ z ∧ Q.Adj x y ∧ Q.Adj y z) :
    ∃ p, ∀ x ∈ B, ∀ y ∈ B, Q.Adj x y → c x y = p := by
  by_cases has : ∃ a ∈ B, ∃ b ∈ B, Q.Adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := has
    have same (i j x y : Fin n) (hi : i ∈ B) (hj : j ∈ B) (hy : y ∈ B)
        (ij : Q.Adj i j) (xy : Q.Adj x y) (eq : x=i) : y=j := by
      subst x
      exact Classical.byContradiction fun ne => no ⟨y,hy,i,hi,j,hj,ne,xy.symm,ij⟩
    refine ⟨c a b,?_⟩
    intro x hx y hy xy
    by_cases xa : x=a
    · rw [same a b x y ha hb hy ab xy xa,xa]
    by_cases xb : x=b
    · rw [same b a x y hb ha hy ab.symm xy xb,xb,symm]
    by_cases ya : y=a
    · exact (xb (same a b y x ha hb hx ab xy.symm ya)).elim
    by_cases yb : y=b
    · exact (xa (same b a y x hb ha hx ab.symm xy.symm yb)).elim
    have sub : ({x,y,a,b} : Finset (Fin n)) ⊆ B := by simp [insert_subset_iff,hx,hy,ha,hb]
    have large := card_le_card sub
    simp [xy.ne,xa,xb,ya,yb,ab.ne] at large
    omega
  · exact ⟨false,fun x hx y hy xy => (has ⟨x,hx,y,hy,xy⟩).elim⟩

theorem Critical.unselected_ge_four_of_indep (core : Critical G Q) (hv : v ∈ active Q)
    {I : Finset (Fin n)} (ind : Q.IsIndepSet I) :
    4 ≤ (Q.neighborFinset v \ I).card := by
  let N := Q.neighborFinset v
  let B := N \ I
  by_contra! small
  have size : B.card ≤ 3 := Nat.le_of_lt_succ small
  have lt : (Q.deleteIncidenceSet v).edgeFinset.card < Q.edgeFinset.card := by
    have hE := Q.card_edgeFinset_deleteIncidenceSet v
    have hL := Q.degree_le_card_edgeFinset (v:=v)
    have pos := core.positive v hv
    omega
  obtain ⟨c,hc⟩ := core.minimal _ (Q.deleteIncidenceSet_le v) (by
    convert! lt using 1; congr 3; apply Subsingleton.elim)
  apply core.no
  have inside {x : Fin n} (hx : x ∈ N) (notB : x ∉ B) : x ∈ I :=
    Classical.byContradiction fun h => notB (mem_sdiff.mpr ⟨hx,h⟩)
  have tri {x y z : Fin n} (hx : x ∈ N) (hy : y ∈ N) (hz : z ∈ N)
      (xy : Q.Adj x y) (yz : Q.Adj y z) (xz : Q.Adj x z) : False := by
    have ht := Q.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
    apply core.four _ (ht.insert (a:=v) ?_)
    intro a ha
    exact (Q.mem_neighborFinset _ _).mp (by
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption)
  by_cases path : ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ z ∧ Q.Adj x y ∧ Q.Adj y z
  · obtain ⟨x,hx,y,hy,z,hz,ne,xy,yz⟩ := path
    have eq : B = {x,y,z} := by
      symm
      exact eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hy,hz]) (by simpa [xy.ne,ne,yz.ne] using size)
    have vx := (mem_sdiff.mp hx).1
    have vy := (mem_sdiff.mp hy).1
    have vz := (mem_sdiff.mp hz).1
    have miss (a : Fin n) (ha : a ∈ N) (ai : a ∈ I) (ay : Q.Adj a y) : False := by
      have unique (w : Fin n) (vw : Q.Adj v w) (aw : Q.Adj a w) : w=y := by
        have hw : w ∈ B := mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ _).mpr vw,
          fun hi => ind ai hi aw.ne aw⟩
        rw [eq] at hw
        simp only [mem_insert,mem_singleton] at hw
        rcases hw with rfl|h|rfl
        · exact (tri ha vx vy aw xy ay).elim
        · exact h
        · exact (tri ha vy vz ay yz aw).elim
      obtain ⟨w,u,wu,vw,aw,vu,au⟩ := core.triangles v a ((Q.mem_neighborFinset _ _).mp ha)
      exact wu ((unique w vw aw).trans (unique u vu au).symm)
    let f (a : Fin n) := decide (a=x ∨ a=z)
    have side (a : Fin n) (ha : a ∈ N) (h : f a = false) : a ∈ I ∨ a=y := by
      by_cases aB : a ∈ B
      · rw [eq] at aB
        simp only [mem_insert,mem_singleton] at aB
        simp [f] at h
        exact Or.inr ((aB.resolve_left h.1).resolve_right h.2)
      exact Or.inl (inside ha aB)
    apply restore_spokes (v:=v) f c hc
    intro a ha b hb ab same
    by_cases h : f a = false
    · rcases side a ha h with ai|rfl <;> rcases side b hb (same ▸ h) with bi|rfl
      · exact (ind ai bi ab.ne ab).elim
      · exact (miss a ha ai ab).elim
      · exact (miss b hb bi ab.symm).elim
      · exact (ab.ne rfl).elim
    · have h' : f b ≠ false := same ▸ h
      have side' (i : Fin n) (hi : f i ≠ false) : i = x ∨ i = z :=
        of_decide_eq_true (Bool.eq_true_of_not_eq_false hi)
      have ha' := side' a h
      have hb' := side' b h'
      have nxz := tri vx vy vz xy yz
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
      · exact (ab.ne rfl).elim
      · exact (nxz ab).elim
      · exact (nxz ab.symm).elim
      · exact (ab.ne rfl).elim
  · obtain ⟨p,mono⟩ := same_colour B size c hc.1 path
    let f (a : Fin n) := if a ∈ B then !p else p
    apply restore_spokes (v:=v) f c hc
    intro a ha b hb ab same
    by_cases aB : a ∈ B <;> by_cases bB : b ∈ B
    · rw [mono a aB b bB ab]
      cases p <;> simp [f,aB]
    · cases p <;> simp [f,aB,bB] at same
    · cases p <;> simp [f,aB,bB] at same
    · exact (ind (inside ha aB) (inside hb bB) ab.ne ab).elim

theorem Critical.unselected_ge_four (core : Critical G Q) (hv : v ∈ active Q)
    (X : SharedRoot G v s) : 4 ≤ (Q.neighborFinset v \ X.I).card := by
  apply core.unselected_ge_four_of_indep hv
  rw [X.image_eq]
  intro x hx y hy ne xy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  exact X.ind hi hj (fun e => ne (congrArg X.e e)) (X.sub (core.sub xy).1)

theorem Critical.cover_ge_four (core : Critical G Q) (hv : v ∈ active Q) (X : SharedRoot G v s) :
    4 ≤ G.degree v - bareDegree G v - X.I.card := by
  have near : X.I ⊆ markedNbrs G v :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,X.selected x hx⟩
  have sub : Q.neighborFinset v ⊆ markedNbrs G v :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,core.sub ((Q.mem_neighborFinset _ _).mp hx)⟩
  have bound := (core.unselected_ge_four hv X).trans (card_le_card (sdiff_subset_sdiff sub (Subset.refl X.I)))
  rw [card_sdiff_of_subset near] at bound
  rw [original_partition G v,Nat.add_sub_cancel_left]
  exact bound

#print axioms Critical.unselected_ge_four_of_indep
#print axioms Critical.unselected_ge_four
#print axioms Critical.cover_ge_four

end Erdos151.Order67.G11Core
