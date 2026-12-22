import order67_lean.master.PathSixteen

namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41 PathRank
open scoped Classical
variable {H : Host} {w x y z : V} {c : Paint}

def EqualPair (H : Host) (x y z : V) :=
  ∃ c, Good H c ∧ c x y = c y z

theorem EqualPair.flip (h : EqualPair H x y z) : EqualPair H z y x := by
  obtain ⟨c,g,s⟩ := h
  exact ⟨c,g,(g.1 z y).trans (s.symm.trans (g.1 x y))⟩

theorem EqualPair.blue (h : EqualPair H x y z) (xy : H.adj x y) (yz : H.adj y z)
    (xz : ¬ H.adj x z) : Blue H (pathSet x y z) := by
  obtain ⟨c,g,eq⟩ := h
  apply (PathCore.blue_iff_red xy yz xz).mpr
  cases e : c y z
  · exact ⟨_,g,eq.trans e,e⟩
  refine ⟨fun i j => !c i j,⟨fun i j => congrArg Bool.not (g.1 i j),?_⟩,
    by simp [eq,e],by simp [e]⟩
  rintro i j l ij jl li ⟨r,s⟩
  exact g.2 _ _ _ ij jl li ⟨by simpa using r,by simpa using s⟩

theorem placed (k : K4Free H) (p : RowPlacement H w x y z) : EqualPair H x y z := by
  obtain ⟨S,r,g,sub,_,data,eq⟩ := p
  exact ⟨_,data.good (fun i j t a b c => k w i j t (sub i a) (sub j b) (sub t c)),eq⟩

private theorem changeEdge (g : Good H c) (ne : x ≠ z) (yz : H.adj y z)
    (eq : c x y = true) (safe : ∀ i, H.adj z i → H.adj y i → c z i = false) :
    EqualPair H x y z := by
  let E := fun i j => (i = y ∧ j = z) ∨ (i = z ∧ j = y)
  let f : Paint := fun i j => if E i j then true else c i j
  have sym (i j) : f i j = f j i := by
    simp only [f,g.1 i j,show E i j ↔ E j i by unfold E;grind]
  have ny : y ≠ z := fun e => H.loopless _ (e ▸ yz)
  have fixed : f y z = true := if_pos (.inl ⟨rfl,rfl⟩)
  have kept : f x y = true := by simp [f,E,eq,ne,ny]
  have turn (i j t) (ij : H.adj i j) (it : H.adj i t) (jt : H.adj j t)
      (edge : E i j) (r : f i j = f j t) (s : f i j = f i t) : False := by
    have ni : t ≠ i := fun e => H.loopless _ (e ▸ it)
    have nj : t ≠ j := fun e => H.loopless _ (e ▸ jt)
    rcases edge with ⟨a,b⟩|⟨a,b⟩ <;> subst i <;> subst j
    · have e : f z t = false := by simp [f,E,ni,nj,safe t jt it]
      exact Bool.noConfusion (fixed.symm.trans (r.trans e))
    have e : f z t = false := by simp [f,E,ni,nj,safe t it jt]
    exact Bool.noConfusion (fixed.symm.trans ((sym y z).trans (s.trans e)))
  refine ⟨f,⟨sym,?_⟩,kept.trans fixed.symm⟩
  rintro i j t ij jt ti ⟨a,b⟩
  by_cases p : E i j
  · exact turn i j t ij (H.symm ti) jt p a ((a.trans b).trans (sym t i))
  by_cases q : E j t
  · exact turn j t i jt (H.symm ij) ti q b (a.symm.trans (sym i j))
  by_cases r : E t i
  · exact turn t i j ti (H.symm jt) ij r (a.trans b).symm (b.symm.trans (sym j t))
  exact g.2 i j t ij jt ti (by simpa [f,p,q,r] using And.intro a b)


theorem joined (k : K4Free H) (small : count (residual H w) ≤ 7)
    (wx : H.adj w x) (wy : H.adj w y) (rz : residual H w z)
    (yz : H.adj y z) (ne : x ≠ z) : EqualPair H x y z := by
  by_cases common : ∃ i, residual H w i ∧ H.adj z i ∧ H.adj i y
  · obtain ⟨i,ri,zi,iy⟩ := common
    obtain ⟨h,r,m⟩ := force k small rz ri zi
    have on : headCross H h z y = true := decide_eq_true ⟨i,m,iy⟩
    exact placed k (r.placement k (x := x) (y := y) (z := z)
      (by simp [stitch,wx,wy,rz.2.2,on]))
  obtain ⟨h,r,nil⟩ := nohead k small rz
  have good := (r.rows k).good (fun i j l => k w i j l)
  apply changeEdge good ne yz (by simp [stitch,wx,wy])
  intro i zi yi
  have hit : H.adj w i := Classical.byContradiction fun no =>
    common ⟨i,⟨⟨z,H.symm zi⟩,fun eq => rz.2.2 (eq ▸ H.symm zi),no⟩,zi,H.symm yi⟩
  simp [stitch,rz.2.2,hit,headCross,nil]

private theorem spokes (k : K4Free H) (small : count (residual H w) ≤ 7)
    (bad : ¬NoTriangle H (residual H w)) :
    ∃ c, Good H c ∧ ∀ i, H.adj w i → c w i = false := by
  have nonempty : ∃ i, residual H w i := Classical.byContradiction fun no =>
    bad (fun i _ _ hi => (no ⟨i,hi⟩).elim)
  obtain ⟨i,ri⟩ := nonempty
  obtain ⟨h,r,_⟩ := nohead k small ri
  let g : Paint := fun t j => if t = w then false else headCross H h t j
  have rules : RowRules H (H.adj w) (headColour h) g := by
    refine ⟨r.inner,?_,?_⟩
    · intro i j t wi wj wt tri
      by_cases e : t = w
      · simp [g,e]
      simpa only [g,if_neg e] using (r.rows k).disjoint i j t wi wj wt tri
    intro i j s wi wj ws tri
    have ni : i ≠ w := fun e => wj (e ▸ tri.1)
    have nj : j ≠ w := fun e => wi (e ▸ H.symm tri.1)
    simpa only [g,if_neg ni,if_neg nj] using (r.rows k).mixed i j s wi wj ws tri
  exact ⟨_,rules.good (fun i j l => k w i j l),fun i wi => by
    simp [stitch,g,H.loopless,wi]⟩

theorem endpoint (k : K4Free H) (small : count (residual H x) ≤ 7)
    (bad : ¬ NoTriangle H (residual H x)) (xy : H.adj x y) (ne : x ≠ z) : EqualPair H x y z := by
  obtain ⟨c,g,s⟩ := spokes k small bad
  cases e : c y z
  · exact ⟨c,g,(s y xy).trans e.symm⟩
  exact (changeEdge g ne.symm (H.symm xy) ((g.1 z y).trans e) (fun i a _ => s i a)).flip

theorem middle (k : K4Free H) (small : count (residual H y) ≤ 7)
    (bad : ¬ NoTriangle H (residual H y)) (xy : H.adj x y) (yz : H.adj y z) :
    EqualPair H x y z := by
  obtain ⟨c,g,s⟩ := spokes k small bad
  exact ⟨c,g,(g.1 x y).trans ((s x (H.symm xy)).trans (s z yz).symm)⟩

end Erdos151.Order67.Master.Heads
