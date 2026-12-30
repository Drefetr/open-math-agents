import Rows
namespace Erdos151.Closure127.Mixed
open Erdos151.Return78 Erdos151.JointRepair Erdos151.Closure127.Two

variable {V : Type} {G : Graph V} {h x y z a b c d e g : V} {n cap : Nat}
    {A B C : BlockRow V}

def Touch (a x y : V) := a = x ∨ a = y
def Line (a b x y : V) := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem missTwo (t : Trio G h A B C) (f : Failure G n cap)
    (ha : a ∈ six A B C) (hb : b ∈ six A B C) :
    ∃ x ∈ six A B C, ∃ y ∈ six A B C, ∃ z, ¬ All A B C z ∧ Triangle G x y z ∧
      ¬ Touch a x y ∧ ¬ Touch b x y := by
  apply Classical.byContradiction
  intro no
  let owner := fun i : Fin 2 => if i.val = 0 then a else b
  have lo : AtLeast (All A B C) 21 := by
    refine isolated f (t.cut f) (d := 4) owner (by intro i; unfold owner; split <;> assumption)
      ?_ (by simp [six,four]) (.inr rfl)
    intro i hi j hj w dw tri
    by_cases m : Touch a i j
    · exact ⟨0,m⟩
    by_cases k : Touch b i j
    · exact ⟨1,k⟩
    exact False.elim (no ⟨i,hi,j,hj,w,dw,tri,m,k⟩)
  have w := accounting t f lo
  unfold weight at w
  split at w <;> split at w <;> split at w <;> omega

theorem route (t : Trio G h A B C) (hx : x ∈ six A B C) (hy : y ∈ six A B C)
    (dz : ¬ All A B C z) (tri : Triangle G x y z) :
    (Hit G A B x y ∨ Hit G A B y x) ∨ (Hit G A C x y ∨ Hit G A C y x) ∨
    (Hit G B C x y ∨ Hit G B C y x) := by
  have ij : ¬ Both A B z := fun m => dz (.inl m)
  have ik : ¬ Both A C z := fun m => dz (m.elim (fun i => .inl (.inl i)) Or.inr)
  have jk : ¬ Both B C z := fun m => dz (m.elim (fun i => .inl (.inr i)) Or.inr)
  rcases sixMem.mp hx with (i|i)|i <;> rcases sixMem.mp hy with (j|j)|j
  · exact False.elim (t.a.noPair i j (fun m => ij (.inl m)) tri)
  · exact .inl (.inl ⟨i,j,z,ij,tri⟩)
  · exact .inr (.inl (.inl ⟨i,j,z,ik,tri⟩))
  · exact .inl (.inr ⟨j,i,z,ij,swapTri tri⟩)
  · exact False.elim (t.b.noPair i j (fun m => ij (.inr m)) tri)
  · exact .inr (.inr (.inl ⟨i,j,z,jk,tri⟩))
  · exact .inr (.inl (.inr ⟨j,i,z,ik,swapTri tri⟩))
  · exact .inr (.inr (.inr ⟨j,i,z,jk,swapTri tri⟩))
  · exact False.elim (t.c.noPair i j (fun m => dz (.inr m)) tri)

theorem Unique.line (s : Unique G A B) (m : Hit G A B a b)
    (e : Hit G A B x y ∨ Hit G A B y x) : Line a b x y :=
  e.elim (fun i => .inl (s m i)) (fun i => .inr (s m i))

private theorem doubleLines (f : Failure G n cap) (t : Trio G h A B C)
    (aa : Ends A a b) (ac : Hit G A B a c) (bd : Hit G A B b d)
    (m : Hit G A B x y ∨ Hit G A B y x) : Line a c x y ∨ Line b d x y := by
  rcases m with m|m
  · rcases aa.cases m.1 with rfl|rfl
    · exact .inl (.inl ⟨rfl,matching f t.a t.b ac m⟩)
    · exact .inr (.inl ⟨rfl,matching f t.a t.b bd m⟩)
  · rcases aa.cases m.1 with rfl|rfl
    · exact .inl (.inr ⟨rfl,matching f t.a t.b ac m⟩)
    · exact .inr (.inr ⟨rfl,matching f t.a t.b bd m⟩)

/-- The other three vertices are neighbours of a, so a,d,g cover all
crossings. This avoids a general six-vertex cover classification. -/
private theorem three (f : Failure G n cap) (t : Trio G h A B C)
    (aa : Ends A a b) (bb : Ends B c d) (cc : Ends C e g)
    (ac : Hit G A B a c) (ae : Hit G A C a e) : AtLeast (All A B C) 17 := by
  let own := fun i : Fin 3 => if i.val = 0 then a else if i.val = 1 then d else g
  have ha : a ∈ six A B C := sixMem.mpr (.inl (.inl aa.mem.1))
  have hd : d ∈ six A B C := sixMem.mpr (.inl (.inr bb.mem.2))
  have hg : g ∈ six A B C := sixMem.mpr (.inr cc.mem.2)
  have other : ∀ x ∈ six A B C, (∀ i, own i ≠ x) → G.adj a x ∧ G.adj h x := by
    intro i hi ne
    have na : a ≠ i := ne 0
    have nd : d ≠ i := ne 1
    have ng : g ≠ i := ne 2
    rcases sixMem.mp hi with (m|m)|m
    · have eq := (aa.cases m).resolve_left (Ne.symm na)
      exact ⟨eq ▸ t.a.join aa,t.a.hub m⟩
    · have eq := (bb.cases m).resolve_right (Ne.symm nd)
      exact ⟨eq ▸ ac.adj,t.b.hub m⟩
    · have eq := (cc.cases m).resolve_right (Ne.symm ng)
      exact ⟨eq ▸ ae.adj,t.c.hub m⟩
  refine isolated f (t.cut f) (d := 3) own (by intro i; unfold own; split <;> first
    | assumption
    | split <;> assumption) ?_ (by simp [six,four]) (.inl rfl)
  intro i hi j hj w _ tri
  apply Classical.byContradiction
  intro no
  obtain ⟨ai,hi'⟩ := other i hi (fun r e => no ⟨r,.inl e⟩)
  obtain ⟨aj,hj'⟩ := other j hj (fun r e => no ⟨r,.inr e⟩)
  exact noHubTri f (t.a.hub aa.mem.1) hi' hj' ai aj tri.1

private theorem doublePattern (f : Failure G n cap) (t : Trio G h A B C)
    (no : ¬ Unique G A B) (aa : Ends A a b) (bb : Ends B c d) (cc : Ends C e g)
    (ac : Hit G A B a c) (bd : Hit G A B b d) (ae : Hit G A C a e) :
    Unique G A C ∧ Unique G B C ∧ Hit G B C c g := by
  have w := accounting t f (three f t aa bb cc ac ae)
  rw [weight_rev (A := A) (B := C)] at w
  have un : Unique G A C ∧ Unique G B C := by
    simp only [weight,if_neg no] at w
    split at w <;> split at w <;> first | omega | exact ⟨by assumption,by assumption⟩
  refine ⟨un.1,un.2,?_⟩
  obtain ⟨i,hi,j,hj,z,dz,tri,na,nd⟩ := missTwo t f
    (sixMem.mpr (.inl (.inl aa.mem.1))) (sixMem.mpr (.inl (.inr bb.mem.2)))
  have last : ∀ x y, Hit G B C x y → ¬ Touch d x y → Hit G B C c g := by
    intro x y m miss
    have xc := (bb.cases m.1).resolve_right (fun eq => miss (.inl eq.symm))
    subst x
    rcases cc.cases m.2.1 with rfl|rfl
    · exact False.elim (noHubTri f (t.a.hub aa.mem.1) (t.b.hub bb.mem.1)
        (t.c.hub cc.mem.1) ac.adj ae.adj m.adj)
    · exact m
  rcases route t hi hj dz tri with r|r|r
  · have := doubleLines f t aa ac bd r
    unfold Line at this
    unfold Touch at na nd
    grind
  · have := un.1.line ae r
    unfold Line at this
    unfold Touch at na
    grind
  · exact r.elim (fun m => last i j m nd) (fun m => last j i m (fun e => nd e.symm))


private theorem tipOf (m : Line a b x y) (t : Triangle G x y z) :
    G.adj a z ∧ G.adj b z ∧ Touch a x y ∧ Touch b x y := by
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨t.2.1,t.2.2,.inl rfl,.inr rfl⟩
  · exact ⟨t.2.2,t.2.1,.inr rfl,.inl rfl⟩

private theorem excludeDouble (f : Failure G n cap) (t : Trio G h A B C)
    (no : ¬ Unique G A B) (aa : Ends A a b) (bb : Ends B c d) (cc : Ends C e g)
    (ac : Hit G A B a c) (bd : Hit G A B b d) (ae : Hit G A C a e) : False := by
  obtain ⟨s,r,cg⟩ := doublePattern f t no aa bb cc ac bd ae
  let R := fun z => ¬ All A B C z
  let Y := fun z => R z ∧ G.adj c z ∧ G.adj g z
  let X := fun z => R z ∧ G.adj a z ∧ ¬ Y z
  let Z := fun z => R z ∧ G.adj b z ∧ G.adj d z
  have lo : AtLeast (All A B C) 19 := by
    refine Sites.eighteen f (t.cut f) rfl
      (sixMem.mpr (.inl (.inl aa.mem.1))) (sixMem.mpr (.inl (.inr bb.mem.1)))
      (sixMem.mpr (.inl (.inl aa.mem.2))) X Y Z
      (fun _ i => i.2.1) (fun _ i => i.2.1) (fun _ i => i.2.1)
      (fun _ i j => i.2.2 j) ?_ ?_ ?_
    · exact fun _ i j => t.a.noPair aa.mem.1 aa.mem.2 (fun m => i.1 (.inl (.inl m)))
        ⟨t.a.join aa,i.2.1,j.2.1⟩
    · exact fun _ i j => t.b.noPair bb.mem.1 bb.mem.2 (fun m => i.1 (.inl (.inr m)))
        ⟨t.b.join bb,i.2.1,j.2.2⟩
    · intro i hi j hj w dw tri
      rcases route t hi hj dw tri with m|m|m
      · rcases doubleLines f t aa ac bd m with k|k
        · obtain ⟨aw,_,ta,tc⟩ := tipOf k tri
          by_cases yw : Y w
          · exact .inr (.inl ⟨yw,tc⟩)
          · exact .inl ⟨⟨dw,aw,yw⟩,ta⟩
        · obtain ⟨bw,dw',tb,_⟩ := tipOf k tri
          exact .inr (.inr ⟨⟨dw,bw,dw'⟩,tb⟩)
      · obtain ⟨aw,ew,ta,_⟩ := tipOf (s.line ae m) tri
        exact .inl ⟨⟨dw,aw,fun yw => t.c.noPair cc.mem.1 cc.mem.2
          (fun i => dw (.inr i)) ⟨t.c.join cc,ew,yw.2.2⟩⟩,ta⟩
      · obtain ⟨cw,gw,tc,_⟩ := tipOf (r.line cg m) tri
        exact .inr (.inl ⟨⟨dw,cw,gw⟩,tc⟩)
  have w := accounting t f lo
  rw [weight_rev (A := A) (B := C)] at w
  simp [weight,no,s,r] at w

theorem unique (t : Trio G h A B C) (f : Failure G n cap) : Unique G A B := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,u,v,m,s,aa,bb⟩ := twoHits f t.a t.b no
  obtain ⟨x,y,k⟩ := t.rotate.rotate.swap.hit f
  obtain ⟨z,cc⟩ : ∃ z, Ends C y z := by
    rcases k.2.1 with rfl|rfl
    · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,.inr ⟨rfl,rfl⟩⟩
  rcases aa.cases k.1 with rfl|rfl
  · exact excludeDouble f t no aa bb cc m s k
  · exact excludeDouble f t no aa.rev bb.rev cc s m k

def Survives (G : Graph V) (A B C : BlockRow V) (x y : V) :=
  ∃ z, ¬ All A B C z ∧ Triangle G x y z

/-- All three edges survive and their endpoints exhaust each pair. -/
theorem simultaneous (t : Trio G h A B C) (f : Failure G n cap)
    (ac : Hit G A B a c) (be : Hit G A C b e) (dg : Hit G B C d g) :
    Ends A a b ∧ Ends B c d ∧ Ends C g e ∧
    Survives G A B C a c ∧ Survives G A B C b e ∧ Survives G A B C d g := by
  have alternatives : ∀ i ∈ six A B C, ∀ j ∈ six A B C, ∀ w, ¬ All A B C w →
      Triangle G i j w → Line a c i j ∨ Line b e i j ∨ Line d g i j := by
    intro i hi j hj w dw tri
    rcases route t hi hj dw tri with m|m|m
    · exact .inl ((unique t f).line ac m)
    · exact .inr (.inl ((unique t.rotate.rotate.swap f).line be m))
    · exact .inr (.inr ((unique t.rotate f).line dg m))
  have ha : a ∈ six A B C := sixMem.mpr (.inl (.inl ac.1))
  have hb : b ∈ six A B C := sixMem.mpr (.inl (.inl be.1))
  have hd : d ∈ six A B C := sixMem.mpr (.inl (.inr dg.1))
  have he : e ∈ six A B C := sixMem.mpr (.inr be.2.1)
  have fromLine : ∀ {i j w r s}, ¬ All A B C w → Triangle G i j w →
      Line r s i j → Survives G A B C r s := by
    rintro i j w r s dw tri (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨w,dw,tri⟩
    · exact ⟨w,dw,swapTri tri⟩
  obtain ⟨i,hi,j,hj,w,dw,tri,nb,nd⟩ := missTwo t f hb hd
  have alt := alternatives i hi j hj w dw tri
  have first : Line a c i j := by unfold Touch at nb nd; unfold Line at alt ⊢; grind
  have ab : a ≠ b := by unfold Line at first; unfold Touch at nb; grind
  have cd : c ≠ d := by unfold Line at first; unfold Touch at nd; grind
  obtain ⟨i',hi',j',hj',w',dw',tri',na',nd'⟩ := missTwo t f ha hd
  have alt' := alternatives i' hi' j' hj' w' dw' tri'
  have second : Line b e i' j' := by
    unfold Touch at na' nd'
    unfold Line at alt' ⊢
    grind
  obtain ⟨i'',hi'',j'',hj'',w'',dw'',tri'',na'',ne''⟩ := missTwo t f ha he
  have alt'' := alternatives i'' hi'' j'' hj'' w'' dw'' tri''
  have third : Line d g i'' j'' := by
    unfold Touch at na'' ne''
    unfold Line at alt'' ⊢
    grind
  have ge : g ≠ e := by unfold Line at third; unfold Touch at ne''; grind
  exact ⟨t.a.orient ac.1 be.1 ab,t.b.orient ac.2.1 dg.1 cd,
    t.c.orient dg.2.1 be.2.1 ge,fromLine dw tri first,fromLine dw' tri' second,
    fromLine dw'' tri'' third⟩

#print axioms missTwo
#print axioms unique
#print axioms simultaneous
end Erdos151.Closure127.Mixed
