import Crossings

namespace Erdos151.Closure127.Mixed
open Erdos151.Return78 Erdos151.JointRepair Erdos151.Closure127.Two
open Erdos151.Closure127.Ambient

variable {V : Type} {G : Graph V} {h x y a b c d e g : V} {n cap : Nat}
    {A B C : BlockRow V}

/-- Direct adapter for the order assumptions. -/
theorem smallerOrders (M : Nat → Nat) (order : n = M cap + 1)
    (gap3 : 13 ≤ M cap - M (cap-3)) (gap4 : 18 ≤ M cap - M (cap-4))
    (three : Comparison (cap-3) (M (cap-3))) (fourth : Comparison (cap-4) (M (cap-4))) :
    ∀ (T : Type) (K : Graph T) D labels, Enum D labels → NoFour K D →
    ∀ j : Nat, (j = 3 ∨ j = 4) → Cap K D (cap-j) →
      labels.length + (if j = 3 then 14 else 19) ≤ n := by
  rintro T K D labels en free j (rfl|rfl) ok
  · have := three _ _ _ _ en free ok
    simp; omega
  · have := fourth _ _ _ _ en free ok
    simp; omega

/-- At the host itself the directed-mark comparison can use the very
same list, with witnesses in the full enumeration. -/
theorem selfMarks {old : List (V × V)} (nd : old.Nodup)
    (marks : ∀ x y, (x,y) ∈ old ↔ MarkedIn G (fun _ => True) x y)
    {labels : List V} (en : Enum (fun _ => True) labels) :
    ∃ new : List (V × V), new.Nodup ∧ old.length ≤ new.length ∧
      ∀ i ∈ new, i.1 ∈ labels ∧ i.2 ∈ labels ∧ MarkedIn G (fun z => z ∈ labels) i.1 i.2 := by
  refine ⟨old,nd,Nat.le_refl _,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨xy,z,_,xz,yz⟩ := (marks x y).mp m
  exact ⟨(en.2 x).mpr trivial,(en.2 y).mpr trivial,xy,z,(en.2 z).mpr trivial,xz,yz⟩

private theorem exchange {L : List V} (v : Valid G x y L) : Valid G y x L := by
  refine ⟨v.right,v.left,?_⟩
  intro D out ok
  have eq : pair y x = pair x y := by funext z; exact propext or_comm
  rw [eq]
  exact v.insert D out ok

theorem orientMin {m : Nat} (p : Minimum G A.a A.b A.row m) (e : Ends A x y) :
    Minimum G x y A.row m := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact ⟨exchange p.toValid,p.nd,p.size,fun L nd v => p.least L nd (exchange v)⟩

theorem pairUnion (f : Failure G n cap) (t : Trio G h A B C)
    (m : Hit G B C x y) (b9 : B.row.length = 9) (c9 : C.row.length = 9) :
    ∃ W, Enum (Both B C) W ∧ W.length = 15 := by
  obtain ⟨W,en⟩ := enumSub f (Both B C)
  have lo := fifteen f t.b t.c t.bc m (unique t.rotate f) W (fun z => (en.2 z).mpr)
  have hx := m.1
  have hy := m.2.1
  have nd : [h,x,y].Nodup := by
    have ne : x ≠ y := fun eq => t.bc hx (eq ▸ hy)
    simp [t.b.diff hx,t.c.diff hy,ne]
  have ib : [h,x,y] ⊆ B.row := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl
    · exact t.b.center
    · exact t.b.inside hx
    · exact m.pay t.b
  have ic : [h,x,y] ⊆ C.row := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl
    · exact t.c.center
    · exact m.rev.pay t.c
    · exact t.c.inside hy
  have hi := unionBound (A := B) (B := C) nd ib ic (m := W.length)
    (fun L cov => en.1.length_le_of_subset (fun _ e => cov _ ((en.2 _).mp e)))
  simp at hi
  exact ⟨W,en,by omega⟩

private theorem tipLine {z : V} (m : Line a b x y) (t : Triangle G x y z) :
    G.adj a z ∧ G.adj b z ∧ Touch a x y := by
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨t.2.1,t.2.2,.inl rfl⟩
  · exact ⟨t.2.2,t.2.1,.inr rfl⟩

theorem tripleUnion (f : Failure G n cap) (t : Trio G h A B C)
    (ac : Hit G A B a c) (be : Hit G A C b e) (dg : Hit G B C d g) :
    ∃ W, Enum (All A B C) W ∧ (W.length = 19 ∨ W.length = 20) := by
  obtain ⟨W,en⟩ := enumSub f (All A B C)
  obtain ⟨aa,bb,cc,_⟩ := simultaneous t f ac be dg
  let tips := fun i j z => ¬ All A B C z ∧ G.adj i z ∧ G.adj j z
  have lo : AtLeast (All A B C) 19 := by
    refine Sites.eighteen f (t.cut f) rfl
      (sixMem.mpr (.inl (.inl ac.1))) (sixMem.mpr (.inl (.inl be.1)))
      (sixMem.mpr (.inl (.inr dg.1))) (tips a c) (tips b e) (tips d g)
      (fun _ i => i.2.1) (fun _ i => i.2.1) (fun _ i => i.2.1) ?_ ?_ ?_ ?_
    · exact fun _ i j => t.a.noPair aa.mem.1 aa.mem.2 (fun m => i.1 (.inl (.inl m)))
        ⟨t.a.join aa,i.2.1,j.2.1⟩
    · exact fun _ i j => t.b.noPair bb.mem.1 bb.mem.2 (fun m => i.1 (.inl (.inr m)))
        ⟨t.b.join bb,i.2.2,j.2.1⟩
    · exact fun _ i j => t.c.noPair cc.mem.1 cc.mem.2 (fun m => i.1 (.inr m))
        ⟨t.c.join cc,j.2.2,i.2.2⟩
    · intro i hi j hj w dw tri
      rcases route t hi hj dw tri with m|m|m
      · obtain ⟨p,q,r⟩ := tipLine ((unique t f).line ac m) tri
        exact .inl ⟨⟨dw,p,q⟩,r⟩
      · obtain ⟨p,q,r⟩ := tipLine ((unique t.rotate.rotate.swap f).line be m) tri
        exact .inr (.inl ⟨⟨dw,p,q⟩,r⟩)
      · obtain ⟨p,q,r⟩ := tipLine ((unique t.rotate f).line dg m) tri
        exact .inr (.inr ⟨⟨dw,p,q⟩,r⟩)
  have lower := lo W (fun i => (en.2 i).mpr)
  have hi := accounting t f (m := W.length)
    (fun L cov => en.1.length_le_of_subset (fun _ i => cov _ ((en.2 _).mp i)))
  simp [weight,unique t f,unique t.rotate f,unique t.rotate.rotate f] at hi
  exact ⟨W,en,by omega⟩


/-- The three input edges are unordered within their pairs. -/
structure Input (G : Graph V) (h : V) (A B C : BlockRow V) : Prop where
  ij : Apart A B
  ik : Apart A C
  jk : Apart B C
  i : Minimum G A.a A.b A.row 10
  j : Minimum G B.a B.b B.row 9
  k : Minimum G C.a C.b C.row 9
  edges : G.adj A.a A.b ∧ G.adj B.a B.b ∧ G.adj C.a C.b
  hub : ∀ x, Has A x ∨ Has B x ∨ Has C x → G.adj h x

theorem Input.trio (s : Input G h A B C) : Trio G h A B C :=
  ⟨⟨s.edges.1,fun _ m => s.hub _ (.inl m),s.i.toValid⟩,
    ⟨s.edges.2.1,fun _ m => s.hub _ (.inr (.inl m)),s.j.toValid⟩,
    ⟨s.edges.2.2,fun _ m => s.hub _ (.inr (.inr m)),s.k.toValid⟩,
    s.ij,s.ik,s.jk,by rw [s.i.size,s.j.size,s.k.size],
    by simp [s.i.size,s.j.size,s.k.size]⟩

structure Result (G : Graph V) (h : V) (A B C : BlockRow V) (q : Cycle V) : Prop where
  hub : q.a = h
  ux : Ends A q.u q.x
  yv : Ends B q.y q.v
  wl : Ends C q.w q.l
  ten : Minimum G q.u q.x A.row 10
  edge : G.adj q.u q.x
  ij : Unique G A B
  ik : Unique G A C
  jk : Unique G B C
  uy : Survives G A B C q.u q.y
  xl : Survives G A B C q.x q.l
  vw : Survives G A B C q.v q.w
  union : ∃ W, Enum (Both B C) W ∧ W.length = 15
  total : ∃ W, Enum (All A B C) W ∧ (W.length = 19 ∨ W.length = 20)
  data : Data G q B.row C.row

theorem reduction (f : Failure G n cap) (s : Input G h A B C) :
    ∃ q, Result G h A B C q := by
  have t := s.trio
  obtain ⟨u,y,uy⟩ := t.hit f
  obtain ⟨x,l,xl⟩ := t.rotate.rotate.swap.hit f
  obtain ⟨v,w,vw⟩ := t.rotate.hit f
  obtain ⟨ux,yv,wl,su,sx,sv⟩ := simultaneous t f uy xl vw
  have union := pairUnion f t vw s.j.size s.k.size
  let q : Cycle V := ⟨h,x,u,y,v,w,l⟩
  refine ⟨q,rfl,ux,yv,wl,orientMin s.i ux,t.a.join ux,unique t f,
    unique t.rotate.rotate.swap f,unique t.rotate f,su,sx,sv,union,
    tripleUnion f t uy xl vw,?_⟩
  have keep : ∀ {i j}, Survives G A B C i j →
      ∃ z, ext B.row C.row z ∧ Triangle G i j z := by
    rintro i j ⟨z,dz,tri⟩
    exact ⟨z,⟨fun b => dz (.inl (.inr b)),fun c => dz (.inr c)⟩,tri⟩
  obtain ⟨W,en,len⟩ := union
  refine ⟨f.free,?_,?_,t.b.join yv,t.c.join wl,keep su,keep sx,keep sv,
    orientMin s.j yv,orientMin s.k wl,W,en,by omega⟩
  · have ne : ∀ i j, G.adj i j → i ≠ j :=
      fun i j e eq => G.loopless i (by rwa [← eq] at e)
    have xu := Ne.symm (ne _ _ (t.a.join ux))
    have yv' := ne _ _ (t.b.join yv)
    have wl' := ne _ _ (t.c.join wl)
    have dis : ∀ i j, Has A i → Has B j ∨ Has C j → i ≠ j := by
      rintro i _ hi hj rfl
      exact hj.elim (s.ij hi) (s.ik hi)
    have dis' : ∀ i j, Has B i → Has C j → i ≠ j := by
      rintro i _ hi hj rfl
      exact s.jk hi hj
    have out : ∀ i, Has A i → i ∉ [y,v,w,l] := by
      intro i hi
      simp [dis i y hi (.inl yv.mem.1),dis i v hi (.inl yv.mem.2),
        dis i w hi (.inr wl.mem.1),dis i l hi (.inr wl.mem.2)]
    exact List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim xu (out _ ux.mem.2),
      List.nodup_cons.mpr ⟨out _ ux.mem.1,by
        simp [q,yv',wl',dis' _ _ yv.mem.1 wl.mem.1,dis' _ _ yv.mem.1 wl.mem.2,
          dis' _ _ yv.mem.2 wl.mem.1,dis' _ _ yv.mem.2 wl.mem.2]⟩⟩
  · intro i hi
    apply s.hub
    simp [q,Cycle.all] at hi
    have := ux.mem
    have := yv.mem
    have := wl.mem
    grind


variable {q : Cycle V}

theorem Result.exterior (r : Result G h A B C q) (f : Failure G n cap) :
    ∃ L, Enum (ext B.row C.row) L ∧ L.length + 15 = n := by
  obtain ⟨vs,all,len⟩ := f.finite
  obtain ⟨W,en,w⟩ := r.union
  obtain ⟨L,dl⟩ := enumSub f (ext B.row C.row)
  have nd : (L ++ W).Nodup := by
    refine List.nodup_append.mpr ⟨dl.1,en.1,?_⟩
    rintro i hi _ hj rfl
    have out := (dl.2 i).mp hi
    exact ((en.2 i).mp hj).elim out.1 out.2
  have le := nd.length_le_of_subset (show L ++ W ⊆ vs from fun _ _ => (all.2 _).mpr trivial)
  have ge : vs.length ≤ (L ++ W).length := by
    apply all.1.length_le_of_subset
    intro i _
    rw [List.mem_append,dl.2,en.2]
    unfold ext Both
    grind
  rw [List.length_append] at le ge
  exact ⟨L,dl,by omega⟩

/-- In the exceptional orientation the only further local inputs for
the previous two-path theorem are bareness and the four tip labels. -/
theorem Result.paths (r : Result G h A B C q) (f : Failure G n cap)
    {p : V} (out : ext B.row C.row p) (up : G.adj q.u p)
    (bare : ¬ MarkedIn G (fun _ => True) q.u p)
    (tips : ∃ L : List V, L.Nodup ∧ L.length = 4 ∧
      ∀ z ∈ L, shore G q B.row C.row z) :
    Located G q A.row B.row C.row q.u q.y ∧ Located G q A.row B.row C.row q.x q.l := by
  obtain ⟨i,di,ti⟩ := r.uy
  obtain ⟨j,dj,tj⟩ := r.xl
  have five : Five G q A.row B.row C.row p :=
    ⟨r.data,r.ten,r.edge,⟨i,fun m => di (.inl (.inl m)),ti⟩,
      ⟨j,fun m => dj (.inl (.inl m)),tj⟩,out,up,bare,tips⟩
  obtain ⟨L,en,len⟩ := r.exterior f
  have smaller : Comparison (cap-3) (n-14) := by
    intro T K D vs ev free ok
    have le := f.smaller T K D vs ev free 3 (.inl rfl) ok
    simp at le
    omega
  obtain ⟨left,right⟩ := frames r.data
  have large : n-14 < L.length + 2 := by omega
  exact ⟨five.locate (.inl rfl) (.inl rfl)
      (obstruction left f.bound en smaller large (five.cross (.inl rfl)) five.saturate.1
        (forcedIndependent left ti.1)),
    five.locate (.inr rfl) (.inr rfl)
      (obstruction right f.bound en smaller large (five.cross (.inr rfl)) five.saturate.1
        (forcedIndependent right tj.1))⟩

#print axioms smallerOrders
#print axioms selfMarks
#print axioms pairUnion
#print axioms tripleUnion
#print axioms reduction
#print axioms Result.exterior
#print axioms Result.paths
end Erdos151.Closure127.Mixed
