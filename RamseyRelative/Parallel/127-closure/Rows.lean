import Sites

namespace Erdos151.Closure127.Mixed
open Erdos151.Return78 Erdos151.JointRepair Erdos151.Closure127.Two
open Erdos151.Closure127.Ambient

structure BlockRow (V : Type) where
  a : V
  b : V
  row : List V

variable {V : Type} {G : Graph V} {h x y z u v : V} {n cap : Nat}
    {A B C : BlockRow V}

def Has (A : BlockRow V) := pair A.a A.b
def Apart (A B : BlockRow V) := ∀ ⦃x⦄, Has A x → ¬ Has B x
def Both (A B : BlockRow V) (z : V) := z ∈ A.row ∨ z ∈ B.row
def All (A B C : BlockRow V) (z : V) := Both A B z ∨ z ∈ C.row
def Ends (A : BlockRow V) (x y : V) := (x = A.a ∧ y = A.b) ∨ (x = A.b ∧ y = A.a)

structure Paid (G : Graph V) (h : V) (A : BlockRow V) : Prop where
  edge : G.adj A.a A.b
  hub : ∀ ⦃x⦄, Has A x → G.adj h x
  valid : Valid G A.a A.b A.row

theorem Apart.rev (d : Apart A B) : Apart B A := fun _ b a => d a b
theorem Paid.ne (a : Paid G h A) : A.a ≠ A.b :=
  fun e => G.loopless A.b (e ▸ a.edge)
theorem Paid.center (a : Paid G h A) : h ∈ A.row :=
  a.valid.tip ⟨a.edge,G.symm (a.hub (.inl rfl)),G.symm (a.hub (.inr rfl))⟩
theorem Paid.inside (a : Paid G h A) (m : Has A x) : x ∈ A.row :=
  m.elim (fun e => e ▸ a.valid.left) (fun e => e ▸ a.valid.right)
theorem Paid.diff (a : Paid G h A) (m : Has A x) : h ≠ x :=
  by intro e; subst x; exact G.loopless h (a.hub m)
theorem Ends.mem (e : Ends A x y) : Has A x ∧ Has A y := by
  unfold Ends at e
  unfold Has pair
  grind
theorem Ends.cases (e : Ends A x y) (m : Has A z) : z = x ∨ z = y := by
  unfold Ends at e
  unfold Has pair at m
  grind
theorem Ends.rev (e : Ends A x y) : Ends A y x :=
  e.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
theorem Paid.join (a : Paid G h A) (e : Ends A x y) : G.adj x y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a.edge
  · exact G.symm a.edge
theorem Paid.orient (a : Paid G h A) (m : Has A x) (s : Has A y) (ne : x ≠ y) :
    Ends A x y := by
  have := a.ne
  unfold Has pair at m s
  unfold Ends
  grind
theorem Paid.noPair (a : Paid G h A) (m : Has A x) (s : Has A y)
    (dz : z ∉ A.row) (t : Triangle G x y z) : False :=
  (a.valid.singleton dz).2.2 _ _ _ (.inl m) (.inl s) (.inr (.inl rfl)) t

theorem swapTri (t : Triangle G x y z) : Triangle G y x z :=
  ⟨G.symm t.1,t.2.2,t.2.1⟩

def Hit (G : Graph V) (A B : BlockRow V) (x y : V) :=
  Has A x ∧ Has B y ∧ ∃ z, ¬ Both A B z ∧ Triangle G x y z

theorem Hit.rev (m : Hit G A B x y) : Hit G B A y x := by
  obtain ⟨a,b,z,d,t⟩ := m
  exact ⟨b,a,z,fun e => d e.symm,swapTri t⟩

theorem Hit.adj (m : Hit G A B x y) : G.adj x y := by
  obtain ⟨_,_,_,_,t⟩ := m
  exact t.1

theorem Hit.pay (m : Hit G A B x y) (a : Paid G h A) : y ∈ A.row := by
  obtain ⟨hx,_,z,d,t⟩ := m
  exact a.valid.reciprocal hx (fun hz => d (.inl hz)) t

theorem noHubTri (f : Failure G n cap) (hx : G.adj h x) (hy : G.adj h y)
    (hz : G.adj h z) (xy : G.adj x y) (xz : G.adj x z) (yz : G.adj y z) : False :=
  f.free h x y z trivial trivial trivial trivial hx hy hz xy xz yz

theorem matching (f : Failure G n cap) (a : Paid G h A) (b : Paid G h B)
    (m : Hit G A B x y) (s : Hit G A B x z) : y = z :=
  Classical.byContradiction fun ne => noHubTri f (a.hub m.1) (b.hub m.2.1)
    (b.hub s.2.1) m.adj s.adj (b.join (b.orient m.2.1 s.2.1 ne))

private theorem makeCut {P : V → Prop} {l : List V} (f : Failure G n cap)
    (nd : l.Nodup) (one : A.a ∈ l) (a : Paid G h A)
    (source : ∀ x ∈ l, ∃ B, Paid G h B ∧ Has B x ∧ ∀ z ∈ B.row, P z) :
    Cut G P l := by
  have hub : ∀ x ∈ l, G.adj h x := by
    intro x hx
    obtain ⟨_,r,m,_⟩ := source x hx
    exact r.hub m
  have sub : ∀ x ∈ l, P x := by
    intro x hx
    obtain ⟨_,r,m,s⟩ := source x hx
    exact s _ (r.inside m)
  refine ⟨nd,sub,⟨fun _ _ => trivial,?_,?_⟩,?_,?_,A.a,A.b,sub _ one,
    a.edge,h,trivial,G.symm (a.hub (.inl rfl)),G.symm (a.hub (.inr rfl))⟩
  · exact fun x y hx hy e => ⟨e,h,trivial,G.symm (hub x hx),G.symm (hub y hy)⟩
  · exact fun x y z hx hy hz t =>
      noHubTri f (hub x hx) (hub y hy) (hub z hz) t.1 t.2.1 t.2.2
  · intro x hx z dz
    obtain ⟨_,r,m,s⟩ := source x hx
    exact r.valid.mark m (fun e => dz (s _ e))
  · intro x hx y z dy dz t
    obtain ⟨_,r,m,s⟩ := source x hx
    exact dy (s _ (r.valid.reciprocal m (fun e => dz (s _ e)) t))

def four (A B : BlockRow V) := [A.a,A.b,B.a,B.b]
def six (A B C : BlockRow V) := four A B ++ [C.a,C.b]

theorem fourMem : x ∈ four A B ↔ Has A x ∨ Has B x := by
  simp [four,Has,pair,or_assoc]
theorem sixMem : x ∈ six A B C ↔ (Has A x ∨ Has B x) ∨ Has C x := by
  rw [six,List.mem_append,fourMem]
  simp [Has,pair]

theorem fourCut (f : Failure G n cap) (a : Paid G h A) (b : Paid G h B)
    (ab : Apart A B) : Cut G (Both A B) (four A B) := by
  apply makeCut f _ (by simp [four]) a
  · intro x hx
    rcases fourMem.mp hx with m|m
    · exact ⟨A,a,m,fun _ i => .inl i⟩
    · exact ⟨B,b,m,fun _ i => .inr i⟩
  · have p := ab (.inl rfl)
    have q := ab (.inr rfl)
    have an := a.ne
    have bn := b.ne
    simp [Has,pair,four] at p q ⊢
    grind

theorem across (a : Paid G h A) (b : Paid G h B) (hx : x ∈ four A B)
    (hy : y ∈ four A B) (dz : ¬ Both A B z) (t : Triangle G x y z) :
    Hit G A B x y ∨ Hit G A B y x := by
  rcases fourMem.mp hx with i|i <;> rcases fourMem.mp hy with j|j
  · exact False.elim (a.noPair i j (fun m => dz (.inl m)) t)
  · exact .inl ⟨i,j,z,dz,t⟩
  · exact .inr ⟨j,i,z,dz,swapTri t⟩
  · exact False.elim (b.noPair i j (fun m => dz (.inr m)) t)


theorem trim {L D : List V} (nd : D.Nodup) (sub : D ⊆ L) :
    ∃ R : List V, R.length + D.length ≤ L.length ∧ ∀ x ∈ L, x ∈ D ∨ x ∈ R := by
  classical
  let t := fun x => decide (x ∈ D)
  have le : D.length ≤ (L.filter t).length := by
    apply nd.length_le_of_subset
    exact fun _ hx => List.mem_filter.mpr ⟨sub hx,decide_eq_true hx⟩
  have len := (List.filter_append_perm t L).length_eq
  rw [List.length_append] at len
  refine ⟨L.filter (fun x => !t x),by omega,?_⟩
  intro x hx
  by_cases m : x ∈ D
  · exact .inl m
  · exact .inr (by simp [hx,t,m])

theorem unionBound {D : List V} {m : Nat}
    (d : D.Nodup) (i : D ⊆ A.row) (j : D ⊆ B.row) (lo : AtLeast (Both A B) m) :
    m + D.length ≤ A.row.length + B.row.length := by
  obtain ⟨R,k,s⟩ := trim d i
  have le := lo (R ++ B.row) (by
    intro x hx
    rw [List.mem_append]
    exact hx.elim (fun e => (s _ e).elim (fun t => .inr (j t)) Or.inl) Or.inr)
  rw [List.length_append] at le
  omega

theorem active (f : Failure G n cap) (a : Paid G h A) (b : Paid G h B)
    (ab : Apart A B) (cost : A.row.length + B.row.length ≤ 19) :
    ∃ x y, Hit G A B x y := by
  apply Classical.byContradiction
  intro no
  have lo : AtLeast (Both A B) 19 := isolated f (fourCut f a b ab)
    (k := 0) (d := 4) Fin.elim0 (fun i => Fin.elim0 i) (by
      intro x hx y hy z dz t
      exact False.elim ((across a b hx hy dz t).elim
        (fun e => no ⟨x,y,e⟩) (fun e => no ⟨y,x,e⟩))) (by simp [four]) (.inr rfl)
  have k := unionBound (D := [h]) (by simp)
    (by simp [a.center]) (by simp [b.center]) lo
  simp at k
  omega

def Unique (G : Graph V) (A B : BlockRow V) :=
  ∀ ⦃x y u v⦄, Hit G A B x y → Hit G A B u v → x = u ∧ y = v

theorem Unique.rev (s : Unique G A B) : Unique G B A :=
  fun _ _ _ _ e f => (s e.rev f.rev).symm

theorem fifteen (f : Failure G n cap) (a : Paid G h A) (b : Paid G h B)
    (ab : Apart A B) (m : Hit G A B x y) (s : Unique G A B) :
    AtLeast (Both A B) 15 := by
  refine isolated f (fourCut f a b ab) (k := 1) (d := 3)
    (fun _ => x) (fun _ => fourMem.mpr (.inl m.1)) ?_ (by simp [four]) (.inl rfl)
  intro i hi j hj z dz t
  refine ⟨0,?_⟩
  exact (across a b hi hj dz t).elim (fun e => .inl (s m e).1) (fun e => .inr (s m e).1)

structure Trio (G : Graph V) (h : V) (A B C : BlockRow V) : Prop where
  a : Paid G h A
  b : Paid G h B
  c : Paid G h C
  ab : Apart A B
  ac : Apart A C
  bc : Apart B C
  total : A.row.length + B.row.length + C.row.length = 28
  low : 9 ≤ A.row.length ∧ 9 ≤ B.row.length ∧ 9 ≤ C.row.length

theorem Trio.rotate (t : Trio G h A B C) : Trio G h B C A :=
  ⟨t.b,t.c,t.a,t.bc,t.ab.rev,t.ac.rev,by have := t.total; omega,
    t.low.2.1,t.low.2.2,t.low.1⟩
theorem Trio.swap (t : Trio G h A B C) : Trio G h B A C :=
  ⟨t.b,t.a,t.c,t.ab.rev,t.bc,t.ac,by have := t.total; omega,
    t.low.2.1,t.low.1,t.low.2.2⟩

theorem Trio.hit (t : Trio G h A B C) (f : Failure G n cap) : ∃ x y, Hit G A B x y :=
  active f t.a t.b t.ab (by have := t.total; have := t.low; omega)

theorem Trio.cut (t : Trio G h A B C) (f : Failure G n cap) :
    Cut G (All A B C) (six A B C) := by
  apply makeCut f _ (by simp [six,four]) t.a
  · intro x hx
    rcases sixMem.mp hx with (m|m)|m
    · exact ⟨A,t.a,m,fun _ i => .inl (.inl i)⟩
    · exact ⟨B,t.b,m,fun _ i => .inl (.inr i)⟩
    · exact ⟨C,t.c,m,fun _ i => .inr i⟩
  · refine List.nodup_append.mpr ⟨(fourCut f t.a t.b t.ab).nd,by simp [t.c.ne],?_⟩
    rintro x hx _ hy rfl
    have m : Has C x := by simpa [Has,pair] using hy
    exact (fourMem.mp hx).elim (fun e => t.ac e m) (fun e => t.bc e m)

open Classical in
noncomputable def weight (G : Graph V) (A B : BlockRow V) :=
  if Unique G A B then 1 else 2

theorem weight_rev : weight G B A = weight G A B := by
  have eq : Unique G B A ↔ Unique G A B := ⟨Unique.rev,Unique.rev⟩
  unfold weight; split <;> split <;> grind

theorem twoHits (f : Failure G n cap) (a : Paid G h A) (b : Paid G h B)
    (no : ¬ Unique G A B) :
    ∃ x y u v, Hit G A B x y ∧ Hit G A B u v ∧ Ends A x u ∧ Ends B y v := by
  apply Classical.byContradiction
  intro none
  apply no
  intro x y u v m s
  by_cases eq : x = u
  · subst u
    exact ⟨rfl,matching f a b m s⟩
  have ne : y ≠ v := by
    intro e
    subst v
    exact eq (matching f b a m.rev s.rev)
  exact False.elim (none ⟨x,y,u,v,m,s,a.orient m.1 s.1 eq,b.orient m.2.1 s.2.1 ne⟩)

private theorem payList (t : Trio G h A B C) (f : Failure G n cap) :
    ∃ L : List V, L.Nodup ∧ L.length = weight G A B ∧ ∀ x ∈ L, Has B x ∧ x ∈ A.row := by
  classical
  by_cases s : Unique G A B
  · obtain ⟨x,y,m⟩ := t.hit f
    exact ⟨[y],by simp,by simp [weight,s],by simpa using And.intro m.2.1 (m.pay t.a)⟩
  · obtain ⟨x,y,u,v,m,w,_,e⟩ := twoHits f t.a t.b s
    have ne : y ≠ v := fun eq => G.loopless _ (show G.adj y y by
      have k := t.b.join e
      rwa [← eq] at k)
    refine ⟨[y,v],by simp [ne],by simp [weight,s],?_⟩
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact ⟨m.2.1,m.pay t.a⟩
    · exact ⟨w.2.1,w.pay t.a⟩

private theorem excess (t : Trio G h A B C) (f : Failure G n cap) :
    ∃ R : List V, R.length + (3 + weight G A B + weight G A C) ≤ A.row.length ∧
      ∀ x ∈ A.row, x ∈ R ∨ x = h ∨ Has A x ∨ Has B x ∨ Has C x := by
  obtain ⟨L,nl,ll,sl⟩ := payList t f
  obtain ⟨M,nm,lm,sm⟩ := payList t.rotate.rotate.swap f
  let D := [h,A.a,A.b] ++ L ++ M
  have dl : ∀ i ∈ [h,A.a,A.b], i = h ∨ Has A i := by simp [Has,pair]
  have nd : D.Nodup := by
    have ah := t.a.diff (.inl rfl)
    have bh := t.a.diff (.inr rfl)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨by simp [ah,bh,t.a.ne],nl,?_⟩,nm,?_⟩
    · rintro i hi _ hj rfl
      exact (dl _ hi).elim (fun e => t.b.diff (sl i hj).1 e.symm)
        (fun m => t.ab m (sl i hj).1)
    · rintro i hi _ hj rfl
      have m := (sm i hj).1
      rcases List.mem_append.mp hi with e|e
      · exact (dl _ e).elim (fun k => t.c.diff m k.symm) (fun k => t.ac k m)
      · exact t.bc (sl i e).1 m
  have de : ∀ x ∈ D, x ∈ A.row ∧ (x = h ∨ Has A x ∨ Has B x ∨ Has C x) := by
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · rcases List.mem_append.mp m with i|i
      · rcases dl x i with rfl|e
        · exact ⟨t.a.center,.inl rfl⟩
        · exact ⟨t.a.inside e,.inr (.inl e)⟩
      · exact ⟨(sl x i).2,.inr (.inr (.inl (sl x i).1))⟩
    · exact ⟨(sm x m).2,.inr (.inr (.inr (sm x m).1))⟩
  obtain ⟨R,k,s⟩ := trim nd (L := A.row) (fun _ e => (de _ e).1)
  exact ⟨R,by simp [D,ll,lm] at k; omega,fun x hx =>
    (s x hx).elim (fun e => .inr (de x e).2) Or.inl⟩

theorem accounting (t : Trio G h A B C) (f : Failure G n cap)
    {m} (lo : AtLeast (All A B C) m) :
    m + 2 * (weight G A B + weight G B C + weight G C A) ≤ 26 := by
  obtain ⟨I,li,si⟩ := excess t f
  obtain ⟨J,lj,sj⟩ := excess t.rotate f
  obtain ⟨K,lk,sk⟩ := excess t.rotate.rotate f
  have le := lo (h :: (six A B C ++ I ++ J ++ K)) (by
    intro i hi
    simp only [List.mem_cons,List.mem_append,sixMem]
    rcases hi with (a|b)|c
    · have := si i a
      grind
    · have := sj i b
      grind
    · have := sk i c
      grind)
  simp [six,four] at le
  rw [weight_rev (A := C) (B := A)] at li
  rw [weight_rev (A := A) (B := B)] at lj
  rw [weight_rev (A := B) (B := C)] at lk
  have := t.total
  omega

#print axioms active
#print axioms fifteen
#print axioms accounting
end Erdos151.Closure127.Mixed
