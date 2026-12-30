import FiveTips

namespace Erdos151.Closure127.Exceptional
open Erdos151.Return78 Erdos151.Closure127.Two
open Erdos151.Closure127.Ambient Erdos151.Closure127.Mixed

variable {V : Type} {G : Graph V} {h p : V} {n cap : Nat}
    {A B C : BlockRow V} {q : Cycle V} {L : List V}

/-- The bare spoke is unique even among all contacts of the two ends
in the paid exterior. Both directions concern ambient marking. -/
theorem onlyBare (r : Result G h A B C q) (s : Shape G q A B C L p)
    {i z : V} (arm : pair q.u q.x i) (dz : ext B.row C.row z) :
    (G.adj i z ∧ ¬ Mark G i z) ↔ (i = q.u ∧ z = p) := by
  constructor
  · rintro ⟨iz,bare⟩
    have m : z ∈ A.row := Classical.byContradiction fun off =>
      bare (r.ten.toValid.mark arm off iz)
    rcases s.only z dz m with eq|tip
    · subst z
      rcases arm with rfl|rfl
      · exact ⟨rfl,rfl⟩
      · exact False.elim (s.miss iz)
    · rcases arm with rfl|rfl
      · exact False.elim (bare ⟨iz,q.x,trivial,r.edge,G.symm tip.2⟩)
      · exact False.elim (bare ⟨iz,q.u,trivial,G.symm r.edge,G.symm tip.1⟩)
  · rintro ⟨rfl,rfl⟩
    exact ⟨s.bare.2.1,s.bare.2.2.1⟩

theorem pathInput (r : Result G h A B C q) (f : Failure G n cap)
    (s : Shape G q A B C L p) : PathData G q A.row B.row C.row p := by
  obtain ⟨T,_,en,_,_,len⟩ := countExterior r f s
  exact ⟨r.data,r.ten,r.edge,s.bare.2.1,s.bare.2.2.1,s.miss,
    ⟨T,by omega,fun z m => (en.2 z).mpr m⟩,
    fun i di mi => (s.only i di mi).imp_right (fun t => ⟨di,t⟩)⟩

theorem paths (r : Result G h A B C q) (f : Failure G n cap)
    (s : Shape G q A B C L p) :
    Located G q A.row B.row C.row q.u q.y ∧ Located G q A.row B.row C.row q.x q.l := by
  have data := pathInput r f s
  obtain ⟨D,en,len⟩ := r.exterior f
  have smaller : Comparison (cap-3) (n-14) := by
    intro T K E vs ev free ok
    have le := f.smaller T K E vs ev free 3 (.inl rfl) ok
    simp at le
    omega
  obtain ⟨left,right⟩ := frames r.data
  obtain ⟨_,_,uy⟩ := r.uy
  obtain ⟨_,_,xl⟩ := r.xl
  have large : n-14 < D.length + 2 := by omega
  exact ⟨data.locate (.inl rfl) (.inl rfl)
      (obstruction left f.bound en smaller large (data.cross (.inl rfl)) data.saturate.1
        (forcedIndependent left uy.1)),
    data.locate (.inr rfl) (.inr rfl)
      (obstruction right f.bound en smaller large (data.cross (.inr rfl)) data.saturate.1
        (forcedIndependent right xl.1))⟩

/-- Adapter to the original four-exterior-tip interface. -/
theorem atTwenty (r : Result G h A B C q) (f : Failure G n cap)
    (s : Shape G q A B C L p) (twenty : AtLeast (All A B C) 20) :
    Five G q A.row B.row C.row p := by
  obtain ⟨T,W,en,ew,k,len⟩ := countExterior r f s
  have lo := twenty W (fun i => (ew.2 i).mpr)
  obtain ⟨i,di,ti⟩ := r.uy
  obtain ⟨j,dj,tj⟩ := r.xl
  exact ⟨r.data,r.ten,r.edge,⟨i,fun m => di (.inl (.inl m)),ti⟩,
    ⟨j,fun m => dj (.inl (.inl m)),tj⟩,s.bare.1.1,s.bare.2.1,s.bare.2.2.1,
    T,en.1,by omega,fun z m => (en.2 z).mp m⟩

structure Configuration (G : Graph V) (h : V) (A B C : BlockRow V)
    (q : Cycle V) (L : List V) (p : V) : Prop where
  mixed : Result G h A B C q
  shape : Shape G q A B C L p
  left : Located G q A.row B.row C.row q.u q.y
  right : Located G q A.row B.row C.row q.x q.l

theorem assemble (r : Result G h A B C q) (f : Failure G n cap)
    (s : Shape G q A B C L p) : Configuration G h A B C q L p :=
  ⟨r,s,(paths r f s).1,(paths r f s).2⟩

/-- The input lists need only exhibit five distinct common neighbours.
The output retains those labels and allows reflection of the cycle. -/
theorem fiveTips (f : Failure G n cap) (input : Input G h A B C)
    (nd : L.Nodup) (low : 5 ≤ L.length)
    (tips : ∀ i ∈ L, G.adj A.a i ∧ G.adj A.b i) :
    L.length = 5 ∧ ∃ q p, Configuration G h A B C q L p ∨ Configuration G h A C B q L p := by
  obtain ⟨q,r⟩ := reduction f input
  have m : Many G q L := by
    refine ⟨nd,low,?_⟩
    intro i hi
    have t := tips i hi
    have e := r.ux
    unfold Ends at e
    unfold Tip
    grind
  rcases oriented r f m with ⟨p,s⟩|⟨p,s⟩
  · exact ⟨s.count,q,p,.inl (assemble r f s)⟩
  · exact ⟨s.count,mirror q,p,.inr (assemble (reflect r) f s)⟩

/-- If both ends have only marked incident edges, four is an upper bound. -/
theorem allMarked (f : Failure G n cap) (input : Input G h A B C)
    (marked : ∀ i, Has A i → ∀ z, G.adj i z → Mark G i z)
    (nd : L.Nodup) (tips : ∀ i ∈ L, G.adj A.a i ∧ G.adj A.b i) : L.length ≤ 4 := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨_,q,p,conf⟩ := fiveTips f input nd low tips
  rcases conf with s|s <;>
    exact s.shape.bare.2.2.1 (marked _ s.mixed.ux.mem.1 _ s.shape.bare.2.1)

theorem dichotomy (f : Failure G n cap) (input : Input G h A B C) :
    ∃ L, Enum (fun i => G.adj A.a i ∧ G.adj A.b i) L ∧
      (L.length ≤ 4 ∨ (L.length = 5 ∧ ∃ q p,
        Configuration G h A B C q L p ∨ Configuration G h A C B q L p)) := by
  obtain ⟨L,en⟩ := enumSub f (fun i => G.adj A.a i ∧ G.adj A.b i)
  refine ⟨L,en,?_⟩
  by_cases low : 5 ≤ L.length
  · exact .inr (fiveTips f input en.1 low (fun i => (en.2 i).mp))
  · exact .inl (by omega)

#print axioms onlyBare
#print axioms pathInput
#print axioms paths
#print axioms atTwenty
#print axioms fiveTips
#print axioms allMarked
#print axioms dichotomy
end Erdos151.Closure127.Exceptional
