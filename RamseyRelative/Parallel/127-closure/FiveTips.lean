import BareContact

namespace Erdos151.Closure127.Exceptional
open Erdos151.Return78 Erdos151.Closure127.Two
open Erdos151.Closure127.Ambient Erdos151.Closure127.Mixed

variable {V : Type} {G : Graph V} {h p z t : V} {n cap : Nat}
    {A B C : BlockRow V} {q : Cycle V} {L : List V}

def core (q : Cycle V) := [q.u,q.x,q.y,q.l]

/-- The four positions outside the tip list forced by the cycle. -/
theorem fixed (r : Result G h A B C q) :
    (core q).Nodup ∧ core q ⊆ A.row ∧
    ∀ i ∈ core q, ¬ ext B.row C.row i ∧ ¬ Tip G q i := by
  obtain ⟨_,du,tu⟩ := r.uy
  obtain ⟨_,dx,tx⟩ := r.xl
  have yi := r.ten.toValid.reciprocal (.inl rfl) (fun m => du (.inl (.inl m))) tu
  have li := r.ten.toValid.reciprocal (.inr rfl) (fun m => dx (.inl (.inl m))) tx
  have d := r.data
  have safe := d.hubSafe
  obtain ⟨uj,xk,_,_⟩ := d.members
  refine ⟨?_,?_,?_⟩
  · have nd := d.distinct
    simp [Cycle.all,core] at nd ⊢
    grind
  · intro i hi
    simp [core] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact r.ten.left
    · exact r.ten.right
    · exact yi
    · exact li
  · intro i hi
    simp [core] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨fun dz => dz.1 uj,fun tip => G.loopless _ tip.1⟩
    · exact ⟨fun dz => dz.2 xk,fun tip => G.loopless _ tip.2⟩
    · exact ⟨fun dz => dz.1 d.j.left,fun tip =>
        safe.2.2 q.u q.x q.y (by simp [Cycle.all]) (by simp [Cycle.all])
          (by simp [Cycle.all]) ⟨r.edge,tip.1,tip.2⟩⟩
    · exact ⟨fun dz => dz.2 d.k.right,fun tip =>
        safe.2.2 q.u q.x q.l (by simp [Cycle.all]) (by simp [Cycle.all])
          (by simp [Cycle.all]) ⟨r.edge,tip.1,tip.2⟩⟩

theorem tipIn (r : Result G h A B C q) (m : Tip G q z) : z ∈ A.row :=
  r.ten.toValid.tip ⟨r.edge,m.1,m.2⟩

/-- Five distinct tips suffice. Completeness is a conclusion. -/
structure Many (G : Graph V) (q : Cycle V) (L : List V) : Prop where
  clean : L.Nodup
  lower : 5 ≤ L.length
  tips : ∀ z ∈ L, Tip G q z

theorem Many.mirrorTips (m : Many G q L) : Many G (mirror q) L :=
  ⟨m.clean,m.lower,fun z hz => (m.tips z hz).symm⟩

theorem slots (r : Result G h A B C q) (m : Many G q L) :
    (core q ++ L).Nodup ∧ core q ++ L ⊆ A.row ∧ Single G q A.row B.row C.row := by
  obtain ⟨nd,sub,out⟩ := fixed r
  have clean : (core q ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨nd,m.clean,?_⟩
    rintro i hi _ hj rfl
    exact (out i hi).2 (m.tips i hj)
  have inside : core q ++ L ⊆ A.row := fun i hi =>
    (List.mem_append.mp hi).elim (fun k => sub k) (fun k => tipIn r (m.tips i k))
  refine ⟨clean,inside,?_⟩
  have fresh : ∀ i, Extra G q A.row B.row C.row i → i ∉ core q ++ L := by
    intro i e he
    exact (List.mem_append.mp he).elim (fun k => (out i k).1 e.1) (fun k => e.2.2 (m.tips i k))
  intro i j ei ej
  apply Classical.byContradiction
  intro ne
  have dup : (i :: j :: (core q ++ L)).Nodup :=
    List.nodup_cons.mpr ⟨fun k => (List.mem_cons.mp k).elim ne (fresh i ei),
      List.nodup_cons.mpr ⟨fresh j ej,clean⟩⟩
  have bound := dup.length_le_of_subset (show i :: j :: (core q ++ L) ⊆ A.row from by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|k
    · exact ei.2.1
    rcases List.mem_cons.mp k with rfl|k
    · exact ej.2.1
    · exact inside k)
  have low := m.lower
  simp [core,r.ten.size] at bound
  omega

structure Shape (G : Graph V) (q : Cycle V) (A B C : BlockRow V) (L : List V) (p : V) : Prop where
  bare : Compulsory G q A.row B.row C.row p
  miss : ¬ G.adj q.x p
  exactTips : Enum (Tip G q) L
  count : L.length = 5
  row : Enum (fun z => z ∈ A.row) (p :: (core q ++ L))
  only : ∀ z, ext B.row C.row z → z ∈ A.row → z = p ∨ Tip G q z

theorem complete (r : Result G h A B C q) (m : Many G q L)
    (b : Compulsory G q A.row B.row C.row p) : Shape G q A B C L p := by
  obtain ⟨clean,inside,one⟩ := slots r m
  obtain ⟨_,_,out⟩ := fixed r
  let W := p :: (core q ++ L)
  have nd : W.Nodup := List.nodup_cons.mpr ⟨fun k =>
    (List.mem_append.mp k).elim (fun e => (out p e).1 b.1.1) (fun e => b.1.2.2 (m.tips p e)),clean⟩
  have sub : W ⊆ A.row := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|k
    · exact b.1.2.1
    · exact inside k
  have le := nd.length_le_of_subset sub
  have low := m.lower
  have size : W.length = 5 + L.length := by simp [W,core]; omega
  rw [r.ten.size] at le
  have en : Enum (fun z => z ∈ A.row) W := by
    refine ⟨nd,fun i => ⟨fun k => sub k,?_⟩⟩
    intro hi
    apply Classical.byContradiction
    intro no
    have k := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
      (show i :: W ⊆ A.row from by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|k
        · exact hi
        · exact sub k)
    rw [List.length_cons,r.ten.size] at k
    omega
  refine ⟨b,fun e => b.1.2.2 ⟨b.2.1,e⟩,⟨m.clean,?_⟩,by omega,en,?_⟩
  · intro i
    refine ⟨m.tips i,?_⟩
    intro ti
    have k := (en.2 i).mpr (tipIn r ti)
    rcases List.mem_cons.mp k with rfl|k
    · exact False.elim (b.1.2.2 ti)
    exact (List.mem_append.mp k).resolve_left (fun e => (out i e).2 ti)
  · intro i di ii
    by_cases ti : Tip G q i
    · exact .inr ti
    · exact .inl (one ⟨di,ii,ti⟩ b.1)

theorem oriented (r : Result G h A B C q) (f : Failure G n cap) (m : Many G q L) :
    (∃ p, Shape G q A B C L p) ∨ (∃ p, Shape G (mirror q) A C B L p) := by
  rcases eitherArm r f (slots r m).2.2 with ⟨p,b⟩|⟨p,b⟩
  · exact .inl ⟨p,complete r m b⟩
  · exact .inr ⟨p,complete (reflect r) m.mirrorTips b⟩

/-- Count exterior tips separately from the five ambient tips. -/
theorem countExterior (r : Result G h A B C q) (f : Failure G n cap)
    (s : Shape G q A B C L p) :
    ∃ T W, Enum (shore G q B.row C.row) T ∧ Enum (All A B C) W ∧
      T.length + 16 = W.length ∧ (T.length = 3 ∨ T.length = 4) := by
  obtain ⟨T,en⟩ := enumSub f (shore G q B.row C.row)
  obtain ⟨W,ew,k⟩ := r.total
  obtain ⟨U,eu,len⟩ := r.union
  have clean : (p :: T).Nodup := List.nodup_cons.mpr
    ⟨fun e => s.miss ((en.2 p).mp e).2.2,en.1⟩
  have inside : ∀ i ∈ p :: T, ext B.row C.row i ∧ i ∈ A.row := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact ⟨s.bare.1.1,s.bare.1.2.1⟩
    have t := (en.2 i).mp m
    exact ⟨t.1,tipIn r t.2⟩
  have nd : ((p :: T) ++ U).Nodup := by
    refine List.nodup_append.mpr ⟨clean,eu.1,?_⟩
    rintro i hi _ hj rfl
    have di := (inside i hi).1
    exact ((eu.2 i).mp hj).elim di.1 di.2
  have le := nd.length_le_of_subset (show (p :: T) ++ U ⊆ W from by
    intro i hi
    apply (ew.2 i).mpr
    rcases List.mem_append.mp hi with m|m
    · exact .inl (.inl (inside i m).2)
    exact ((eu.2 i).mp m).elim (fun j => .inl (.inr j)) Or.inr)
  have ge : W.length ≤ ((p :: T) ++ U).length := by
    apply ew.1.length_le_of_subset
    intro i hi
    have m := (ew.2 i).mp hi
    rw [List.mem_append,List.mem_cons,en.2,eu.2]
    by_cases di : ext B.row C.row i
    · have ai : i ∈ A.row := (m.resolve_right di.2).resolve_right di.1
      exact .inl ((s.only i di ai).imp_right (fun t => ⟨di,t⟩))
    · exact .inr (by unfold Both; unfold ext at di; grind)
  simp only [List.length_append,List.length_cons] at le ge
  exact ⟨T,W,en,ew,by omega,by omega⟩

#print axioms fixed
#print axioms slots
#print axioms complete
#print axioms oriented
#print axioms countExterior
end Erdos151.Closure127.Exceptional
