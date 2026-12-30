import SplitGuard

namespace Erdos151.Closure127.Exceptional
open Erdos151.Return78 Erdos151.Closure127.Two
open Erdos151.Closure127.Ambient Erdos151.Closure127.Mixed

variable {V : Type} {G : Graph V} {h p z t : V} {n cap : Nat}
    {A B C : BlockRow V} {q : Cycle V} {I J K : List V}

def mirror (q : Cycle V) : Cycle V := ⟨q.a,q.u,q.x,q.l,q.w,q.v,q.y⟩

private theorem reverseMin {x y : V} {m : Nat} (s : Minimum G x y I m) :
    Minimum G y x I m :=
  orientMin (A := ⟨x,y,I⟩) s (.inr ⟨rfl,rfl⟩)

theorem reflect (r : Result G h A B C q) : Result G h A C B (mirror q) := by
  have eq : All A C B = All A B C := by
    funext i
    unfold All Both
    apply propext
    grind
  have swap : Both C B = Both B C := by funext i; exact propext or_comm
  have d := r.data
  refine ⟨r.hub,r.ux.rev,r.wl.rev,r.yv.rev,reverseMin r.ten,G.symm r.edge,
    r.ik,r.ij,r.jk.rev,?_,?_,?_,?_,?_,?_⟩
  · unfold Survives; rw [eq]; exact r.xl
  · unfold Survives; rw [eq]; exact r.uy
  · obtain ⟨w,dw,tri⟩ := r.vw
    exact ⟨w,by rw [eq]; exact dw,swapTri tri⟩
  · rw [swap]; exact r.union
  · rw [eq]; exact r.total
  · refine ⟨d.free,?_,?_,G.symm d.wl,G.symm d.yv,?_,?_,?_,
      reverseMin d.k,reverseMin d.j,?_⟩
    · have nd := d.distinct
      simp [Cycle.all,mirror] at nd ⊢
      grind
    · intro i hi
      apply d.hub
      simp [Cycle.all,mirror] at hi ⊢
      grind
    · obtain ⟨w,dw,tri⟩ := d.xl
      exact ⟨w,dw.symm,tri⟩
    · obtain ⟨w,dw,tri⟩ := d.uy
      exact ⟨w,dw.symm,tri⟩
    · obtain ⟨w,dw,tri⟩ := d.vw
      exact ⟨w,dw.symm,swapTri tri⟩
    · obtain ⟨W,en,len⟩ := r.union
      exact ⟨W,show Enum (Both C B) W by rw [swap]; exact en,by omega⟩

/-- Potential private exceptions, including any redundant noncontact.
No assumption about the decomposition of minimum rows is needed. -/
def Extra (G : Graph V) (q : Cycle V) (I J K : List V) (z : V) :=
  ext J K z ∧ z ∈ I ∧ ¬ Tip G q z

def Single (G : Graph V) (q : Cycle V) (I J K : List V) :=
  ∀ ⦃z t⦄, Extra G q I J K z → Extra G q I J K t → z = t

def Compulsory (G : Graph V) (q : Cycle V) (I J K : List V) (p : V) :=
  Extra G q I J K p ∧ G.adj q.u p ∧ ¬ Mark G q.u p ∧ High G q p

theorem oldIndependent (r : Result G h A B C q) {a : V} (arm : pair q.u q.x a)
    (uz : G.adj a z) (ut : G.adj a t) (iz : z ∉ A.row) (it : t ∉ A.row) :
    ¬ G.adj z t :=
  fun e => iz (r.ten.toValid.reciprocal arm it ⟨uz,ut,e⟩)

def Must (G : Graph V) (q : Cycle V) (z : V) :=
  G.adj q.y z ∨ ¬ Mark G q.u z

theorem mustIndependent (d : Data G q J K) (uz : G.adj q.u z) (ut : G.adj q.u t)
    (mz : Must G q z) (mt : Must G q t) (e : G.adj z t) : False := by
  obtain ⟨_,_,uy⟩ := d.uy
  have yz := mz.resolve_right fun bare => bare ⟨uz,t,trivial,ut,e⟩
  have yt := mt.resolve_right fun bare => bare ⟨ut,z,trivial,uz,G.symm e⟩
  exact tipFree d.free uy.1 uz yz ut yt e

/-- If a forced point is reopened, put precisely the forced points in
the front class. Otherwise put the entire old side in front. -/
private theorem partitionLeft (r : Result G h A B C q)
    (one : Single G q A.row B.row C.row) :
    ∃ F : V → Prop,
      (∀ i j, ext B.row C.row i → ext B.row C.row j → Left G q i → Left G q j →
        F i → F j → ¬ G.adj i j) ∧
      (∀ i j, ext B.row C.row i → ext B.row C.row j → Left G q i → Left G q j →
        ¬ F i → ¬ F j → ¬ G.adj i j) ∧
      ∀ i, ext B.row C.row i → Left G q i → ¬ F i → Mark G q.u i ∧ ¬ G.adj q.y i := by
  classical
  have ex : ∀ i, ext B.row C.row i → Left G q i → i ∈ A.row →
      Extra G q A.row B.row C.row i :=
    fun _ di li m => ⟨di,m,fun s => li.2.1 s.2⟩
  by_cases hit : ∃ i, Extra G q A.row B.row C.row i ∧ Must G q i
  · obtain ⟨w,ew,mw⟩ := hit
    refine ⟨Must G q,fun _ _ _ _ li lj => mustIndependent r.data li.1 lj.1,?_,?_⟩
    · intro i j di dj li lj ni nj
      exact oldIndependent r (.inl rfl) li.1 lj.1
        (fun m => ni (one ew (ex _ di li m) ▸ mw))
        (fun m => nj (one ew (ex _ dj lj m) ▸ mw))
    · intro i _ _ no
      exact ⟨Classical.byContradiction fun b => no (.inr b),fun e => no (.inl e)⟩
  · refine ⟨fun i => i ∉ A.row,fun _ _ _ _ li lj => oldIndependent r (.inl rfl) li.1 lj.1,
      ?_,?_⟩
    · intro i j di dj li lj ni nj e
      have eq := one (ex _ di li (Classical.byContradiction ni))
        (ex _ dj lj (Classical.byContradiction nj))
      subst j
      exact G.loopless i e
    · intro i di li ni
      have ei := ex _ di li (Classical.byContradiction ni)
      exact ⟨Classical.byContradiction fun b => hit ⟨i,ei,.inr b⟩,fun e => hit ⟨i,ei,.inl e⟩⟩

theorem bareAtLeft (r : Result G h A B C q) (f : Failure G n cap)
    (one : Single G q A.row B.row C.row)
    (right : ∀ i, Extra G q A.row B.row C.row i → ¬ G.adj q.x i) :
    ∃ p, Compulsory G q A.row B.row C.row p := by
  apply Classical.byContradiction
  intro none
  obtain ⟨F,front,back,forced⟩ := partitionLeft r one
  have off : ∀ i, ext B.row C.row i → G.adj q.x i → ¬ G.adj q.u i → i ∉ A.row :=
    fun i di xi no m => right i ⟨di,m,fun t => no t.1⟩ xi
  apply noSplit r f (F := F)
  refine ⟨front,back,?_,forced,?_,?_⟩
  · intro i j di dj ri rj
    exact oldIndependent r (.inr rfl) ri.1 rj.1 (off i di ri.1 ri.2.1) (off j dj rj.1 rj.2.1)
  · intro i di hi ui
    apply Classical.byContradiction
    intro bare
    have m : i ∈ A.row := Classical.byContradiction fun ni =>
      bare (r.ten.toValid.mark (.inl rfl) ni ui)
    exact none ⟨i,⟨di,m,fun t => bare ⟨ui,q.x,trivial,r.edge,G.symm t.2⟩⟩,ui,bare,hi⟩
  · intro i di _ xi
    by_cases ui : G.adj q.u i
    · exact ⟨xi,q.u,trivial,G.symm r.edge,G.symm ui⟩
    · exact r.ten.toValid.mark (.inr rfl) (off i di xi ui) xi

theorem reflectExtra :
    Extra G (mirror q) I K J z ↔ Extra G q I J K z := by
  simp only [Extra,ext,Tip,mirror]
  grind

theorem eitherArm (r : Result G h A B C q) (f : Failure G n cap)
    (one : Single G q A.row B.row C.row) :
    (∃ p, Compulsory G q A.row B.row C.row p) ∨
    (∃ p, Compulsory G (mirror q) A.row C.row B.row p) := by
  by_cases m : ∃ i, Extra G q A.row B.row C.row i ∧ G.adj q.x i
  · obtain ⟨i,ei,xi⟩ := m
    right
    apply bareAtLeft (reflect r) f (fun _ _ a b => one (reflectExtra.mp a) (reflectExtra.mp b))
    intro j ej uj
    have eq := one ei (reflectExtra.mp ej)
    subst j
    exact ei.2.2 ⟨uj,xi⟩
  · exact .inl (bareAtLeft r f one (fun i e a => m ⟨i,e,a⟩))

#print axioms reflect
#print axioms partitionLeft
#print axioms bareAtLeft
#print axioms eitherArm
end Erdos151.Closure127.Exceptional
