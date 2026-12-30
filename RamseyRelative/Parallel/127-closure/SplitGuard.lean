import MixedRows
import Twenty

namespace Erdos151.Closure127.Exceptional
open Erdos151.Return78 Erdos151.JointRepair Erdos151.Closure127.Two
open Erdos151.Closure127.Ambient Erdos151.Closure127.Mixed
open Erdos151.SixCycle (Roots output_enum)
open Erdos151.Mixed (Tests need repair net)

variable {V : Type} {G : Graph V} {h p z t : V} {n cap : Nat}
    {A B C : BlockRow V} {q : Cycle V} {J K : List V}

def pack (q : Cycle V) : Roots V := ⟨q.y,q.l,q.v,q.w,q.u,q.x⟩

/-- The fifteen sites have exactly the order of the two deleted rows.
Use the upstream split-site theorem on the actual enlarged exterior. -/
theorem impossible (r : Result G h A B C q) (f : Failure G n cap)
    {g : V → Nat} (test : Tests G (ext B.row C.row) (pack q) g) : False := by
  let D := ext B.row C.row
  obtain ⟨L,en,len⟩ := r.exterior f
  have ev := output_enum (D := D) (l := L) en
  have size : (Erdos151.SixCycle.labels L).length = n := by simpa [Erdos151.SixCycle.labels] using len
  let F := repair G g
  have k4 : NoFour F (domain D) := JointRepair.no_four G D net _ test.legal
    (fun _ _ _ _ _ _ _ _ => f.free _ _ _ _ trivial trivial trivial trivial)
  have eq : (fun i => i ∈ Erdos151.SixCycle.labels L) = domain D :=
    funext fun i => propext (ev.2 i)
  have bd : Cap F (domain D) cap := by
    intro l nd ok
    obtain ⟨a,b,na,nb,m,e⟩ := splitList l nd
    rw [e] at ok
    rw [m]
    exact test.cap f.bound a b na nb ok
  obtain ⟨old,_,marks,minimal⟩ := f.minimum
  obtain ⟨new,nd,le,sub⟩ := minimal _ F (Erdos151.SixCycle.labels L) ev.1 size
    (by rw [eq]; exact k4) (by rw [eq]; exact bd)
  have strict := Erdos151.Mixed.fewer_marks test old new (fun i j => (marks i j).mpr) nd
    (by
      intro e he
      obtain ⟨ha,hb,m⟩ := sub e he
      rw [eq] at m
      exact ⟨(ev.2 _).mp ha,(ev.2 _).mp hb,m⟩)
  omega

def High (G : Graph V) (q : Cycle V) (z : V) := G.adj q.v z ∧ G.adj q.w z
def Tip (G : Graph V) (q : Cycle V) (z : V) := G.adj q.u z ∧ G.adj q.x z
def Mark (G : Graph V) (x z : V) := MarkedIn G (fun _ => True) x z
def Left (G : Graph V) (q : Cycle V) (z : V) :=
  G.adj q.u z ∧ ¬ G.adj q.x z ∧ ¬ High G q z
def Right (G : Graph V) (q : Cycle V) (z : V) :=
  G.adj q.x z ∧ ¬ G.adj q.u z ∧ ¬ High G q z

/-- Front and its complement split the exclusive side at u.
The back class is charged only in the second assignment. -/
structure Split (G : Graph V) (q : Cycle V) (D F : V → Prop) : Prop where
  front : ∀ i j, D i → D j → Left G q i → Left G q j → F i → F j → ¬ G.adj i j
  back : ∀ i j, D i → D j → Left G q i → Left G q j → ¬ F i → ¬ F j → ¬ G.adj i j
  right : ∀ i j, D i → D j → Right G q i → Right G q j → ¬ G.adj i j
  forced : ∀ i, D i → Left G q i → ¬ F i → Mark G q.u i ∧ ¬ G.adj q.y i
  highU : ∀ i, D i → High G q i → G.adj q.u i → Mark G q.u i
  highX : ∀ i, D i → High G q i → G.adj q.x i → Mark G q.x i

open Classical in
noncomputable def code (G : Graph V) (q : Cycle V) (F : V → Prop) (z : V) : Nat :=
  if High G q z then 3
  else if Tip G q z then 4
  else if G.adj q.u z then (if F z then 1 else 5)
  else if G.adj q.x z then 2 else 0

variable {F : V → Prop}

theorem tipFree (free : NoFour G (fun _ => True)) {a b : V} (e : G.adj a b)
    (az : G.adj a z) (bz : G.adj b z) (at' : G.adj a t) (bt : G.adj b t) :
    ¬ G.adj z t := free a b z t trivial trivial trivial trivial e az at' bz bt

theorem colors (d : Data G q J K) (ux : G.adj q.u q.x) (s : Split G q (ext J K) F)
    (dz : ext J K z) (dt : ext J K t) (nz : code G q F z ≠ 0)
    (eq : code G q F z = code G q F t) : ¬ G.adj z t := by
  have first := s.front z t dz dt
  have last := s.back z t dz dt
  have other := s.right z t dz dt
  have tips := tipFree d.free ux (z := z) (t := t)
  have high : High G q z → High G q t → ¬ G.adj z t :=
    fun i j => tipFree d.free (frames d).1.vw i.1 i.2 j.1 j.2
  unfold code at nz eq
  unfold Left at first last
  unfold Right at other
  unfold Tip at nz eq
  grind

def Charge (q : Cycle V) (G : Graph V) (F : V → Prop) (alt : Bool) (i z : V) :=
  need (pack q) alt i (code G q F z)

theorem highMiss (d : Data G q J K) (dz : ext J K z) (hz : High G q z) :
    ¬ G.adj q.y z ∧ ¬ G.adj q.l z :=
  ⟨fun e => dz.1 (d.j.toValid.tip ⟨d.yv,e,hz.1⟩),
   fun e => dz.2 (d.k.toValid.tip ⟨d.wl,hz.2,e⟩)⟩

/-- Off its guard, a u-contact lies in H or the back class according
to the assignment. In either case the spoke is marked and misses y. -/
theorem openU (d : Data G q J K) (s : Split G q (ext J K) F)
    {alt : Bool} (dz : ext J K z) (uz : G.adj q.u z) (no : ¬ Charge q G F alt q.u z) :
    Mark G q.u z ∧ ¬ G.adj q.y z ∧
      (if alt then High G q z else Left G q z ∧ ¬ F z) := by
  have hi := s.highU z dz
  have miss := highMiss d dz
  have lo := s.forced z dz
  unfold Charge need pack code Tip at no
  unfold Left at lo ⊢
  cases alt <;> simp [uz] at no ⊢ <;> grind

theorem openX (d : Data G q J K) (s : Split G q (ext J K) F)
    {alt : Bool} (dz : ext J K z) (xz : G.adj q.x z) (no : ¬ Charge q G F alt q.x z) :
    Mark G q.x z ∧ ¬ G.adj q.l z ∧ High G q z ∧ alt = false := by
  have hi := s.highX z dz
  have miss := highMiss d dz
  unfold Charge need pack code Tip at no
  cases alt <;> simp [xz] at no ⊢ <;> grind


theorem packed {i : V} : i ∈ (pack q).all ↔ paid q.left i ∨ i = q.u ∨ i = q.x := by
  simp [pack,Roots.all,Roots.base,paid,base,Cycle.left]
  grind

theorem sameRoots {i : V} : i ∈ (pack q).all ↔ i ∈ q.all := by
  simp [pack,Roots.all,Roots.base,Cycle.all]
  grind

theorem cover (d : Data G q J K) (s : Split G q (ext J K) F) (alt : Bool) :
    Covers G (ext J K) (fun i => i ∈ (pack q).all) (Charge q G F alt) := by
  have l := (frames d).1
  have high : ∀ i j, High G q i → High G q j → ¬ G.adj i j :=
    fun _ _ a b => tipFree d.free l.vw a.1 a.2 b.1 b.2
  refine ⟨?_,?_,?_,?_⟩
  · simp only [sameRoots]
    exact d.hubSafe
  · intro i w hi dw e no
    rcases packed.mp hi with m|rfl|rfl
    · exact l.marked i w m dw e
    · exact (openU d s dw e no).1
    · exact (openX d s dw e no).1
  · intro i a b hi da db t' _
    apply Classical.byContradiction
    intro no
    have na := fun e => no (.inl e)
    have nb := fun e => no (.inr e)
    rcases packed.mp hi with m|rfl|rfl
    · exact l.single i a b m da db t'
    · have u := (openU d s da t'.1 na).2.2
      have v := (openU d s db t'.2.1 nb).2.2
      cases alt
      · exact s.back a b da db u.1 v.1 u.2 v.2 t'.2.2
      · exact high a b u v t'.2.2
    · exact high a b (openX d s da t'.1 na).2.2.1 (openX d s db t'.2.1 nb).2.2.1 t'.2.2
  · intro i j w hi hj dw t'
    apply Classical.byContradiction
    intro no
    have ni := fun e => no (.inl e)
    have nj := fun e => no (.inr e)
    have both : G.adj q.u w → G.adj q.x w →
        ¬ Charge q G F alt q.u w → ¬ Charge q G F alt q.x w → False := by
      intro uw xw nu nx
      have shape := (openU d s dw uw nu).2.2
      have eq := (openX d s dw xw nx).2.2.2
      rw [eq] at shape
      exact shape.1.2.1 xw
    rcases packed.mp hi with m|rfl|rfl <;> rcases packed.mp hj with k|rfl|rfl
    · obtain ⟨a,hz⟩ := l.crossing i j w m k dw t'
      have w3 : code G q F w = 3 := if_pos (show High G q w from hz.2)
      exact a.elim (fun e => ni (.inl ⟨e,w3⟩)) (fun e => nj (.inl ⟨e,w3⟩))
    · exact (openU d s dw t'.2.2 nj).2.1 (d.leftExtra m dw (swapTri t'))
    · exact (openX d s dw t'.2.2 nj).2.1 (d.rightExtra m dw (swapTri t'))
    · exact (openU d s dw t'.2.1 ni).2.1 (d.leftExtra k dw t')
    · exact G.loopless _ t'.1
    · exact both t'.2.1 t'.2.2 ni nj
    · exact (openX d s dw t'.2.1 ni).2.1 (d.rightExtra k dw t')
    · exact both t'.2.2 t'.2.1 nj ni
    · exact G.loopless _ t'.1

theorem noSplit (r : Result G h A B C q) (f : Failure G n cap)
    (s : Split G q (ext B.row C.row) F) : False := by
  have d := r.data
  apply impossible r f (g := code G q F)
  refine ⟨d.free,?_,?_,d.yv,fun _ _ => colors d r.edge s,cover d s⟩
  · have nd := d.distinct
    simp [Cycle.all] at nd
    simp [pack,Roots.all,Roots.base]
    grind
  · intro i hi
    rcases packed.mp hi with m|m|m
    · exact (frames d).1.outside i (.inl m)
    · exact (frames d).1.outside i (.inr m)
    · exact (frames d).2.outside i (.inr m)

#print axioms impossible
#print axioms colors
#print axioms cover
#print axioms noSplit
end Erdos151.Closure127.Exceptional
