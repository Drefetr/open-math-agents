import SixRoots

/-!
From ambient pair rows to the repaired graph. D is the common exterior
of two paid rows. R is the smaller exterior before the private tips return.
-/
namespace Erdos151.SixCycle
open Erdos151.Return78 Erdos151.JointRepair

variable {V : Type} {G : Graph V} {D R : V → Prop} {p : Roots V}

def ReturnsAt (G : Graph V) (D : V → Prop) (a b : V) : Prop :=
  ∀ E : V → Prop, (∀ z, E z → D z) → Safe G E →
    Safe G (fun z => E z ∨ z = a ∨ z = b)

private theorem tiny (x y : V)
    (h : G.adj x y → MarkedIn G (fun _ => True) x y) :
    Safe G (fun z => z = x ∨ z = y) := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · rintro a b (rfl|rfl) (rfl|rfl) ab
    · exact (G.loopless _ ab).elim
    · exact h ab
    · obtain ⟨_,z,_,bz,az⟩ := h (G.symm ab)
      exact ⟨ab,z,trivial,az,bz⟩
    · exact (G.loopless _ ab).elim
  · rintro a b c (rfl|rfl) (rfl|rfl) (rfl|rfl) ⟨ab,ac,bc⟩
    all_goals exact G.loopless _ (by assumption)

theorem ReturnsAt.clean {a b r : V} (f : ReturnsAt G D a b)
    (hr : r = a ∨ r = b) : Clean G D r := by
  constructor
  · intro z dz rz
    have e := f _ (by rintro t (rfl|rfl) <;> assumption)
      (tiny z z (fun h => (G.loopless _ h).elim))
    exact e.2.1 r z (.inr hr) (.inl (.inl rfl)) rz
  · intro z t dz dt tr
    have e := f _ (by rintro s (rfl|rfl) <;> assumption)
      (tiny z t (fun h => ⟨h,r,trivial,G.symm tr.1,G.symm tr.2.1⟩))
    exact e.2.2 r z t (.inr hr) (.inl (.inl rfl)) (.inl (.inr rfl)) tr

/-- Two paid pairs return on D. The third returns off their union and its
own row. The only labels reopened from the third row are tips of ux. -/
structure Rows (G : Graph V) (D R : V → Prop) (p : Roots V) : Prop where
  free : NoFour G (fun _ => True)
  distinct : p.all.Nodup
  out : ∀ i ∈ p.all, ¬D i
  safe : Safe G (fun i => i ∈ p.all)
  yv : G.adj p.y p.v
  lw : G.adj p.l p.w
  ux : G.adj p.u p.x
  left : ReturnsAt G D p.y p.v
  right : ReturnsAt G D p.l p.w
  third : ReturnsAt G R p.u p.x
  reopen : ∀ z, D z → R z ∨ (G.adj p.u z ∧ G.adj p.x z)
  crossing : ∀ i ∈ p.base, ∀ j ∈ p.base, ∀ z, D z → Triangle G i j z →
    (i = p.v ∧ j = p.w) ∨ (i = p.w ∧ j = p.v)

theorem Rows.input (f : Rows G D R p) : Input G D p := by
  have side : ∀ r ∈ [p.u,p.x], Clean G R r := by
    intro r hr
    apply f.third.clean
    simpa using hr
  have remains : ∀ r z, D z → Side G p r z → R z := by
    intro r z dz a
    exact (f.reopen z dz).resolve_right (fun t => a.2.2 ⟨t.1,t.2,a.2.1⟩)
  refine ⟨f.free,f.distinct,f.out,f.safe,f.yv,f.lw,?_,f.crossing,?_,?_,?_⟩
  · intro i hi
    simp [Roots.base] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact f.left.clean (.inl rfl)
    · exact f.right.clean (.inl rfl)
    · exact f.left.clean (.inr rfl)
    · exact f.right.clean (.inr rfl)
  · intro z t _ _ a b zt
    exact f.free p.u p.x z t trivial trivial trivial trivial
      f.ux a.1 b.1 a.2.1 b.2.1 zt
  · intro r hr z t dz dt a b zt
    exact (side r hr).2 z t (remains r z dz a) (remains r t dt b) ⟨a.1,b.1,zt⟩
  · intro r hr z dz _ rz
    rcases f.reopen z dz with old|⟨uz,xz⟩
    · exact (side r hr).1 z old rz
    simp at hr
    rcases hr with rfl|rfl
    · exact ⟨rz,p.x,trivial,f.ux,G.symm xz⟩
    · exact ⟨rz,p.u,trivial,G.symm f.ux,G.symm uz⟩

/-- The output has fewer marks. Count oriented marked pairs once in
each direction. The new list may also be any duplicate-free sublist. -/
theorem fewer_marks (d : Input G D p)
    (old : List (V × V)) (new : List (Sum V Site × Sum V Site))
    (allOld : ∀ i j, MarkedIn G (fun _ => True) i j → (i,j) ∈ old)
    (nd : new.Nodup)
    (allNew : ∀ e ∈ new, domain D e.1 ∧ domain D e.2 ∧
      MarkedIn (repair G p) (domain D) e.1 e.2) : new.length < old.length := by
  let lift : V × V → Sum V Site × Sum V Site := fun e => (.inl e.1,.inl e.2)
  have lost := lost_mark d
  have nx : lift (p.y,p.v) ∉ new := fun h => lost.2.1 (allNew _ h).1
  have dup := List.nodup_cons.mpr (And.intro nx nd)
  have sub : lift (p.y,p.v) :: new ⊆ old.map lift := by
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact List.mem_map.mpr ⟨(p.y,p.v),allOld _ _ lost.1,rfl⟩
    obtain ⟨da,db,ab⟩ := allNew _ h
    obtain ⟨x,y,ex,ey,_,_,xy⟩ := old_marks d da db ab
    exact List.mem_map.mpr ⟨(x,y),allOld _ _ xy,Prod.ext ex.symm ey.symm⟩
  have len := dup.length_le_of_subset sub
  simpa [Nat.lt_iff_add_one_le] using len

/-- A finite domain, enumerated without repetitions. -/
def Enum {T : Type} (U : T → Prop) (l : List T) :=
  l.Nodup ∧ ∀ z, z ∈ l ↔ U z

private theorem injective_map {T U : Type} (f : T → U)
    (h : ∀ x y, f x = f y → x = y) {l : List T} (nd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨out, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro he
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp he
    exact out (h _ _ eq ▸ hy)

def labels (l : List V) : List (Sum V Site) :=
  l.map Sum.inl ++ (List.finRange 15).map Sum.inr

theorem output_enum {l : List V} (h : Enum D l) :
    Enum (domain D : Sum V Site → Prop) (labels l) := by
  constructor
  · refine List.nodup_append.mpr ⟨injective_map _ (by simp) h.1,
      injective_map _ (by simp) (List.nodup_finRange 15), ?_⟩
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    contradiction
  · rintro (a|b)
    · simp [labels,domain,h.2]
    · simp [labels,domain]

def Cap (G : Graph V) (C : Nat) :=
  ∀ l : List V, l.Nodup → Safe G (fun z => z ∈ l) → l.length ≤ C

def SplitCap (F : Graph (Sum V Site)) (D : V → Prop) (C : Nat) :=
  ∀ (a : List V) (b : List Site), a.Nodup → b.Nodup →
    SafeIn F (domain D) (parts (fun z => z ∈ a) (fun i => i ∈ b)) →
    a.length + b.length ≤ C

/-- Uniform recovery of the nineteen labels. The smaller remainder is
listed by oldR. The four reopened tips are counted in the larger one.
The output is the induced domain of repair G p on the enumerated labels. -/
theorem recover_nineteen (rows : Rows G D R p) {C : Nat} (bound : Cap G C)
    (oldR exterior : List V) (_small : Enum R oldR) (big : Enum D exterior)
    (four : exterior.length = oldR.length + 4) :
    Enum (domain D : Sum V Site → Prop) (labels exterior) ∧
    (labels exterior).length = oldR.length + 19 ∧
    NoFour (repair G p) (domain D) ∧ SplitCap (repair G p) D C ∧
    (∀ old : List (V × V), ∀ new : List (Sum V Site × Sum V Site),
      (∀ i j, MarkedIn G (fun _ => True) i j → (i,j) ∈ old) →
      new.Nodup →
      (∀ e ∈ new, domain D e.1 ∧ domain D e.2 ∧
        MarkedIn (repair G p) (domain D) e.1 e.2) →
      new.length < old.length) := by
  have d := rows.input
  refine ⟨output_enum big, ?_, repair_free d, repair_cap d bound, fewer_marks d⟩
  simp [labels,four]

#print axioms Rows.input
#print axioms fewer_marks
#print axioms output_enum
#print axioms recover_nineteen
end Erdos151.SixCycle
