import SplitSites

/-!
Two guard assignments on the same exterior. They differ only in who
takes responsibility for a tip shared by ux and vw. The site selection
chooses the assignment, with no change to the output graph.
-/
namespace Erdos151.Mixed
open Erdos151.Return78 Erdos151.JointRepair
open Erdos151.SixCycle (Roots Site Enum Cap SplitCap labels output_enum)

variable {V : Type} {G : Graph V} {D : V → Prop} {p : Roots V}
    {g : V → Nat}

def contact (g : V → Nat) (i : Site) (z : V) := tag i ≠ 0 ∧ tag i = g z

def repair (G : Graph V) (g : V → Nat) := output G net (contact g)

/-- The ordinary assignment charges H to w,u. The other assignment
charges H to w,x and adds the secondary guard P to u. -/
def need (p : Roots V) (alt : Bool) (r : V) (i : Nat) : Prop :=
  (r = p.w ∧ i = 3) ∨
  (r = p.u ∧ (i = 1 ∨ i = 4 ∨ i = if alt then 5 else 3)) ∨
  (r = p.x ∧ (i = 2 ∨ i = 4 ∨ (alt = true ∧ i = 3)))

structure Tests (G : Graph V) (D : V → Prop) (p : Roots V) (g : V → Nat) : Prop where
  free : NoFour G (fun _ => True)
  distinct : p.all.Nodup
  out : ∀ i ∈ p.all, ¬D i
  edge : G.adj p.y p.v
  rows : ∀ z t, D z → D t → g z ≠ 0 → g z = g t → ¬ G.adj z t
  guards : ∀ alt, Covers G D (fun r => r ∈ p.all) (fun r z => need p alt r (g z))

theorem Tests.legal (d : Tests G D p g) : Legal G D net (contact g) := by
  refine ⟨tri, ?_, ?_⟩
  · intro i z t dz dt a b
    exact d.rows z t dz dt (a.2 ▸ a.1) (a.2.symm.trans b.2)
  · intro i j z e _ a b
    exact a.1 (sep i j e (a.2.trans b.2.symm))

def Has (b : List Site) (i : Nat) := ∃ s ∈ b, tag s = i

private theorem miss {b : List Site} {i : Nat} (n : ¬ Has b i) : Avoid b i :=
  fun s h e => n ⟨s,h,e⟩

private theorem choose {b : List Site} (s : Valid b) (nd : p.all.Nodup) :
    ∃ (alt : Bool) (l : List V), l.Sublist p.all ∧ b.length ≤ l.length ∧
        ∀ r ∈ l, ∀ i, need p alt r i → Has b i := by
  have ends : [p.y,p.l,p.v].Sublist p.base :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))
  have u : [p.u].Sublist [p.u,p.x] := .cons_cons _ (.cons _ .slnil)
  have x : [p.x].Sublist [p.u,p.x] := .cons _ (.cons_cons _ .slnil)
  have base : p.base.Sublist p.all := (List.Sublist.refl p.base).append
    (show ([] : List V).Sublist [p.u,p.x] from .cons _ (.cons _ .slnil))
  have short := ends.trans base
  simp [Roots.all,Roots.base] at nd
  by_cases h : Has b 3
  · by_cases q : Has b 4
    · by_cases a : Has b 1
      · by_cases t : Has b 2
        · refine ⟨false, p.all, .refl _, s.all, ?_⟩
          simp [Roots.all, Roots.base, need]
          grind
        · refine ⟨false, _, (List.Sublist.refl p.base).append u, s.b (miss t), ?_⟩
          simp [Roots.base, need]
          grind
      · by_cases t : Has b 2
        · refine ⟨false, _, (List.Sublist.refl p.base).append x, s.a (miss a), ?_⟩
          simp [Roots.base, need]
          grind
        · refine ⟨false, _, base, s.ab (miss a) (miss t), ?_⟩
          simp [Roots.base, need]
          grind
    · refine ⟨false, _, base, s.t (miss q), ?_⟩
      simp [Roots.base, need]
      grind
  · by_cases q : Has b 4
    · by_cases t : Has b 2
      · refine ⟨false, _, ends.append x, s.h (miss h), ?_⟩
        simp [need]
        grind
      · by_cases a : Has b 1
        · by_cases f : Has b 5
          · refine ⟨true, _, ends.append u, s.h (miss h), ?_⟩
            simp [need]
            grind
          · refine ⟨false, _, short, s.bhp (miss t) (miss h) (miss f), ?_⟩
            simp [need]
            grind
        · refine ⟨false, _, short, s.abh (miss a) (miss t) (miss h), ?_⟩
          simp [need]
          grind
    · refine ⟨false, _, short, s.ht (miss h) (miss q), ?_⟩
      simp [need]
      grind

theorem Tests.cap (d : Tests G D p g) {C : Nat} (bound : Cap G C) :
    SplitCap (repair G g) D C := by
  intro a b ha hb safe
  obtain ⟨old,ind,off⟩ := project G D net _ d.legal safe
  obtain ⟨alt,l,sub,len,hits⟩ := choose (b := b) ⟨hb,ind⟩ d.distinct
  have back := restore G D (d.guards alt) (D := fun z => z ∈ l) old
    (fun z h => sub.subset h) (by
      intro r z hr hz w
      obtain ⟨i,hi,e⟩ := hits r hr (g z) w
      apply off i z hi hz
      refine ⟨?_,e⟩
      simp [need] at w
      split at w <;> grind)
  have nd : (a ++ l).Nodup := List.nodup_append.mpr
    ⟨ha,d.distinct.sublist sub,fun x hx y hy e => d.out y (sub.subset hy) (e ▸ old.1 x hx)⟩
  have z := bound (a ++ l) nd (by simpa only [List.mem_append] using back)
  rw [List.length_append] at z
  omega

/-- All marked pairs come from marks of G inside the exterior. -/
theorem old_marks (d : Tests G D p g) {a b : Sum V Site}
    (da : domain D a) (db : domain D b)
    (m : MarkedIn (repair G g) (domain D) a b) :
    ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ D x ∧ D y ∧
      MarkedIn G (fun _ => True) x y := by
  obtain ⟨ab,c,dc,ac,bc⟩ := m
  have no := no_site_triangle G D net _ d.legal
  have sym := @Graph.symm _ (repair G g)
  cases a with
  | inr i => exact False.elim (no i b c db dc ⟨ab,ac,bc⟩)
  | inl x =>
    cases b with
    | inr j => exact False.elim (no j (.inl x) c da dc ⟨sym ab,bc,ac⟩)
    | inl y =>
      cases c with
      | inr k => exact False.elim (no k (.inl x) (.inl y) da db ⟨ac,bc,ab⟩)
      | inl z => exact ⟨x,y,rfl,rfl,da,db,ab,z,trivial,ac,bc⟩

/-- The output has fewer marks. Count oriented marked pairs once in
each direction. The new list may also be any duplicate-free sublist. -/
theorem fewer_marks (d : Tests G D p g)
    (old : List (V × V)) (new : List (Sum V Site × Sum V Site))
    (allOld : ∀ i j, MarkedIn G (fun _ => True) i j → (i,j) ∈ old)
    (nd : new.Nodup)
    (allNew : ∀ e ∈ new, domain D e.1 ∧ domain D e.2 ∧
      MarkedIn (repair G g) (domain D) e.1 e.2) : new.length < old.length := by
  let lift : V × V → Sum V Site × Sum V Site := fun e => (.inl e.1,.inl e.2)
  have lost := (d.guards false).safe.2.1 p.y p.v (by simp [Roots.all, Roots.base])
    (by simp [Roots.all, Roots.base]) d.edge
  have nx : lift (p.y,p.v) ∉ new := fun h => d.out p.y (by simp [Roots.all, Roots.base]) (allNew _ h).1
  have dup := List.nodup_cons.mpr (And.intro nx nd)
  have sub : lift (p.y,p.v) :: new ⊆ old.map lift := by
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact List.mem_map.mpr ⟨(p.y,p.v),allOld _ _ lost,rfl⟩
    obtain ⟨da,db,ab⟩ := allNew _ h
    obtain ⟨x,y,ex,ey,_,_,xy⟩ := old_marks d da db ab
    exact List.mem_map.mpr ⟨(x,y),allOld _ _ xy,Prod.ext ex.symm ey.symm⟩
  have len := dup.length_le_of_subset sub
  simpa [Nat.lt_iff_add_one_le] using len

/-- Uniform recovery of the twenty labels. The smaller remainder is
listed by oldR. The five reopened labels are counted in the larger one.
The output is the induced domain of repair G g on the enumerated labels. -/
theorem recover_twenty (rows : Tests G D p g) {R : V → Prop} {C : Nat} (bound : Cap G C)
    (oldR exterior : List V) (_small : Enum R oldR) (big : Enum D exterior)
    (five : exterior.length = oldR.length + 5) :
    Enum (domain D : Sum V Site → Prop) (labels exterior) ∧
    (labels exterior).length = oldR.length + 20 ∧
    NoFour (repair G g) (domain D) ∧ SplitCap (repair G g) D C ∧
    (∀ old : List (V × V), ∀ new : List (Sum V Site × Sum V Site),
      (∀ i j, MarkedIn G (fun _ => True) i j → (i,j) ∈ old) →
      new.Nodup →
      (∀ e ∈ new, domain D e.1 ∧ domain D e.2 ∧
        MarkedIn (repair G g) (domain D) e.1 e.2) →
      new.length < old.length) := by
  have free := no_four G D net _ rows.legal
    (fun a b c e _ _ _ _ => rows.free a b c e trivial trivial trivial trivial)
  refine ⟨output_enum big, ?_, free, rows.cap bound, fewer_marks rows⟩
  simp [labels,five]

#print axioms Tests.legal
#print axioms Tests.cap
#print axioms fewer_marks
#print axioms recover_twenty
end Erdos151.Mixed
