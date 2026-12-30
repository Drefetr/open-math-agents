import Twenty

/-!
A fallback quartet for the bare opposite crossing. Site 6 and one site
from each of two specified pairs are forced in the only case that need
not be paid by the ordinary assignment. The quartet may use deleted
labels outside the original six roots.
-/
namespace Erdos151.Mixed.Guard
open Erdos151.Return78 Erdos151.JointRepair
open Erdos151.SixCycle (Roots Site Enum Cap SplitCap labels output_enum)

variable {V : Type} {G : Graph V} {D : V → Prop} {p : Roots V}
    {g : V → Nat} {U : Site → V → Prop} {q : List V}

def shield (U : Site → V → Prop) (z : V) :=
  U 6 z ∨ (U 0 z ∧ U 3 z) ∨ (U 12 z ∧ U 14 z)

structure Rows (G : Graph V) (D : V → Prop) (p : Roots V) (g : V → Nat)
    (U : Site → V → Prop) (q : List V) : Prop where
  free : NoFour G (fun _ => True)
  distinct : p.all.Nodup
  out : ∀ i ∈ p.all, ¬D i
  edge : G.adj p.y p.v
  legal : Legal G D net U
  keep : ∀ i z, D z → contact g i z → U i z
  ordinary : Covers G D (fun r => r ∈ p.all) (fun r z => need p false r (g z))
  four : q.length = 4
  nd : q.Nodup
  away : ∀ i ∈ q, ¬D i
  backup : Covers G D (fun r => r ∈ q) (fun _ z => shield U z)

private theorem miss {b : List Site} {i : Nat} (n : ¬ Has b i) : Avoid b i :=
  fun s h e => n ⟨s,h,e⟩

theorem alternatives {b : List Site} (s : Valid b) (nd : p.all.Nodup) :
    (∃ l : List V, l.Sublist p.all ∧ b.length ≤ l.length ∧
      ∀ r ∈ l, ∀ i, need p false r i → Has b i) ∨
    (b.length = 4 ∧ 6 ∈ b ∧ (0 ∈ b ∨ 3 ∈ b) ∧ (12 ∈ b ∨ 14 ∈ b)) := by
  have ends : [p.y,p.l,p.v].Sublist p.base :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))
  have u : [p.u].Sublist [p.u,p.x] := .cons_cons _ (.cons _ .slnil)
  have x : [p.x].Sublist [p.u,p.x] := .cons _ (.cons_cons _ .slnil)
  have base : p.base.Sublist p.all := (List.Sublist.refl p.base).append
    (show ([] : List V).Sublist [p.u,p.x] from .cons _ (.cons _ .slnil))
  have short := ends.trans base
  simp [Roots.all,Roots.base] at nd
  by_cases h : Has b 3
  · left
    by_cases q : Has b 4
    · by_cases a : Has b 1
      · by_cases t : Has b 2
        · refine ⟨p.all, .refl _, s.all, ?_⟩
          simp [Roots.all, Roots.base, need]
          grind
        · refine ⟨_, (List.Sublist.refl p.base).append u, s.b (miss t), ?_⟩
          simp [Roots.base, need]
          grind
      · by_cases t : Has b 2
        · refine ⟨_, (List.Sublist.refl p.base).append x, s.a (miss a), ?_⟩
          simp [Roots.base, need]
          grind
        · refine ⟨_, base, s.ab (miss a) (miss t), ?_⟩
          simp [Roots.base, need]
          grind
    · refine ⟨_, base, s.t (miss q), ?_⟩
      simp [Roots.base, need]
      grind
  · by_cases t : Has b 2
    · left
      by_cases q : Has b 4
      · refine ⟨_, ends.append x, s.h (miss h), ?_⟩
        simp [need]
        grind
      · refine ⟨_,short,s.ht (miss h) (miss q),?_⟩
        simp [need]
        grind
    · by_cases four : 4 ≤ b.length
      · exact .inr ⟨Nat.le_antisymm (s.h (miss h)) four, s.forced (miss t) (miss h) four⟩
      · left
        refine ⟨_,short,show b.length ≤ 3 by omega,?_⟩
        simp [need]
        grind

theorem Rows.cap (d : Rows G D p g U q) {C : Nat} (bound : Cap G C) :
    SplitCap (output G net U) D C := by
  intro a b ha hb safe
  obtain ⟨old,ind,off⟩ := project G D net U d.legal safe
  have pay : ∀ (l : List V), l.Nodup → (∀ i ∈ l, ¬D i) → b.length ≤ l.length →
      Safe G (fun z => z ∈ a ∨ z ∈ l) → a.length + b.length ≤ C := by
    intro l hl out len back
    have nd : (a ++ l).Nodup := List.nodup_append.mpr
      ⟨ha,hl,fun x hx y hy e => out y hy (e ▸ old.1 x hx)⟩
    have z := bound (a ++ l) nd (by simpa only [List.mem_append] using back)
    rw [List.length_append] at z
    omega
  rcases alternatives (b := b) ⟨hb,ind⟩ d.distinct with ⟨l,sub,len,hits⟩ | ⟨len,s,t,w⟩
  · apply pay l (d.distinct.sublist sub) (fun x h => d.out x (sub.subset h)) len
    apply restore G D d.ordinary old (fun z h => sub.subset h)
    intro r z hr hz needz
    obtain ⟨i,hi,e⟩ := hits r hr (g z) needz
    refine off i z hi hz (d.keep i z (old.1 z hz) ⟨?_,e⟩)
    simp [need] at needz
    grind
  · apply pay q d.nd d.away (by simp [d.four,len])
    apply restore G D d.backup old (fun _ h => h)
    intro _ z _ hz sh
    have no : ∀ i ∈ b, ¬U i z := fun i hi => off i z hi hz
    rcases sh with c | ⟨c,e⟩ | ⟨c,e⟩
    · exact no _ s c
    · exact t.elim (fun h => no _ h c) (fun h => no _ h e)
    · exact w.elim (fun h => no _ h c) (fun h => no _ h e)

/-- All marked pairs come from marks of G inside the exterior. -/
private theorem old_marks (d : Rows G D p g U q) {a b : Sum V Site}
    (da : domain D a) (db : domain D b)
    (m : MarkedIn (output G net U) (domain D) a b) :
    ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ D x ∧ D y ∧
      MarkedIn G (fun _ => True) x y := by
  obtain ⟨ab,c,dc,ac,bc⟩ := m
  have no := no_site_triangle G D net _ d.legal
  have sym := @Graph.symm _ (output G net U)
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
private theorem fewer_marks (d : Rows G D p g U q)
    (old : List (V × V)) (new : List (Sum V Site × Sum V Site))
    (allOld : ∀ i j, MarkedIn G (fun _ => True) i j → (i,j) ∈ old)
    (nd : new.Nodup)
    (allNew : ∀ e ∈ new, domain D e.1 ∧ domain D e.2 ∧
      MarkedIn (output G net U) (domain D) e.1 e.2) : new.length < old.length := by
  let lift : V × V → Sum V Site × Sum V Site := fun e => (.inl e.1,.inl e.2)
  have lost := d.ordinary.safe.2.1 p.y p.v (by simp [Roots.all, Roots.base])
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
The output is the induced domain of output G net U on the enumerated labels. -/
theorem recover_guarded (rows : Rows G D p g U q) {R : V → Prop} {C : Nat} (bound : Cap G C)
    (oldR exterior : List V) (_small : Enum R oldR) (big : Enum D exterior)
    (five : exterior.length = oldR.length + 5) :
    Enum (domain D : Sum V Site → Prop) (labels exterior) ∧
    (labels exterior).length = oldR.length + 20 ∧
    NoFour (output G net U) (domain D) ∧ SplitCap (output G net U) D C ∧
    (∀ old : List (V × V), ∀ new : List (Sum V Site × Sum V Site),
      (∀ i j, MarkedIn G (fun _ => True) i j → (i,j) ∈ old) →
      new.Nodup →
      (∀ e ∈ new, domain D e.1 ∧ domain D e.2 ∧
        MarkedIn (output G net U) (domain D) e.1 e.2) →
      new.length < old.length) := by
  have free := no_four G D net _ rows.legal
    (fun a b c e _ _ _ _ => rows.free a b c e trivial trivial trivial trivial)
  refine ⟨output_enum big, ?_, free, rows.cap bound, fewer_marks rows⟩
  simp [labels,five]

#print axioms Valid.forced
#print axioms alternatives
#print axioms Rows.cap
#print axioms recover_guarded
end Erdos151.Mixed.Guard
