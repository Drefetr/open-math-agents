import order67_lean.master.Eight36
import order67_lean.master.TwoTwins36

/-! If all three zero outsiders of a busy twelve have two high contacts,
there is no spare position in any of their neighbourhoods.  Two marked
neighbours of each zero meet both its anchors.  Neither can be a repeated
user, so the three repeat counts have to be 4, 5 and 5. -/
namespace Erdos151.Order67.Master.Spend36.Seven
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
variable {G : Host} {x a b c p q r i : V}

theorem sumOr {S T : Set67} (h : ∀ i, S i → ¬ T i) :
    count (fun i => S i ∨ T i) = count S + count T :=
  Nat.le_antisymm (count_cover_le fun _ a => a)
    (count_disjoint_le (fun _ a => .inl a) (fun _ a => .inr a) h)

def pair (a b : V) : Set67 := fun i => i = a ∨ i = b

theorem pairCount (ne : a ≠ b) : count (pair a b) = 2 := by
  unfold pair
  rw [sumOr (S := fun i => i = a) (T := fun i => i = b)
    (fun _ u v => ne (u.symm.trans v)),count_singleton,count_singleton]

structure Frame (G : Host) (x a b c p q r : V) : Prop where
  f : Facts G
  stop : NoSigning G
  part : Exterior G
  d : Reduction.bareDegree G x = 12
  k : count (double35 G x) = 7
  ha : zeros G x a
  hb : zeros G x b
  hc : zeros G x c
  tri : Reduction.Tri G a b c
  ta : highBare G a = 2
  tb : highBare G b = 2
  tc : highBare G c = 2
  xp : Reduction.Bare G x p
  xq : Reduction.Bare G x q
  xr : Reduction.Bare G x r
  pb : G.adj p b
  pc : G.adj p c
  qc : G.adj q c
  qa : G.adj q a
  ra : G.adj r a
  rb : G.adj r b

def core (b c q r : V) : Set67 := fun i => pair b c i ∨ pair q r i
def twin (G : Host) (a q r : V) : Set67 :=
  fun i => (marked G).adj a i ∧ G.adj i q ∧ G.adj i r
def again (G : Host) (x a b c : V) : Set67 :=
  fun i => users G x a i ∧ (users G x b i ∨ users G x c i)

namespace Frame
variable (h : Frame G x a b c p q r)
include h

theorem rot : Frame G x b c a q r p :=
  ⟨h.f,h.stop,h.part,h.d,h.k,h.hb,h.hc,h.ha,h.tri.rotate,h.tb,h.tc,h.ta,
    h.xq,h.xr,h.xp,h.qc,h.qa,h.ra,h.rb,h.pb,h.pc⟩

theorem off : ¬ G.adj p a := fun e => h.f.free p a b c e h.pb h.pc h.tri

theorem diff : q ≠ r := fun e => h.rot.off (e.symm ▸ h.rb)

theorem aq : (marked G).adj a q := ⟨G.symm h.qa,c,h.tri.2.2,G.symm h.qc⟩

theorem ar : (marked G).adj a r := ⟨G.symm h.ra,b,G.symm h.tri.1,G.symm h.rb⟩

theorem coreMark (u : core b c q r i) : (marked G).adj a i := by
  rcases u with (rfl|rfl)|(rfl|rfl)
  · exact h.tri.mark
  · exact (marked G).symm h.tri.rotate.rotate.mark
  · exact h.aq
  exact h.ar

theorem coreCount : count (core b c q r) = 4 := by
  have bc : b ≠ c := fun e => G.loopless _ (e ▸ h.tri.2.1)
  have dis : ∀ i, pair b c i → ¬ pair q r i := by
    rintro _ (rfl|rfl) (rfl|rfl)
    · exact h.hb.2.1 h.xq.1
    · exact h.hb.2.1 h.xr.1
    · exact h.hc.2.1 h.xq.1
    exact h.hc.2.1 h.xr.1
  unfold core
  rw [sumOr dis,pairCount bc,pairCount h.diff]

theorem userAway (u : users G x a i) : ¬ core b c q r i := by
  rintro ((rfl|rfl)|(rfl|rfl))
  · exact (user_off u).2.2 h.hb
  · exact (user_off u).2.2 h.hc
  · exact (user_off u).2.1 h.xq.1
  exact (user_off u).2.1 h.xr.1

theorem occupied :
    degree G a = 13 ∧ count (users G x a) = 7 ∧
      ∀ i, G.adj a i → Reduction.Bare G a i ∧ high G i ∨
        users G x a i ∨ core b c q r i := by
  let H := fun i => Reduction.Bare G a i ∧ high G i
  let U := fun i => users G x a i ∨ core b c q r i
  let D := fun i => H i ∨ U i
  have dh : count H = 2 := h.ta
  have du : count U = count (users G x a) + 4 := by
    unfold U
    rw [sumOr (fun _ u => h.userAway u),h.coreCount]
  have dd : count D = count H + count U := by
    apply sumOr
    rintro i hi (u|e)
    · exact (user_off u).1 hi.2
    exact hi.1.2 (h.coreMark e).2
  have le : ∀ i, D i → G.adj a i := by
    rintro i (hi|u|e)
    · exact hi.1.1
    · exact u.1.1
    exact (h.coreMark e).1
  have sub : count D ≤ degree G a := count_mono le
  have := many_users h.f.cap h.d h.ha
  have := h.k
  have := degree_le h.f.free h.f.cap a
  refine ⟨by omega,by omega,?_⟩
  intro i ai
  apply Classical.byContradiction
  intro no
  have lt : count D < degree G a := count_lt le ai no
  omega

theorem onlyAnchors (e : anchors G x a i) : pair q r i := by
  rcases h.occupied.2.2 i e.2 with u|u|((rfl|rfl)|t)
  · exact False.elim (h.ha.2.2 ⟨i,e.1,G.symm u.1.1,fun ⟨_,s,t⟩ => u.1.2 ⟨_,t,s⟩⟩)
  · exact False.elim ((user_off u).2.1 e.1.1)
  · exact False.elim (h.hb.2.1 e.1.1)
  · exact False.elim (h.hc.2.1 e.1.1)
  exact t

theorem touch (u : users G x a i) (m : (marked G).adj a i) : G.adj i q ∨ G.adj i r := by
  rcases u.1.2 with b|⟨j,t,e⟩
  · exact False.elim (b.2 m.2)
  rcases h.onlyAnchors t with rfl|rfl
  · exact .inl e
  exact .inr e

theorem spread : 2 ≤ count (twin G a q r) := by
  apply two_twins h.f h.stop h.part h.aq h.ar h.diff
    (fun e => h.xq.2 ⟨r,G.symm h.xr.1,G.symm e⟩)
  intro i m iq ir
  rcases h.occupied.2.2 i m.1 with u|u|((rfl|rfl)|e)
  · exact False.elim (u.1.2 m.2)
  · exact h.touch u m
  · exact .inr (G.symm h.rb)
  · exact .inl (G.symm h.qc)
  exact False.elim (e.elim iq ir)

theorem twinAway (t : twin G a q r i) : ¬ G.adj i b ∧ ¬ G.adj i c :=
  ⟨fun e => h.f.free i a b r (G.symm t.1.1) e t.2.2 ⟨h.tri.1,G.symm h.rb,h.ra⟩,
   fun e => h.f.free i a c q (G.symm t.1.1) e t.2.1 ⟨G.symm h.tri.2.2,G.symm h.qc,h.qa⟩⟩

theorem twinUser (t : twin G a q r i) : users G x a i := by
  rcases h.occupied.2.2 i t.1.1 with u|u|((rfl|rfl)|(rfl|rfl))
  · exact False.elim (u.1.2 t.1.2)
  · exact u
  · exact False.elim (h.rot.off (G.symm t.2.1))
  · exact False.elim (h.rot.rot.off (G.symm t.2.2))
  · exact False.elim (G.loopless _ t.2.1)
  exact False.elim (G.loopless _ t.2.2)

theorem dis (u : again G x a b c i) : ¬ twin G a q r i := by
  intro t
  rcases u.2 with b|c
  · exact (h.twinAway t).1 (G.symm b.1.1)
  exact (h.twinAway t).2 (G.symm c.1.1)

theorem bound : count (again G x a b c) ≤ 5 := by
  have le : count (again G x a b c) + count (twin G a q r) ≤ count (users G x a) :=
    count_disjoint_le (fun _ u => u.1) (fun _ t => h.twinUser t) (fun _ u => h.dis u)
  have := h.occupied.2.1
  have := h.spread
  omega

end Frame
end Erdos151.Order67.Master.Spend36.Seven
