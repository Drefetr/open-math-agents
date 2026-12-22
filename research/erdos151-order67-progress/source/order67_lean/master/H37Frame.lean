import order67_lean.master.DoubleCount36
import order67_lean.master.BusyPoint36

/-! At a saturated zero, any two anchors covering the marked link must be active,
and at least two users see both of them. -/
namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
theorem two_twins {G : Host} {x p q : V} (f : Facts G)
    (act : active G x) (xp : (marked G).adj x p) (xq : (marked G).adj x q)

    (cover : ∀ i, (marked G).adj x i → i ≠ p → i ≠ q → G.adj i p ∨ G.adj i q) :
    active G q ∧ 2 ≤ count (fun i => (marked G).adj x i ∧ G.adj i p ∧ G.adj i q) := by
  classical
  let C := fun i => (marked G).adj x i ∧ G.adj i p ∧ G.adj i q
  change active G q ∧ 2 ≤ count C
  apply Classical.byContradiction
  intro no
  have unique (ap : active G q) {i j} (hi : C i) (hj : C j) : i = j := by
    apply Classical.byContradiction
    intro diff
    have h : count (fun k => k = j) < count C :=
      count_lt (fun _ e => e.symm ▸ hj) hi diff
    rw [count_singleton] at h
    exact no ⟨ap,by omega⟩
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp act
  let side := fun i => i = q ∨ G.adj i p
  have edge {i j} (hi : Q.adj x i) (hj : Q.adj x j) (e : Q.adj i j)
      (eq : decide (side i) = decide (side j)) :
      (i = q ∧ C j) ∨ (j = q ∧ C i) := by
    have agree : side i ↔ side j := by
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp eq
    have xi := w.1 hi
    have xj := w.1 hj
    have ij := (w.1 e).1
    by_cases ai : side i
    · have aj := agree.mp ai
      rcases ai with rfl|ip <;> rcases aj with rfl|jp
      · exact (G.loopless _ ij).elim
      · exact .inl ⟨rfl,xj,jp,G.symm ij⟩
      · exact .inr ⟨rfl,xi,ip,ij⟩
      exact (f.free x i j p xi.1 xj.1 xp.1 ⟨ij,jp,G.symm ip⟩).elim
    have aj := fun h => ai (agree.mpr h)
    have ni : i ≠ p := fun h => aj (.inr (h ▸ G.symm ij))
    have nj : j ≠ p := fun h => ai (.inr (h ▸ ij))
    have iq := (cover i xi ni (fun h => ai (.inl h))).resolve_left (fun h => ai (.inr h))
    have jq := (cover j xj nj (fun h => aj (.inl h))).resolve_left (fun h => aj (.inr h))
    exact (f.free x i j q xi.1 xj.1 xq.1 ⟨ij,jq,G.symm iq⟩).elim
  apply WitnessCore.no_split w.2 s
  refine ⟨fun i => decide (side i),?_⟩
  intro i j k l hi hj ij a hk hl kl b
  have aq : active G q := by
    rcases edge hi hj ij a with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact WitnessCore.active_iff.mpr ⟨Q,w,x,Q.symm hi⟩
    exact WitnessCore.active_iff.mpr ⟨Q,w,x,Q.symm hj⟩
  rcases edge hi hj ij a with ⟨ii,jj⟩|⟨jj,ii⟩ <;>
    rcases edge hk hl kl b with ⟨kk,ll⟩|⟨ll,kk⟩
  · exact .inl ⟨ii.trans kk.symm,unique aq jj ll⟩
  · exact .inr ⟨ii.trans ll.symm,unique aq jj kk⟩
  · exact .inr ⟨unique aq ii ll,jj.trans kk.symm⟩
  exact .inl ⟨unique aq ii kk,jj.trans ll.symm⟩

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
  activeA : active G a
  d : Reduction.bareDegree G x = 12
  k : 8 ≤ count (double35 G x)
  ha : zeros G x a
  hb : zeros G x b
  hc : zeros G x c
  tri : Reduction.Tri G a b c
  ta : degree G a ≤ highBare G a + count (double35 G x) + 4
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

theorem diff : q ≠ r := by
  intro e
  exact h.f.free q a b c h.qa (e.symm ▸ h.rb) h.qc h.tri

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
    degree G a = highBare G a + count (double35 G x) + 4 ∧ count (users G x a) = count (double35 G x) ∧
      ∀ i, G.adj a i → Reduction.Bare G a i ∧ high G i ∨
        users G x a i ∨ core b c q r i := by
  let H := fun i => Reduction.Bare G a i ∧ high G i
  let U := fun i => users G x a i ∨ core b c q r i
  let D := fun i => H i ∨ U i
  have dh : count H = highBare G a := rfl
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
  have := h.ta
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

theorem cover (i : V) (m : (marked G).adj a i) (iq : i ≠ q) (ir : i ≠ r) : G.adj i q ∨ G.adj i r := by
  rcases h.occupied.2.2 i m.1 with u|u|((rfl|rfl)|e)
  · exact False.elim (u.1.2 m.2)
  · exact h.touch u m
  · exact .inr (G.symm h.rb)
  · exact .inl (G.symm h.qc)
  exact False.elim (e.elim iq ir)

theorem spread : active G r ∧ 2 ≤ count (twin G a q r) :=
  two_twins h.f h.activeA h.aq h.ar h.cover

theorem spreadQ : active G q :=
  (two_twins h.f h.activeA h.ar h.aq (fun i m ir iq => (h.cover i m iq ir).symm)).1

theorem twinUser (t : twin G a q r i) : users G x a i := by
  rcases h.occupied.2.2 i t.1.1 with u|u|((rfl|rfl)|(rfl|rfl))
  · exact False.elim (u.1.2 t.1.2)
  · exact u
  · exact False.elim (h.f.free q a i c h.qa (G.symm t.2.1) h.qc h.tri)
  · exact False.elim (h.f.free r a b i h.ra h.rb (G.symm t.2.2) h.tri)
  · exact False.elim (G.loopless _ t.2.1)
  exact False.elim (G.loopless _ t.2.2)

theorem low (v : V) (e : (marked G).adj a v) (nb : v ≠ b) (nc : v ≠ c) :
    ¬ high G v := by
  rcases h.occupied.2.2 v e.1 with u|u|((rfl|rfl)|(rfl|rfl))
  · exact False.elim (u.1.2 e.2)
  · exact (user_off u).1
  · contradiction
  · contradiction
  · exact fun z => Nat.not_lt_of_ge (WitnessCore.active_low h.f.free h.f.cap h.spreadQ) z
  exact fun z => Nat.not_lt_of_ge (WitnessCore.active_low h.f.free h.f.cap h.spread.1) z

end Frame

end Erdos151.Order67.Master.H37
