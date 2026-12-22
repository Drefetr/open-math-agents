import order67_lean.failure65.Local
import order67_lean.r13survival.Light

/-! Transfer of the R13 two-star argument to the prescribed case.
Only the two free centres may change. The middle, split and flexibility
lemmas apply without any noncolourability assumption. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41 R13
open scoped Classical

variable {Q : Host} {X : Set67} {x y p : V} {c : Paint}

theorem Critical.codegree (m : Critical Q X) (hx : free Q X x) (xy : Q.adj x y) :
    count (fun z => Q.adj x z ∧ Q.adj y z) + 4 ≤ degree Q x :=
  R13.Strong.codegree ⟨m.eight hx,m.strong hx⟩ m.four xy

namespace Two
open R13.Light

private theorem two {R : Set67} {a b : V} (ra : R a) (rb : R b) (ne : a ≠ b) :
    2 ≤ count R := by
  have h := count_lt (S := fun z => z = a) (T := R) (fun _ t => t.symm ▸ ra) rb (Ne.symm ne)
  rw [count_singleton] at h
  exact h

/-- With the exterior colours fixed, a pair of legal star assignments
must agree with the chosen colour of xy somewhere on the common set. -/
theorem force (m : Critical Q X) (hx : free Q X x) (hy : free Q X y)
    (old : Good (minus Q x) c)
    (pres : ∀ i j, X i → X j → (minus Q x).adj i j → c i j = true)
    {f g : V → Bool}
    (xf : ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j → i ≠ y → j ≠ y →
      ¬ (f i = c i j ∧ c i j = f j))
    (yg : ∀ i j, Q.adj y i → Q.adj y j → Q.adj i j → i ≠ x → j ≠ x →
      ¬ (g i = c i j ∧ c i j = g j)) :
    ∃ z, Q.adj x z ∧ Q.adj y z ∧ f z = f y ∧ g z = f y := by
  have prior : Good (minus (minus Q x) y) c :=
    ⟨old.1,fun i j z a b d => old.2 i j z a.1 b.1 d.1⟩
  obtain ⟨d,good,spoke,away⟩ := colour_star prior g
    (fun i j yi yj ij => yg i j yi.1 yj.1 ij.1 ij.2.1 ij.2.2)
  have kept (i j) (xi : X i) (xj : X j) (ij : (minus Q x).adj i j) : d i j = true :=
    (away i j (fun e => hy.2 (e ▸ xi)) (fun e => hy.2 (e ▸ xj))).trans (pres i j xi xj ij)
  obtain ⟨i,j,xi,xj,ij,a,b⟩ := m.blocked hx good kept f
  by_cases iy : i = y
  · subst i
    have ne : j ≠ y := fun e => Q.loopless y (e ▸ ij)
    exact ⟨j,xj,ij,(a.trans b).symm,(spoke j ne).symm.trans a.symm⟩
  by_cases jy : j = y
  · subst j
    exact ⟨i,xi,Q.symm ij,a.trans b,(spoke i iy).symm.trans ((good.1 y i).trans b)⟩
  rw [away i j iy jy] at a b
  exact (xf i j xi xj ij iy jy ⟨a,b⟩).elim

theorem two_forced {q : V} (k : K4Free Q) (m : Critical Q X) (hx : free Q X x) (hy : free Q X y)
    (pres : ∀ i j, X i → X j → (minus Q x).adj i j → c i j = true) (xy : Q.adj x y)
    (mx : Middle Q x y p) (my : Middle Q y x q) (old : Good (minus Q x) c) (t : Bool) :
    2 ≤ count (fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z ∧ c p z ≠ t) := by
  obtain ⟨f,fy,xf,required⟩ := mx.flex k xy old.1 t
  let g (b : Bool) (i : V) := if Q.adj q i then b else !b
  have yg (b : Bool) (i j) (yi : Q.adj y i) (yj : Q.adj y j)
      (ij : Q.adj i j) (ix : i ≠ x) (jx : j ≠ x) :
      ¬ (g b i = c i j ∧ c i j = g b j) := by
    rintro ⟨a,d⟩
    have eq := a.trans d
    have flip := my.split k (Q.symm xy) yi yj ij ix jx
    by_cases qj : Q.adj q j <;> simp [g,flip,qj] at eq
  obtain ⟨i,xi,yi,fi,gi⟩ := Two.force m hx hy old pres xf (yg true)
  obtain ⟨j,xj,yj,fj,gj⟩ := Two.force m hx hy old pres xf (yg false)
  refine two ⟨xi,yi,required i xi yi (fi.trans fy)⟩ ⟨xj,yj,required j xj yj (fj.trans fy)⟩ ?_
  intro eq
  subst j
  have := gi.trans gj.symm
  by_cases qi : Q.adj q i <;> simp [g,qi] at this

end Two

/-- Seeds.py's light-light codegree guard. Each choice of central colour
forces two distinct common positions adjacent to the private middle p.
Together with a private leaf this exceeds p's allowed degree in the link. -/
theorem Critical.light_codegree (m : Critical Q X)
    (hx : free Q X x) (hy : free Q X y) (xy : Q.adj x y)
    (dx : degree Q x = 8) (dy : degree Q y = 8) :
    count (fun z => Q.adj x z ∧ Q.adj y z) ≤ 3 := by
  apply Nat.le_of_not_gt
  intro four
  have k := m.four
  have sx : Strong Q (Q.adj x) := ⟨m.eight hx,m.strong hx⟩
  have sy : Strong Q (Q.adj y) := ⟨m.eight hy,m.strong hy⟩
  obtain ⟨p,mx⟩ := Light.middle sx k xy dx four
  obtain ⟨q,my⟩ := Light.middle sy k (Q.symm xy) dy
    (Nat.le_trans four (count_mono (fun _ h => h.symm)))
  obtain ⟨c,old,pres,_⟩ := m.blocked_link hx
  let R := fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z
  let T (t : Bool) := fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z ∧ c p z ≠ t
  have two (t : Bool) : 2 ≤ count (T t) := Two.two_forced k m hx hy pres xy mx my old t
  have both := count_disjoint_le (U := R) (S := T true) (T := T false)
    (fun _ e => ⟨e.1,e.2.1,e.2.2.1⟩) (fun _ e => ⟨e.1,e.2.1,e.2.2.1⟩)
    (fun z a b => by
      cases e : c p z
      · exact b.2.2.2 e
      · exact a.2.2.2 e)
  obtain ⟨i,xi,pi,ny⟩ := mx.leaf
  have extra := count_lt (S := R) (T := fun z => Q.adj x z ∧ Q.adj p z)
    (fun _ h => ⟨h.1,h.2.2⟩) (v := i) ⟨xi,pi⟩ (fun h => ny h.2.1)
  have := sx.codegree k mx.root
  have := two true
  have := two false
  omega

end Erdos151.Order67.Failure
