import order67_lean.exterior41.Contacts

/-! The two disjoint comparison neighbourhoods at (12,2).
Only their safety after adjoining the remaining anchors is required. -/

namespace Erdos151.Order67.Exterior41
open Reduction

variable {G Q : Host} {Y : Set67} {v : V}

/-- A set of size at most one has no distinct pair. -/
theorem one {A : Set67} (small : count A ≤ 1) {x y : V} (hx : A x) (hy : A y) :
    x = y := by
  apply Classical.byContradiction
  intro ne
  have h := count_disjoint_le (U := A) (S := fun a => a = x) (T := fun a => a = y)
    (fun _ e => e.symm ▸ hx) (fun _ e => e.symm ▸ hy)
    (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at h
  omega

theorem insert_safe {A : Set67} (safe : Safe G A)
    (mark : ∀ x, A x → G.adj v x → (marked G).adj v x)
    (unique : ∀ x y, A x → A y → G.adj v x → G.adj v y → x = y) :
    Safe G (fun x => x = v ∨ A x) := by
  have star (x y) (hx : A x) (hy : A y) (t : Tri G v x y) : False := by
    have eq := unique x y hx hy t.1 (G.symm t.2.2)
    exact G.loopless y (eq ▸ t.2.1)
  constructor
  · rintro x (rfl|hx) y (rfl|hy) z (rfl|hz) t
    · exact G.loopless _ t.1
    · exact G.loopless _ t.1
    · exact G.loopless _ t.2.2
    · exact star _ _ hy hz t
    · exact G.loopless _ t.2.1
    · exact star _ _ hz hx t.rotate
    · exact star _ _ hx hy t.rotate.rotate
    · exact safe.1 _ hx _ hy _ hz t
  · rintro x (rfl|hx) y (rfl|hy) b
    · exact G.loopless _ b.1
    · exact b.2 (mark _ hy b.1).2
    · exact b.2 ((marked G).symm (mark _ hx (G.symm b.1))).2
    · exact safe.2 _ hx _ hy b

/-- If P+r₅ exceeds 22 then at least eleven groups are doubles.
The required graph input gives the unspent anchors A (at most one)
and two disjoint exterior choices L,R. Each choice with A is safe. -/
def DoubleTest (G Q : Host) (Y : Set67) (v : V) : Prop :=
  ∃ A L R : Set67, (∀ x, A x → Q.adj v x) ∧ count A ≤ 1 ∧
    (∀ x, L x → Y x) ∧ (∀ x, R x → Y x) ∧ (∀ x, L x → ¬ R x) ∧
    (Safe G (fun x => A x ∨ L x) ∧ 13 ≤ count A + count L) ∧
    (Safe G (fun x => A x ∨ R x) ∧ 13 ≤ count A + count R)

theorem no_double_test (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (d : degree Q v = 12) :
    ¬ DoubleTest G Q Y v := by
  rintro ⟨A,L,R,a,na,l,r,sep,hl,hr⟩
  have seen := available h4 cap w sub v
  have no (S : Set67) (s : ∀ x, S x → Y x)
      (hs : Safe G (fun x => A x ∨ S x) ∧ 13 ≤ count A + count S)
      (miss : ∀ x, S x → ¬ G.adj v x) : False := by
    let U := fun x => A x ∨ S x
    have anch (x) (hx : U x) (e : G.adj v x) : A x :=
      hx.resolve_right (fun h => miss x h e)
    have safe : Safe G (fun x => x = v ∨ U x) :=
      insert_safe hs.1 (fun x hx e => w.1 (a x (anch x hx e)))
        (fun x y hx hy ex ey => one na (anch x hx ex) (anch y hy ey))
    have dis := count_disjoint_le (S := A) (T := S) (U := U)
      (fun _ h => .inl h) (fun _ h => .inr h)
      (fun x ha h => sub x (s x h) ⟨v,Q.symm (a x ha)⟩)
    have nv : ¬ U v := fun h => h.elim (fun t => Q.loopless v (a v t))
      (fun t => sub v (s v t) (by
        apply Classical.byContradiction
        intro h0
        have := isolated h0
        omega))
    have add := count_disjoint_le (S := fun x => x = v) (T := U)
      (U := fun x => x = v ∨ U x) (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ e h => nv (e ▸ h))
    rw [count_singleton] at add
    have := Nat.le_trans add (cap _ safe)
    omega
  by_cases meet : ∃ x, L x ∧ G.adj v x
  · obtain ⟨x,hx,ex⟩ := meet
    apply no R r hr
    intro y hy ey
    have eq := one (A := fun i => Y i ∧ G.adj v i) (x := x) (y := y)
      (show into G Y v ≤ 1 by omega) ⟨l x hx,ex⟩ ⟨r y hy,ey⟩
    exact sep x hx (eq.symm ▸ hy)
  · exact no L l hl (fun x h e => meet ⟨x,h,e⟩)

theorem double_groups {t : Nat} {B : Int} (bd : B ≤ 12 + (t : Int))
    (test : 11 ≤ t → DoubleTest G Q Y v)
    (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (d : degree Q v = 12) : B ≤ 22 := by
  have : ¬ 11 ≤ t := fun h => no_double_test h4 cap w sub d (test h)
  omega

end Erdos151.Order67.Exterior41
