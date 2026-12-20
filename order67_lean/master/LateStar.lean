import order67_lean.master.LateOrbit

/-! Recover the star successor from an assignment row. Canonical edges
allow use of the directed-cycle test at either endpoint. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch
open scoped Classical

variable {Q : Host} {a : Choice} {t : Index3} {x y z w : V} {n : Nat}

def pair (x y : V) := if x < y then (x,y) else (y,x)

theorem comm (x y : V) : pair x y = pair y x := by
  unfold pair
  split <;> split <;> simp only [Prod.mk.injEq] <;> simp only [Fin.lt_def,Fin.ext_iff] at * <;> omega

theorem eqs {u v : V} (h : pair x y = pair u v) :
    x = u ∧ y = v ∨ x = v ∧ y = u := by
  unfold pair at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> simp only [Fin.lt_def,Fin.ext_iff] at * <;> omega

theorem single (h : pair x y = pair x z) : y = z := by
  rcases eqs h with e|e <;> simp only [Fin.ext_iff] at * <;> omega

def Arc (Q : Host) (a : Choice) (e d : V × V) : Prop :=
  ∃ t, (e,t) ∈ a.zip (triangleList Q) ∧ OnTriangle d t

theorem pairedSnd {e : V × V} {ts : List Index3} (p : Paired a ts)
    (h : (e,t) ∈ a.zip ts) : t ∈ ts := by
  induction p with
  | nil => contradiction
  | cons on _ ih =>
    rw [List.zip_cons_cons,List.mem_cons] at h
    rcases h with h|rest
    · cases h;exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (ih rest)

theorem pairedFst {e : V × V} {ts : List Index3} (p : Paired a ts)
    (h : e ∈ a) : ∃ t, (e,t) ∈ a.zip ts := by
  induction p with
  | nil => contradiction
  | cons on _ ih =>
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp h with rfl|rest
    · exact ⟨_,List.mem_cons_self ..⟩
    obtain ⟨u,hu⟩ := ih rest
    exact ⟨u,List.mem_cons_of_mem _ hu⟩

def Corner (t : Index3) (v : V) := v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

theorem endpoints (h : OnTriangle (pair x y) t) : Corner t x ∧ Corner t y := by
  unfold OnTriangle pair at h
  unfold Corner
  split at h <;> simp only [Prod.mk.injEq] at h <;> simp only [Fin.lt_def,Fin.ext_iff] at * <;> omega

theorem forms (ht : t ∈ triangleList Q) (cx : Corner t x) (cy : Corner t y) (n : x ≠ y) :
    Q.adj x y ∧ OnTriangle (pair x y) t := by
  obtain ⟨a,b,c⟩ := listed_triangle ht
  obtain ⟨i,j,k⟩ := c
  have ji := Q.symm i
  have kj := Q.symm j
  have ik := Q.symm k
  rcases cx with rfl|rfl|rfl <;> rcases cy with rfl|rfl|rfl <;> first
    | contradiction
    | refine ⟨by assumption,?_⟩
      unfold OnTriangle pair
      split <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | simp only [Fin.lt_def] at *; omega

def Tip (t : Index3) (x y z : V) := Corner t z ∧ z ≠ x ∧ z ≠ y

theorem Tip.swap (h : Tip t x y z) : Tip t y x z := ⟨h.1,h.2.2,h.2.1⟩

theorem Tip.turn (h : Tip t x y z) (cy : Corner t y) (ne : y ≠ x) :
    Tip t x z y := ⟨cy,ne,Ne.symm h.2.2⟩

theorem Tip.unique (h : Tip t x y z) (k : Tip t x y w) (cx : Corner t x)
    (cy : Corner t y) (ne : x ≠ y) : w = z := by
  unfold Tip at h k
  unfold Corner at *
  simp only [ne_eq,Fin.ext_iff] at *
  omega

theorem tip_exists (ht : t ∈ triangleList Q) (h : OnTriangle (pair x y) t) :
    ∃ z, Tip t x y z := by
  have ⟨a,b,_⟩ := listed_triangle ht
  obtain ⟨i,j⟩ := endpoints h
  suffices Tip t x y t.1 ∨ Tip t x y t.2.1 ∨ Tip t x y t.2.2 by
    rcases this with p|p|p <;> exact ⟨_,p⟩
  unfold Tip Corner
  have neq₁ : t.1 ≠ t.2.1 := Nat.ne_of_lt a ∘ congrArg Fin.val
  have neq₂ : t.2.1 ≠ t.2.2 := Nat.ne_of_lt b ∘ congrArg Fin.val
  have neq₃ : t.1 ≠ t.2.2 := Nat.ne_of_lt (Nat.lt_trans a b) ∘ congrArg Fin.val
  by_cases h₁ : t.1 = x <;> by_cases h₂ : t.1 = y <;> by_cases h₃ : t.2.1 = x <;> by_cases h₄ : t.2.1 = y <;> simp_all [Ne.symm neq₁,Ne.symm neq₂,Ne.symm neq₃] <;> exact ⟨Ne.symm (by assumption),Ne.symm (by assumption)⟩

def Row (Q : Host) (a : Choice) (x y : V) (t : Index3) : Prop :=
  (pair x y,t) ∈ a.zip (triangleList Q)

theorem mempair (h : Fits Q a) (e : Q.adj x y) : pair x y ∈ a := by
  have ne : x ≠ y := fun eq => Q.loopless _ (eq ▸ e)
  unfold pair
  split
  · exact (h.2.1 _ _).mpr ⟨e,by assumption⟩
  · exact (h.2.1 _ _).mpr ⟨Q.symm e,by simp only [Fin.lt_def,ne_eq,Fin.ext_iff] at *;omega⟩

theorem existsRow (h : Fits Q a) (e : Q.adj x y) : ∃ t, Row Q a x y t :=
  pairedFst h.2.2 (mempair h e)

noncomputable def succ (Q : Host) (a : Choice) (x y : V) :=
  if h : ∃ z, ∃ t, Row Q a x y t ∧ Tip t x y z then h.choose else y

theorem succTip (h : Fits Q a) (r : Row Q a x y t) : Tip t x y (succ Q a x y) := by
  obtain ⟨z,tip⟩ := tip_exists (pairedSnd h.2.2 r) (h.2.2.row r).2
  have e : ∃ z, ∃ t, Row Q a x y t ∧ Tip t x y z := ⟨z,t,r,tip⟩
  rw [succ,dif_pos e]
  obtain ⟨u,ru,tu⟩ := e.choose_spec
  rw [h.2.2.unique h.1 r ru]
  exact tu

theorem symm (h : Fits Q a) (e : Q.adj x y) : succ Q a x y = succ Q a y x := by
  obtain ⟨t,r⟩ := existsRow h e
  have s : Row Q a y x t := by rw [Row,comm];exact r
  obtain ⟨i,j⟩ := endpoints (h.2.2.row r).2
  exact (succTip h s).unique (succTip h r).swap j i (fun eq => Q.loopless _ (eq ▸ e))

theorem spoke (h : Fits Q a) (e : Q.adj x y) :
    Q.adj x (succ Q a x y) ∧ Q.adj y (succ Q a x y) ∧
    Arc Q a (pair x y) (pair x (succ Q a x y)) ∧
    Arc Q a (pair x y) (pair y (succ Q a x y)) := by
  obtain ⟨t,r⟩ := existsRow h e
  obtain ⟨i,j⟩ := endpoints (h.2.2.row r).2
  have tr := pairedSnd h.2.2 r
  have p := succTip h r
  have A := forms tr i p.1 (Ne.symm p.2.1)
  have B := forms tr j p.1 (Ne.symm p.2.2)
  exact ⟨A.1,B.1,⟨_,r,A.2⟩,⟨_,r,B.2⟩⟩

theorem close (h : Fits Q a) (e : Q.adj x y) (r : Reaches (succ Q a x) y z) :
    Q.adj x z :=
  r.keeps (P := Q.adj x) e (fun _ p => (spoke h p).1)

def On (Q : Host) (a : Choice) (x y : V) : Prop :=
  Q.adj x y ∧ Loops (succ Q a x) y

def Around (Q : Host) (a : Choice) (x y : V) := Reaches (succ Q a x) y

theorem On.along (h : Fits Q a) (p : On Q a x y) (r : Around Q a x y z) : On Q a x z :=
  ⟨close h p.1 r,p.2.down r⟩

end Erdos151.Order67.Master.Orbit
