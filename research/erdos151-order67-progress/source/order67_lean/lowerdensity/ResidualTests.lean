import order67_lean.lower33.Lower33

/-! Three necessary incidence tests suffice for the fifteen matched pairs.
The multiplicities below count vertices in Q, including repeated signatures. -/
namespace Erdos151.Order67.LowerDensity.Residual
open Reduction Exterior41

abbrev Label := Nat × Nat × Nat
abbrev Row := List Label

structure Pair where
  light : List Row
  heavy : List Row

def Pair.rows (p : Pair) := p.light ++ p.heavy

def common9 (Q : Host) (x y : V) : Set67 :=
  fun z => Q.adj x z ∧ Q.adj y z ∧ degree Q z = 9

noncomputable def label (Q : Host) (x y : V) : Label :=
  (degree Q y, count (fun z => Q.adj x z ∧ Q.adj y z), count (common9 Q x y))

/-- An exact record, without a choice of vertex ordering or of a
neighbour ordering. The last field preserves the multiplicity of each row. -/
structure Layout (Q : Host) (p : Pair) (r : V → Row) : Prop where
  localData : ∀ x, support Q x → (r x).length = degree Q x ∧
    ∀ test : Label → Bool, (r x).countP test =
      count (fun y => Q.adj x y ∧ test (label Q x y))
  census : ∀ test : Row → Bool, count (fun x => support Q x ∧ test (r x)) =
    p.rows.countP test

def Represents (Q : Host) (p : Pair) : Prop := ∃ r, Layout Q p r

def has (r : Row) (l : Label) := r.any (· == l)

def star (r : Row) := r.length == 9 && has r (9,3,0)
def wide (r : Row) := r.length == 9 && decide (4 ≤ r.countP (· == (9,3,0)))

/-- Four distinct neighbours of type (3,0) require five copies including the root. -/
def starFail (p : Pair) := p.heavy.any wide && decide (p.rows.countP star ≤ 4)

def double (r : Row) := r.length == 9 && has r (9,4,2)
def doubleOK (r : Row) :=
  if double r then
    r.all fun l => !(l.1 == 9 && decide (0 < l.2.2)) ||
      l == (9,4,2) || l == (9,3,1)
  else !(r.length == 9) || decide (r.countP (· == (9,3,1)) ≤ 1)

/-- Two (4,2) endpoints force a third nine with at least two (3,1) incidences. -/
def doubleFail (p : Pair) :=
  p.heavy.any double && decide (p.rows.countP double ≤ 2) && p.rows.all doubleOK

def mixed (r : Row) :=
  r.length == 8 && has r (9,4,4) && decide (r.countP (· == (9,4,4)) ≤ 2) &&
  r.all fun l => l == (9,4,4) || l == (9,2,2)

def mixedOK (r : Row) :=
  (!(has r (8,4,4)) || r.all fun l => !(l.1 == 9) || l == (9,3,0)) &&
  (!(has r (9,3,0)) || !(has r (8,2,2)))

/-- The four common nines exhaust more (4,4) positions than the eight has. -/
def mixedFail (p : Pair) := p.light.any mixed && p.rows.all mixedOK

def reject (p : Pair) := starFail p || doubleFail p || mixedFail p

variable {Q : Host} {p : Pair} {r : V → Row} {x y z : V} {a b d j : Nat}

private theorem pos {S : Set67} : 0 < count S ↔ ∃ x, S x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have := count_empty (S := S) fun x t => no ⟨x,t⟩
    omega
  · rintro ⟨x,h⟩
    have b := count_mono (S := fun y => y = x) (T := S) fun _ e => e.symm ▸ h
    rwa [count_singleton] at b

private theorem countP_pos {α : Type} {xs : List α} {P : α → Bool} :
    0 < xs.countP P ↔ ∃ x ∈ xs, P x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons]
    by_cases h : P x = true <;> simp [h,ih]

private theorem Layout.exists_row (h : Layout Q p r) (P : Row → Bool)
    (e : ∃ u ∈ p.rows, P u = true) : ∃ x, support Q x ∧ P (r x) = true := by
  rw [← pos,h.census]
  exact countP_pos.mpr e

private theorem Layout.all_rows (h : Layout Q p r) (P : Row → Bool)
    (e : p.rows.all P = true) (sx : support Q x) : P (r x) = true := by
  apply Classical.byContradiction
  intro no
  have lt := (pos (S := fun y => support Q y ∧ (!P (r y)) = true)).mpr
    ⟨x,sx,by simp [no]⟩
  rw [h.census (fun u => !P u)] at lt
  obtain ⟨v,hv,neg⟩ := countP_pos.mp lt
  simp [List.all_eq_true.mp e v hv] at neg

private theorem Layout.has_iff (h : Layout Q p r) (sx : support Q x) (l : Label) :
    has (r x) l = true ↔ ∃ y, Q.adj x y ∧ label Q x y = l := by
  unfold has
  rw [List.any_eq_true,← countP_pos,(h.localData x sx).2,pos]
  simp

private theorem Layout.mem (h : Layout Q p r) (xy : Q.adj x y) : label Q x y ∈ r x := by
  have s := (h.has_iff ⟨y,xy⟩ (label Q x y)).mpr ⟨y,xy,rfl⟩
  simpa [has] using s

private theorem rev (dx : degree Q x = d) (e : label Q x y = (b,a,j)) :
    label Q y x = (d,a,j) := by
  have swap : common9 Q y x = common9 Q x y := by
    funext z
    apply propext
    simp [common9, and_left_comm]
  have eq : (fun z => Q.adj y z ∧ Q.adj x z) = (fun z => Q.adj x z ∧ Q.adj y z) := by
    funext z
    apply propext
    exact and_comm
  simp only [label,Prod.mk.injEq] at e ⊢
  rw [eq,swap]
  exact ⟨dx,e.2⟩

private theorem two {S : Set67} (hx : S x) (hy : S y) (ne : x ≠ y) : 2 ≤ count S := by
  have b := count_lt (S := fun z => z = x) (T := S) (fun _ e => e.symm ▸ hx) hy (Ne.symm ne)
  rwa [count_singleton] at b

private theorem Layout.no_star (h : Layout Q p r) (e : starFail p = true) : False := by
  simp only [starFail,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨u,hu,w⟩,small⟩ := e
  obtain ⟨x,sx,t⟩ := h.exists_row wide ⟨u,List.mem_append_right _ hu,w⟩
  simp only [wide,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    (h.localData x sx).1,(h.localData x sx).2] at t
  let N := fun y => Q.adj x y ∧ label Q x y = (9,3,0)
  have enough : 4 ≤ count N := t.2
  have nz : 0 < count N := by omega
  obtain ⟨y,xy,eq⟩ := pos.mp nz
  have sx3 := (h.has_iff sx (9,3,0)).mpr ⟨y,xy,eq⟩
  have s : star (r x) = true := by simp [star,(h.localData x sx).1,t.1,sx3]
  have lt : count N < count (fun y => support Q y ∧ star (r y) = true) := by
    refine count_lt ?_ ⟨sx,s⟩ (fun j => Q.loopless _ j.1)
    intro y hy
    have sy : support Q y := ⟨x,Q.symm hy.1⟩
    have f : label Q x y = (9,3,0) := hy.2
    have d : degree Q y = 9 := congrArg Prod.fst f
    have g := (h.has_iff sy (9,3,0)).mpr ⟨x,Q.symm hy.1,rev t.1 f⟩
    exact ⟨sy,by simp [star,(h.localData y sy).1,d,g]⟩
  rw [h.census] at lt
  omega

private theorem Layout.third (h : Layout Q p r) (root : double (r x) = true)
    (ok : doubleOK (r x) = true) (other : double (r z) ≠ true)
    (dx : degree Q x = 9) (dz : degree Q z = 9)
    (xz : Q.adj x z) (xy : Q.adj x y) (zy : Q.adj z y) (dy : degree Q y = 9) :
    label Q z x = (9,3,1) := by
  rw [doubleOK, if_pos root,List.all_eq_true] at ok
  have ob := ok _ (h.mem xz)
  have one : 0 < count (common9 Q x z) := pos.mpr ⟨y,xy,zy,dy⟩
  have n : (label Q x z).1 = 9 := dz
  have j : 0 < (label Q x z).2.2 := one
  simp only [n,beq_self_eq_true,decide_eq_true j,Bool.and_self,Bool.not_true,
    Bool.false_or,Bool.or_eq_true,beq_iff_eq] at ob
  rcases ob with eq|eq
  · have sz : support Q z := ⟨x,Q.symm xz⟩
    have u := (h.has_iff sz (9,4,2)).mpr ⟨x,Q.symm xz,rev dx eq⟩
    exact (other (by simp [double,(h.localData z sz).1,dz,u])).elim
  · exact rev dx eq

private theorem Layout.no_double (h : Layout Q p r) (e : doubleFail p = true) : False := by
  simp only [doubleFail,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨u,hu,w⟩,small⟩,ok⟩ := e
  obtain ⟨x,sx,tx⟩ := h.exists_row double ⟨u,List.mem_append_right _ hu,w⟩
  have ax := tx
  simp only [double,Bool.and_eq_true,beq_iff_eq,(h.localData x sx).1] at ax
  obtain ⟨y,xy,f⟩ := (h.has_iff sx (9,4,2)).mp ax.2
  have sy : support Q y := ⟨x,Q.symm xy⟩
  have dy : degree Q y = 9 := congrArg Prod.fst f
  have hy := (h.has_iff sy (9,4,2)).mpr ⟨x,Q.symm xy,rev ax.1 f⟩
  have ty : double (r y) = true := by simp [double,(h.localData y sy).1,dy,hy]
  have j : count (common9 Q x y) = 2 := congrArg (fun t : Label => t.2.2) f
  obtain ⟨z,xz,yz,dz⟩ := (pos (S := common9 Q x y)).mp (by omega)
  have sz : support Q z := ⟨x,Q.symm xz⟩
  have ne : x ≠ y := fun eq => Q.loopless _ (eq ▸ xy)
  have other : double (r z) ≠ true := by
    intro tz
    let D : Set67 := fun i => support Q i ∧ double (r i) = true
    let R : Set67 := fun i => D i ∧ i ≠ z
    have lower : 2 ≤ count R := two ⟨⟨sx,tx⟩,fun eq => Q.loopless _ (eq ▸ xz)⟩
      ⟨⟨sy,ty⟩,fun eq => Q.loopless _ (eq ▸ yz)⟩ ne
    have lt : count R < count D := count_lt (fun _ t => t.1) ⟨sz,tz⟩ (fun t => t.2 rfl)
    have sz' : count D = p.rows.countP double := h.census _
    omega
  have zx := h.third tx (h.all_rows _ ok sx) other ax.1 dz xz xy (Q.symm yz) dy
  have zy := h.third ty (h.all_rows _ ok sy) other dy dz yz (Q.symm xy) (Q.symm xz) ax.1
  have oz := h.all_rows _ ok sz
  simp only [doubleOK,if_neg other,(h.localData z sz).1,dz,beq_self_eq_true,Bool.not_true,
    Bool.false_or,decide_eq_true_eq,(h.localData z sz).2,beq_iff_eq] at oz
  have enough : 2 ≤ count (fun i => Q.adj z i ∧ label Q z i = (9,3,1)) :=
    two ⟨Q.symm xz,zx⟩ ⟨Q.symm yz,zy⟩ ne
  omega

private theorem Layout.no_mixed (h : Layout Q p r) (e : mixedFail p = true) : False := by
  simp only [mixedFail,Bool.and_eq_true,List.any_eq_true] at e
  obtain ⟨⟨u,hu,w⟩,ok⟩ := e
  obtain ⟨x,sx,tx⟩ := h.exists_row mixed ⟨u,List.mem_append_left _ hu,w⟩
  simp only [mixed,Bool.and_eq_true,beq_iff_eq,(h.localData x sx).1,
    decide_eq_true_eq,(h.localData x sx).2,List.all_eq_true,Bool.or_eq_true] at tx
  obtain ⟨⟨⟨dx,a⟩,few⟩,types⟩ := tx
  obtain ⟨y,xy,f⟩ := (h.has_iff sx (9,4,4)).mp a
  have sy : support Q y := ⟨x,Q.symm xy⟩
  have dy : degree Q y = 9 := congrArg Prod.fst f
  have hy := (h.has_iff sy (8,4,4)).mpr ⟨x,Q.symm xy,rev dx f⟩
  have oy := h.all_rows _ ok sy
  simp only [mixedOK,hy,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at oy
  have j : count (common9 Q x y) = 4 := congrArg (fun t : Label => t.2.2) f
  have many : count (common9 Q x y) ≤ count (fun i => Q.adj x i ∧ label Q x i = (9,4,4)) := by
    apply count_mono
    rintro z ⟨xz,yz,dz⟩
    have sz : support Q z := ⟨x,Q.symm xz⟩
    have nine : (label Q y z).1 = 9 := dz
    have yz' : label Q y z = (9,3,0) := by simpa [nine] using oy.1 _ (h.mem yz)
    have gz := (h.has_iff sz (9,3,0)).mpr ⟨y,Q.symm yz,rev dy yz'⟩
    have oz := h.all_rows _ ok sz
    simp only [mixedOK,gz,Bool.not_true,Bool.false_or,Bool.and_eq_true] at oz
    refine ⟨xz,?_⟩
    rcases types _ (h.mem xz) with eq|eq
    · exact eq
    have ez := (h.has_iff sz (8,2,2)).mpr ⟨x,Q.symm xz,rev dx eq⟩
    simp [ez] at oz
  omega

theorem sound (bad : reject p = true) : ¬ Represents Q p := by
  rintro ⟨r,h⟩
  simp only [reject,Bool.or_eq_true] at bad
  rcases bad with (e|e)|e
  · exact h.no_star e
  · exact h.no_double e
  · exact h.no_mixed e

end Erdos151.Order67.LowerDensity.Residual
