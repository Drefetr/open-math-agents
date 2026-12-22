import order67_lean.r13survival.Restore

/-! A light-light edge has codegree at most three. This argument uses
two-star recolouring directly, before any enumeration of link shapes. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {x y p : V} {c : Paint}

/-- Replace one star and leave the rest of the colouring unchanged. -/
theorem colour_star (old : Good (minus Q x) c) (f : V → Bool)
    (ok : ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j → ¬ (f i = c i j ∧ c i j = f j)) :
    ∃ d, Good Q d ∧ (∀ i, i ≠ x → d x i = f i) ∧
      ∀ i j, i ≠ x → j ≠ x → d i j = c i j := by
  let d (i j : V) := if i = x then f j else if j = x then f i else c i j
  have away (i j) (hi : i ≠ x) (hj : j ≠ x) : d i j = c i j := by simp [d,hi,hj]
  have sym (i j) : d i j = d j i := by
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [d,hi,hj,old.1 i j]
  have centre (i j) (xi : Q.adj x i) (ij : Q.adj i j) (jx : Q.adj j x) :
      ¬ (d x i = d i j ∧ d i j = d j x) := by
    have hi : i ≠ x := fun e => Q.loopless x (e ▸ xi)
    have hj : j ≠ x := fun e => Q.loopless x (e ▸ jx)
    rw [sym j x,away i j hi hj]
    simpa only [d, if_true] using ok i j xi (Q.symm jx) ij
  refine ⟨d,⟨sym,?_⟩,fun i _ => by simp [d],away⟩
  rintro i j k ij jk ki ⟨a,b⟩
  by_cases hi : i = x
  · subst i
    exact centre j k ij jk ki ⟨a,b⟩
  by_cases hj : j = x
  · subst j
    exact centre k i jk ki ij ⟨b,(a.trans b).symm⟩
  by_cases hk : k = x
  · subst k
    exact centre i j ki ij jk ⟨(a.trans b).symm,a⟩
  rw [away i j hi hj,away j k hj hk] at a
  rw [away j k hj hk,away k i hk hi] at b
  exact old.2 i j k ⟨ij,hi,hj⟩ ⟨jk,hj,hk⟩ ⟨ki,hk,hi⟩ ⟨a,b⟩

/-- Every word obtained from a real deletion blocks every spoke choice. -/
theorem blocked (bad : ¬ Colourable Q) (old : Good (minus Q x) c) (f : V → Bool) :
    ∃ i j, Q.adj x i ∧ Q.adj x j ∧ Q.adj i j ∧ f i = c i j ∧ c i j = f j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,good,_⟩ := colour_star old f
    (fun i j xi xj ij a => no ⟨i,j,xi,xj,ij,a⟩)
  exact bad ⟨d,good⟩

namespace Light

private theorem two {R : Set67} {a b : V} (ra : R a) (rb : R b) (ne : a ≠ b) :
    2 ≤ count R := by
  have h := count_lt (S := fun z => z = a) (T := R) (fun _ t => t.symm ▸ ra) rb (Ne.symm ne)
  rw [count_singleton] at h
  exact h

/-- On three vertices, if at least three positions are incident, some
vertex sees every other position. -/
private theorem fork {R : Set67} (small : count R ≤ 3)
    (many : 3 ≤ count (fun i => R i ∧ ∃ j, R j ∧ Q.adj i j)) :
    ∃ p, R p ∧ ∀ i, R i → i ≠ p → Q.adj p i := by
  let P := fun i => R i ∧ ∃ j, R j ∧ Q.adj i j
  obtain ⟨a,ra,b,rb,ab⟩ : ∃ i, P i := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := P) fun i h => no ⟨i,h⟩
    change 3 ≤ count P at many
    omega
  obtain ⟨d,⟨rd,u,ru,du⟩,da,db⟩ : ∃ i, P i ∧ i ≠ a ∧ i ≠ b := by
    apply Classical.byContradiction
    intro no
    have h := count_cover_le (U := P) (S := fun i => i = a) (T := fun i => i = b)
      (fun i hi => Classical.byContradiction fun miss =>
        no ⟨i,hi,fun e => miss (.inl e),fun e => miss (.inr e)⟩)
    rw [count_singleton,count_singleton] at h
    change 3 ≤ count P at many
    omega
  let T := fun i => i = a ∨ i = b ∨ i = d
  have h : 3 ≤ count T := by
    let A := fun i => i = a ∨ i = b
    have abne : a ≠ b := fun e => Q.loopless _ (e ▸ ab)
    have lo := two (R := A) (.inl rfl) (.inr rfl) abne
    have lt := count_lt (S := A) (T := T)
      (fun _ e => e.imp_right Or.inl) (.inr (.inr rfl) : T d) (fun e => e.elim da db)
    omega
  have all (i) (hi : R i) : i = a ∨ i = b ∨ i = d := by
    apply Classical.byContradiction
    intro miss
    have sub : ∀ z, T z → R z := by rintro z (rfl|rfl|rfl) <;> assumption
    have := count_lt sub hi miss
    omega
  rcases all u ru with rfl|rfl|rfl
  · refine ⟨_,ra,?_⟩
    intro i hi ne
    rcases (all i hi).resolve_left ne with rfl|rfl
    · exact ab
    · exact Q.symm du
  · refine ⟨_,rb,?_⟩
    intro i hi ne
    rcases all i hi with rfl|rfl|rfl
    · exact Q.symm ab
    · exact (ne rfl).elim
    · exact Q.symm du
  · exact (Q.loopless _ du).elim

/-- At codegree four, the three private neighbours form a path. -/
structure Middle (Q : Host) (x y p : V) : Prop where
  root : Q.adj x p
  away : p ≠ y
  privatePos : ¬ Q.adj y p
  sees : ∀ i, Q.adj x i → i ≠ y → ¬ Q.adj y i → i ≠ p → Q.adj p i
  leaf : ∃ i, Q.adj x i ∧ Q.adj p i ∧ ¬ Q.adj y i

theorem middle (h : Strong Q (Q.adj x)) (k : K4Free Q) (xy : Q.adj x y)
    (d : degree Q x = 8) (four : 4 ≤ count (fun z => Q.adj x z ∧ Q.adj y z)) :
    ∃ p, Middle Q x y p := by
  let R := fun i => Q.adj x i ∧ i ≠ y ∧ ¬ Q.adj y i
  let P := fun i => R i ∧ ∃ j, R j ∧ Q.adj i j
  have many : 3 ≤ count P := by
    apply h.uncut_three (fun z => decide (Q.adj y z))
    intro i j xi xj ij a
    have iff : Q.adj y i ↔ Q.adj y j := decide_eq_decide.mp a
    have ni : ¬ Q.adj y i := fun yi => k x y i j xy xi xj ⟨yi,ij,Q.symm (iff.mp yi)⟩
    have nj := mt iff.mpr ni
    have ri : R i := ⟨xi,fun eq => nj (eq ▸ ij),ni⟩
    have rj : R j := ⟨xj,fun eq => ni (eq ▸ Q.symm ij),nj⟩
    exact ⟨⟨ri,j,rj,ij⟩,⟨rj,i,ri,Q.symm ij⟩⟩
  have upper : count R ≤ 3 := by
    let N := fun z => Q.adj x z ∧ ¬ Q.adj y z
    have lt := count_lt (S := R) (T := N) (fun _ a => ⟨a.1,a.2.2⟩)
      (show N y from ⟨xy,Q.loopless y⟩) (fun a => a.2.1 rfl)
    have b := count_disjoint_le (S := fun z => Q.adj x z ∧ Q.adj y z) (T := N)
      (U := Q.adj x) (fun _ a => a.1) (fun _ a => a.1) (fun _ a b => b.2 a.2)
    unfold degree at d
    omega
  obtain ⟨p,rp,sees⟩ := fork upper many
  refine ⟨p,rp.1,rp.2.1,rp.2.2,fun i xi iy ny => sees i ⟨xi,iy,ny⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have b := count_mono (S := P) (T := fun i => i = p)
    (fun i hi => Classical.byContradiction fun ne =>
      no ⟨i,hi.1.1,sees i hi.1 ne,hi.1.2.2⟩)
  rw [count_singleton] at b
  omega

/-- Neighbours of p and their complement bipartition the link minus y. -/
theorem Middle.split (m : Middle Q x y p) (k : K4Free Q) (xy : Q.adj x y)
    {i j} (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
    (iy : i ≠ y) (jy : j ≠ y) : Q.adj p i ↔ ¬ Q.adj p j := by
  refine ⟨fun a b => k x p i j m.root xi xj ⟨a,ij,Q.symm b⟩,?_⟩
  intro b
  apply Classical.byContradiction
  intro a
  have ni : i ≠ p := fun e => b (e ▸ ij)
  have nj : j ≠ p := fun e => a (e ▸ Q.symm ij)
  have yi := Classical.byContradiction (fun z => a (m.sees i xi iy z ni))
  have yj := Classical.byContradiction (fun z => b (m.sees j xj jy z nj))
  exact k x y i j xy xi xj ⟨yi,ij,Q.symm yj⟩


/-- Assign !t to p and t to the private leaves. A common position can
receive !t unless it sees p by an edge coloured !t. -/
theorem Middle.flex (m : Middle Q x y p) (k : K4Free Q) (xy : Q.adj x y)
    (sym : ∀ i j, c i j = c j i) (t : Bool) :
    ∃ f : V → Bool, f y = t ∧
      (∀ i j, Q.adj x i → Q.adj x j → Q.adj i j → i ≠ y → j ≠ y →
        ¬ (f i = c i j ∧ c i j = f j)) ∧
      ∀ z, Q.adj x z → Q.adj y z → f z = t → Q.adj p z ∧ c p z ≠ t := by
  let f := fun i => if i = y ∨ (Q.adj p i ∧ (¬ Q.adj y i ∨ c p i ≠ t)) then t else !t
  have arm {i j} (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (iy : i ≠ y) (jy : j ≠ y) (pi : Q.adj p i) (nj : ¬ Q.adj p j)
      (a : f i = c i j) (b : c i j = f j) : False := by
    have fj : f j = !t := if_neg (fun e => nj ((e.resolve_left jy).1))
    have nt : t ≠ !t := by cases t <;> decide
    have no : ¬ (¬ Q.adj y i ∨ c p i ≠ t) :=
      fun h => nt ((show f i = t from if_pos (.inr ⟨pi,h⟩)).symm.trans (a.trans (b.trans fj)))
    have yi : Q.adj y i := Classical.byContradiction (fun h => no (.inl h))
    have col : c p i = t := Classical.byContradiction (fun h => no (.inr h))
    have jp : j = p := by
      apply Classical.byContradiction
      intro ne
      have yj : Q.adj y j := Classical.byContradiction (fun h => nj (m.sees j xj jy h ne))
      exact k x y i j xy xi xj ⟨yi,ij,Q.symm yj⟩
    subst j
    exact nt (col.symm.trans ((sym p i).trans (b.trans fj)))
  refine ⟨f,if_pos (.inl rfl),?_,?_⟩
  · rintro i j xi xj ij iy jy ⟨a,b⟩
    by_cases pi : Q.adj p i
    · exact arm xi xj ij iy jy pi ((m.split k xy xi xj ij iy jy).mp pi) a b
    · exact arm xj xi (Q.symm ij) jy iy ((m.split k xy xj xi (Q.symm ij) jy iy).mpr pi)
        pi (b.symm.trans (sym i j)) ((sym j i).trans a.symm)
  · intro z _ yz ft
    have zy : z ≠ y := fun e => Q.loopless y (e ▸ yz)
    by_cases cond : Q.adj p z ∧ (¬ Q.adj y z ∨ c p z ≠ t)
    · exact ⟨cond.1, cond.2.resolve_left (fun n => n yz)⟩
    · have fz : f z = !t := if_neg (fun e => cond (e.resolve_left zy))
      have ne : t ≠ !t := by cases t <;> decide
      exact (ne (ft.symm.trans fz)).elim


/-- With the exterior colours fixed, a pair of legal star assignments
must agree with the chosen colour of xy somewhere on the common set. -/
theorem force (bad : ¬ Colourable Q) (old : Good (minus Q x) c)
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
  obtain ⟨i,j,xi,xj,ij,a,b⟩ := blocked bad good f
  by_cases iy : i = y
  · subst i
    have ne : j ≠ y := fun e => Q.loopless y (e ▸ ij)
    exact ⟨j,xj,ij,(a.trans b).symm,(spoke j ne).symm.trans a.symm⟩
  by_cases jy : j = y
  · subst j
    exact ⟨i,xi,Q.symm ij,a.trans b,(spoke i iy).symm.trans ((good.1 y i).trans b)⟩
  rw [away i j iy jy] at a b
  exact (xf i j xi xj ij iy jy ⟨a,b⟩).elim

theorem two_forced {q : V} (k : K4Free Q) (bad : ¬ Colourable Q) (xy : Q.adj x y)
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
  obtain ⟨i,xi,yi,fi,gi⟩ := force bad old xf (yg true)
  obtain ⟨j,xj,yj,fj,gj⟩ := force bad old xf (yg false)
  refine two ⟨xi,yi,required i xi yi (fi.trans fy)⟩ ⟨xj,yj,required j xj yj (fj.trans fy)⟩ ?_
  intro eq
  subst j
  have := gi.trans gj.symm
  by_cases qi : Q.adj q i <;> simp [g,qi] at this

end Light

/-- Seeds.py's light-light codegree guard. Each choice of central colour
forces two distinct common positions adjacent to the private middle p.
Together with a private leaf this exceeds p's allowed degree in the link. -/
theorem light_codegree (k : K4Free Q) (m : Minimal Q) (xy : Q.adj x y)
    (dx : degree Q x = 8) (dy : degree Q y = 8) :
    count (fun z => Q.adj x z ∧ Q.adj y z) ≤ 3 := by
  apply Nat.le_of_not_gt
  intro four
  have sx := root_strong k m ⟨y,xy⟩
  have sy := root_strong k m ⟨x,Q.symm xy⟩
  obtain ⟨p,mx⟩ := Light.middle sx k xy dx four
  obtain ⟨q,my⟩ := Light.middle sy k (Q.symm xy) dy
    (Nat.le_trans four (count_mono (fun _ h => h.symm)))
  obtain ⟨c,old⟩ := unrestricted m (Q.symm xy)
  let R := fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z
  let T (t : Bool) := fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z ∧ c p z ≠ t
  have two (t : Bool) : 2 ≤ count (T t) := Light.two_forced k m.1 xy mx my old t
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

end Erdos151.Order67.R13
