import order67_lean.r13survival.Light

/-! The two-star calculation extends to adjacent nines with five
common positions. Both private leaves count against the link bound.
The three-position helper is adapted from R13.Light. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 R13 R13.Light
open scoped Classical

variable {Q : Host} {x y p : V}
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

private theorem nineMiddle (h : Strong Q (Q.adj x)) (k : K4Free Q) (xy : Q.adj x y)
    (d : degree Q x = 9) (four : 5 ≤ count (fun z => Q.adj x z ∧ Q.adj y z)) :
    ∃ p, Middle Q x y p ∧ 3 ≤ count (fun i => Q.adj x i ∧ i ≠ y ∧ ¬ Q.adj y i) := by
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
  refine ⟨p,⟨rp.1,rp.2.1,rp.2.2,fun i xi iy ny => sees i ⟨xi,iy,ny⟩,?_⟩,Nat.le_trans many (count_mono fun _ h => h.1)⟩
  apply Classical.byContradiction
  intro no
  have b := count_mono (S := P) (T := fun i => i = p)
    (fun i hi => Classical.byContradiction fun ne =>
      no ⟨i,hi.1.1,sees i hi.1 ne,hi.1.2.2⟩)
  rw [count_singleton] at b
  omega


theorem nineFive (k : K4Free Q) (m : Minimal Q) (xy : Q.adj x y)
    (dx : degree Q x = 9) (dy : degree Q y = 9) :
    count (fun z => Q.adj x z ∧ Q.adj y z) ≤ 4 := by
  apply Nat.le_of_not_gt
  intro five
  have sx := root_strong k m ⟨y,xy⟩
  have sy := root_strong k m ⟨x,Q.symm xy⟩
  obtain ⟨p,mx,low⟩ := nineMiddle sx k xy dx five
  obtain ⟨q,my,_⟩ := nineMiddle sy k (Q.symm xy) dy
    (Nat.le_trans five (count_mono (fun _ h => h.symm)))
  obtain ⟨c,old⟩ := unrestricted m (Q.symm xy)
  let R := fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z
  let T (t : Bool) := fun z => Q.adj x z ∧ Q.adj y z ∧ Q.adj p z ∧ c p z ≠ t
  have two (t : Bool) : 2 ≤ count (T t) := two_forced k m.1 xy mx my old t
  have both := count_disjoint_le (U := R) (S := T true) (T := T false)
    (fun _ e => ⟨e.1,e.2.1,e.2.2.1⟩) (fun _ e => ⟨e.1,e.2.1,e.2.2.1⟩)
    (fun z a b => by
      cases e : c p z
      · exact b.2.2.2 e
      · exact a.2.2.2 e)
  let N := fun z => Q.adj x z ∧ Q.adj p z
  let U := fun z => N z ∨ z = p
  have upper : count U ≤ count N + count (fun z => z = p) := count_cover_le fun _ h => h
  rw [count_singleton] at upper
  have bound : count N + 4 ≤ degree Q x := sx.codegree k mx.root
  have sum := count_disjoint_le (U := U) (S := R)
    (T := fun i => Q.adj x i ∧ i ≠ y ∧ ¬ Q.adj y i)
    (fun _ t => .inl ⟨t.1,t.2.2⟩)
    (fun i t => (Classical.em (i = p)).elim Or.inr
      (fun ne => .inl ⟨t.1,mx.sees i t.1 t.2.1 t.2.2 ne⟩))
    (fun _ r t => t.2.2 r.2.1)
  have := two true
  have := two false
  omega

end Erdos151.Order67.Master.Joint
