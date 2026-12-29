import FiveRows

/-! The family of projected traces is formed before the last row is chosen. -/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff
open Site

variable {α : Type}

def Required (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X Y T I : α → Prop) : Prop :=
  Inside I P ∧ Independent J I ∧
    ((d.card I = C - 1 ∧ (Apart I Y ∨ Apart I T)) ∨
     (d.card I = C - 2 ∧ Apart I (BothRows X T)))

/-- Image of the required traces by intersection with R. There is no
nonemptiness filter, even when the whole domain R is empty. -/
def Demands (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X Y T R D : α → Prop) : Prop :=
  ∃ I, Required d J P C X Y T I ∧ D = (fun i => I i ∧ R i)

structure TransversalFor (J : α → α → Prop) (R : α → Prop)
    (F : (α → Prop) → Prop) (V : α → Prop) : Prop where
  sub : Inside V R
  ind : Independent J V
  meet : ∀ D, F D → ∃ i, D i ∧ V i

variable {d : Enumeration α} {J : α → α → Prop} {C : Nat}
    {P X X' Y U V W T R : α → Prop}

theorem last_row_iff :
    LastRow d J P C X X' Y U V W T ↔
      TransversalFor J (outside P X' (BothRows U W))
        (Demands d J P C X Y T (outside P X' (BothRows U W))) V := by
  let R := outside P X' (BothRows U W)
  constructor
  · intro l
    refine ⟨l.subV, l.indV, ?_⟩
    rintro _ ⟨I, ⟨ip, ii, h⟩, rfl⟩
    have hit : ∃ i, I i ∧ V i := by
      rcases h with ⟨n, m⟩ | ⟨n, m⟩
      · exact l.topV I ip ii n m
      · exact l.nearV I ip ii n m
    obtain ⟨i, hi, vi⟩ := hit
    exact ⟨i, ⟨hi, l.subV i vi⟩, vi⟩
  · intro tr
    have hit (I : α → Prop) (req : Required d J P C X Y T I) : ∃ i, I i ∧ V i := by
      obtain ⟨i, hi, vi⟩ := tr.meet (fun i => I i ∧ R i) ⟨I, req, rfl⟩
      exact ⟨i, hi.1, vi⟩
    exact ⟨tr.sub, tr.ind, fun I ip ii n m => hit I ⟨ip, ii, .inl ⟨n, m⟩⟩,
      fun I ip ii n m => hit I ⟨ip, ii, .inr ⟨n, m⟩⟩⟩

theorem exists_last_row_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (p : Preliminary d J P C X X' Y U W T) :
    (∃ V, Works false d J P C (freeRows X X' Y U V W T)) ↔
      ∃ V, TransversalFor J (outside P X' (BothRows U W))
        (Demands d J P C X Y T (outside P X' (BothRows U W))) V := by
  apply exists_congr
  intro V
  rw [five_rows_iff ext anc, last_row_iff, and_iff_right p]

/-- A missing projection and a missing trace list are different. -/
theorem empty_projection_iff :
    Demands d J P C X Y T R (fun _ => False) ↔
      ∃ I, Required d J P C X Y T I ∧ Apart I R := by
  constructor
  · rintro ⟨I, req, eq⟩
    refine ⟨I, req, fun i hi ri => ?_⟩
    exact (congrFun eq i).mpr ⟨hi, ri⟩
  · rintro ⟨I, req, miss⟩
    refine ⟨I, req, ?_⟩
    funext i
    exact propext ⟨False.elim, fun h => miss i h.1 h.2⟩

theorem empty_projection_blocks (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (empty : Demands d J P C X Y T (outside P X' (BothRows U W)) (fun _ => False)) :
    ¬ ∃ V, Works false d J P C (freeRows X X' Y U V W T) := by
  rintro ⟨V, ok⟩
  have l := ((five_rows_iff ext anc _ _ _ _ _).mp ok).2
  obtain ⟨_, bad, _⟩ := (last_row_iff.mp l).meet _ empty
  exact bad

theorem exists_five_rows_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X') :
    (∃ Y U V W T, Works false d J P C (freeRows X X' Y U V W T)) ↔
      ∃ Y U W T, Preliminary d J P C X X' Y U W T ∧
        ∃ V, TransversalFor J (outside P X' (BothRows U W))
          (Demands d J P C X Y T (outside P X' (BothRows U W))) V := by
  constructor
  · rintro ⟨Y, U, V, W, T, ok⟩
    obtain ⟨p, l⟩ := (five_rows_iff ext anc _ _ _ _ _).mp ok
    exact ⟨Y, U, W, T, p, V, last_row_iff.mp l⟩
  · rintro ⟨Y, U, W, T, p, V, tr⟩
    exact ⟨Y, U, V, W, T, (five_rows_iff ext anc _ _ _ _ _).mpr ⟨p, last_row_iff.mpr tr⟩⟩

/-- The unrestricted row function has only the two anchor prescriptions. -/
theorem free_realizable_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X') :
    (∃ L : Rows α, L x = X ∧ L z = X' ∧ Works false d J P C L) ↔
      ∃ Y U W T, Preliminary d J P C X X' Y U W T ∧
        ∃ V, TransversalFor J (outside P X' (BothRows U W))
          (Demands d J P C X Y T (outside P X' (BothRows U W))) V := by
  rw [← exists_five_rows_iff ext anc]
  constructor
  · rintro ⟨L, hx, hz, ok⟩
    have eq : freeRows X X' (L y) (L u) (L v) (L w) (L t) = L := by
      funext a
      cases a <;> simp [freeRows, hx, hz]
    exact ⟨L y, L u, L v, L w, L t, eq.symm ▸ ok⟩
  · rintro ⟨Y, U, V, W, T, ok⟩
    exact ⟨_, rfl, rfl, ok⟩

/-- T can give up all its contacts with V. Each newly triggered test
on V already has a witness in the part just removed. -/
theorem trim_t (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (ok : Works false d J P C (freeRows X X' Y U V W T)) :
    Works false d J P C (freeRows X X' Y U V W (fun i => T i ∧ ¬ V i)) := by
  obtain ⟨p, l⟩ := (five_rows_iff ext anc _ _ _ _ _).mp ok
  apply (five_rows_iff ext anc _ _ _ _ _).mpr
  have restore (I : α → Prop) (miss : ¬ ∃ i, I i ∧ V i)
      (off : Apart I (fun i => T i ∧ ¬ V i)) : Apart I T :=
    fun i hi ti => off i hi ⟨ti, fun vi => miss ⟨i, hi, vi⟩⟩
  refine ⟨{ p with subT := fun i h => p.subT i h.1
                   indT := fun i j a b => p.indT i j a.1 b.1
                   offT := fun i h => p.offT i h.1 },
          ⟨l.subV, l.indV, ?_, ?_⟩⟩
  · rintro I ip ii sz (my | mt)
    · exact l.topV I ip ii sz (.inl my)
    · exact Classical.byContradiction fun miss =>
        miss (l.topV I ip ii sz (.inr (restore I miss mt)))
  · intro I ip ii sz off
    apply Classical.byContradiction
    intro miss
    have mt := restore I miss (fun i hi ti => off i hi (.inr ti))
    exact miss (l.nearV I ip ii sz
      (fun i hi h => h.elim (fun xi => off i hi (.inl xi)) (mt i hi)))

theorem disjoint_vt_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (Y U V W : α → Prop) :
    (∃ T, Works false d J P C (freeRows X X' Y U V W T)) ↔
      ∃ T, Apart V T ∧ Works false d J P C (freeRows X X' Y U V W T) := by
  constructor
  · rintro ⟨T, ok⟩
    exact ⟨_, fun _ vi ti => ti.2 vi, trim_t ext anc ok⟩
  · rintro ⟨T, _, ok⟩
    exact ⟨T, ok⟩

end Erdos151.RamseyRelative.Repair
