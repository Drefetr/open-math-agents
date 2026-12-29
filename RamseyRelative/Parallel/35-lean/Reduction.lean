import Last

/-! Use X to reduce the independent choices at the last site. -/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

variable {α : Type} {d : Enumeration α} {J : α → α → Prop} {C : Nat}
    {P X X' Y U V W T R L : α → Prop}

/-- Choose only the part L of V outside X. Include every available point
of X that is compatible with L. -/
def completeIn (J : α → α → Prop) (R X L : α → Prop) (i : α) : Prop :=
  L i ∨ (R i ∧ X i ∧ ∀ j, L j → ¬ J i j)

/-- The lower test bounds every independent choice in R minus X,
including choices that do not hit any demands. -/
theorem outside_bound (p : Preliminary d J P C X X' Y U W T)
    (sub : Inside L (outside P X' (BothRows U W))) (off : Apart L X)
    (ind : Independent J L) : d.card L < C - 3 :=
  hits_iff.mp p.lowerK L (fun i h => ⟨(sub i h).1, off i h, (sub i h).2.1⟩)
    ind (fun i h => (sub i h).2.2)

private theorem complete_legal (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (sub : Inside L R) (ind : Independent J L) (rp : Inside R P) :
    Inside (completeIn J R X L) R ∧ Independent J (completeIn J R X L) := by
  refine ⟨fun i h => h.elim (sub i) (fun a => a.1), ?_⟩
  rintro i j (li | ⟨_, xi, ai⟩) (lj | ⟨_, xj, aj⟩)
  · exact ind i j li lj
  · exact fun e => aj i li (ext.symm i j (rp i (sub i li)) (anc.left.1 j xj) e)
  · exact ai j lj
  · exact anc.left.2.1 i j xi xj

/-- After fixing the preliminary rows, the remaining choices can be
restricted to at most C-4 points outside X. The completed row still has
to meet *every* projected demand. -/
theorem small_choice_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (p : Preliminary d J P C X X' Y U W T) :
    (∃ V, Works false d J P C (freeRows X X' Y U V W T)) ↔
      let R := outside P X' (BothRows U W)
      ∃ L, Inside L R ∧ Apart L X ∧ Independent J L ∧ d.card L ≤ C - 4 ∧
        ∀ D, Demands d J P C X Y T R D → ∃ i, D i ∧ completeIn J R X L i := by
  rw [exists_last_row_iff ext anc p]
  let R := outside P X' (BothRows U W)
  constructor
  · rintro ⟨V, tr⟩
    let L := fun i => V i ∧ ¬ X i
    have sub : Inside L R := fun i h => tr.sub i h.1
    have off : Apart L X := fun _ h => h.2
    have ind : Independent J L := fun i j a b => tr.ind i j a.1 b.1
    have lt := outside_bound p sub off ind
    refine ⟨L, sub, off, ind, by omega, ?_⟩
    intro D hd
    obtain ⟨i, di, vi⟩ := tr.meet D hd
    refine ⟨i, di, ?_⟩
    by_cases xi : X i
    · exact .inr ⟨tr.sub i vi, xi, fun j lj => tr.ind i j vi lj.1⟩
    · exact .inl ⟨vi, xi⟩
  · rintro ⟨L, sub, _, ind, _, hit⟩
    obtain ⟨inside, free⟩ := complete_legal ext anc sub ind (fun _ h => h.1)
    exact ⟨completeIn J R X L, inside, free, hit⟩

/-- At cap four R itself is contained in the independent anchor X. -/
theorem domain_four (ext : Exterior d J P 4) (p : Preliminary d J P 4 X X' Y U W T) :
    Inside (outside P X' (BothRows U W)) X := by
  intro i ri
  apply Classical.byContradiction
  intro nx
  let L : α → Prop := DegreeThree.Insert i (fun _ => False)
  have sub : Inside L (outside P X' (BothRows U W)) := by
    rintro j (rfl | h)
    · exact ri
    · exact h.elim
  have off : Apart L X := by
    rintro j (rfl | h)
    · exact nx
    · exact h.elim
  have ind : Independent J L := by
    rintro j k (rfl | h) (rfl | h') <;> first | contradiction | exact ext.irr _ ri.1
  have lt := outside_bound p sub off ind
  have sz : d.card L = d.card (fun _ => False) + 1 := d.counts i _ (fun h => h)
  omega

/-- At cap four with preliminary rows fixed, absence of an empty
projection is sufficient as well as necessary. -/
theorem four_iff_no_empty (ext : Exterior d J P 4) (anc : Anchors d J P 4 X X')
    (p : Preliminary d J P 4 X X' Y U W T) :
    (∃ V, Works false d J P 4 (freeRows X X' Y U V W T)) ↔
      ¬ Demands d J P 4 X Y T (outside P X' (BothRows U W)) (fun _ => False) := by
  constructor
  · exact fun ok e => empty_projection_blocks ext anc e ok
  · intro no
    apply (exists_last_row_iff ext anc p).mpr
    have sub := domain_four ext p
    refine ⟨outside P X' (BothRows U W), fun _ h => h,
      fun i j a b => anc.left.2.1 i j (sub i a) (sub j b), ?_⟩
    rintro _ ⟨I, req, rfl⟩
    apply Classical.byContradiction
    intro miss
    exact no (empty_projection_iff.mpr ⟨I, req, fun i hi ri => miss ⟨i, ⟨hi, ri⟩, ri⟩⟩)

end Erdos151.RamseyRelative.Repair
