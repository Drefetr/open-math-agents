import Return

/-!
# Ordered returns in a fixed host

A row at x contains x and all its bare neighbours.  The neighbours left
outside the row form an independent set.  Row choices only need to be valid
at vertices used by the list.  Later choices may have earlier vertices in
their rows.  `ordered_extend` inserts the list in reverse order, using the
original host markings throughout.  This also covers a triangle with two
returned vertices and a third vertex in the original safe set.
-/

namespace Erdos151.Return78

universe u
variable {V : Type u}

/-- The last two fields express the conditions on points left outside W. -/
structure Row (G : Graph V) (x : V) (W : V → Prop) : Prop where
  centre : W x
  marked : ∀ y, ¬ W y → G.adj x y → MarkedIn G (fun _ => True) x y
  independent : ∀ y z, ¬ W y → ¬ W z → ¬ Triangle G x y z

def Admissible (U : V → V → Prop) (L : List V) : Prop :=
  L.Pairwise (fun x y => ¬ U x y)

/-- Complement of the union of the chosen rows. -/
def Outside (U : V → V → Prop) (L : List V) (y : V) : Prop :=
  ∀ x ∈ L, ¬ U x y

variable {G : Graph V} {x : V} {W A : V → Prop} {U : V → V → Prop} {L : List V}

theorem Row.insert (hw : Row G x W) (ha : Safe G A) (off : ∀ y, A y → ¬ W y) :
    Safe G (fun y => y = x ∨ A y) := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro a b (rfl | ha') (rfl | hb') e
    · exact False.elim (G.loopless _ e)
    · exact hw.marked _ (off _ hb') e
    · obtain ⟨_, z, hz, hxz, haz⟩ := hw.marked _ (off _ ha') (G.symm e)
      exact ⟨e, z, hz, haz, hxz⟩
    · exact ha.2.1 _ _ ha' hb' e
  · rintro a b c (rfl | ha') (rfl | hb') (rfl | hc') ⟨hab, hac, hbc⟩
    · exact G.loopless _ hab
    · exact G.loopless _ hab
    · exact G.loopless _ hac
    · exact hw.independent _ _ (off _ hb') (off _ hc') ⟨hab, hac, hbc⟩
    · exact G.loopless _ hbc
    · exact hw.independent _ _ (off _ ha') (off _ hc') ⟨G.symm hab, hbc, hac⟩
    · exact hw.independent _ _ (off _ ha') (off _ hb') ⟨G.symm hac, G.symm hbc, hab⟩
    · exact ha.2.2 _ _ _ ha' hb' hc' ⟨hab, hac, hbc⟩

theorem ordered_nodup (rows : ∀ x ∈ L, Row G x (U x)) (adm : Admissible U L) :
    L.Nodup := by
  induction L with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp adm
    exact List.nodup_cons.mpr
      ⟨fun h => head x h (rows x List.mem_cons_self).centre,
       ih (fun y hy => rows y (List.mem_cons_of_mem x hy)) tail⟩

theorem ordered_extend (rows : ∀ x ∈ L, Row G x (U x)) (adm : Admissible U L)
    (ha : Safe G A) (off : ∀ y, A y → Outside U L y) :
    Safe G (fun y => y ∈ L ∨ A y) := by
  induction L with
  | nil => simpa using ha
  | cons x l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp adm
    have rest := ih (fun y hy => rows y (List.mem_cons_of_mem x hy)) tail
      (fun y hy z hz => off y hy z (List.mem_cons_of_mem x hz))
    have ins := (rows x List.mem_cons_self).insert rest
      (fun y hy => hy.elim (head y) (fun h => off y h x List.mem_cons_self))
    simpa only [List.mem_cons, or_assoc] using ins

theorem ordered_safe (rows : ∀ x ∈ L, Row G x (U x)) (adm : Admissible U L) :
    Safe G (fun y => y ∈ L) := by
  have empty : Safe G (fun _ => False) :=
    ⟨fun _ _ => trivial, fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  simpa only [or_false] using ordered_extend rows adm empty (fun _ h => h.elim)

theorem ordered_returns (rows : ∀ x ∈ L, Row G x (U x)) (adm : Admissible U L) :
    Returns G (fun y => y ∈ L) (Outside U L) :=
  fun _ ha => ordered_extend rows adm ha.ambient ha.1

#print axioms ordered_nodup
#print axioms ordered_extend
#print axioms ordered_safe
#print axioms ordered_returns

end Erdos151.Return78
