import order67_lean.master.Test124
import order67_lean.master.LateFive

/-! Each set bit names an omitted neighbour of the centre. Once two
bits have been set and there are at most three omissions, the mask
and the centre together determine the omitted set exactly. -/
namespace Erdos151.Order67.Master.Price124
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private degree_partition from order67_lean.pathrank.Accounting
variable {Q H : Host} {x y b t : V} {g : Group} {m z p : Nat}

def names (c : Chart Q x g m) (z : Nat) : Set67 :=
  fun v => ∃ j : Fin g.rows.length, c.f j = v ∧ z.testBit j.val = true

theorem names_adj (c : Chart Q x g m) : ∀ i, names c z i → Q.adj x i := by
  rintro _ ⟨j,rfl,_⟩
  exact c.adj j

theorem names_size (c : Chart Q x g m) (z : Nat) :
    fast g.rows.length z = count (names c z) := by
  rw [fast_eq,bits,List.countP_eq_length_filter,← List.length_map (f := c.f)]
  apply List.Perm.length_eq
  apply c.perm _ _ (names_adj c)
  intro i
  exact ⟨fun h => ⟨i,rfl,h⟩,fun ⟨j,r,h⟩ => c.inj r ▸ h⟩

theorem names_row (c : Chart Q x g m) (z : Nat) (i : Fin g.rows.length) :
    fast g.rows.length (g.rows.get i &&& z) = into Q (names c z) (c.f i) := by
  rw [fast_eq,bits,List.countP_eq_length_filter,← List.length_map (f := c.f)]
  apply List.Perm.length_eq
  apply c.perm _ _ (fun _ h => names_adj c _ h.1)
  intro j
  simp only [Nat.testBit_and,Bool.and_eq_true,c.row]
  exact ⟨fun h => ⟨⟨j,rfl,h.2⟩,h.1⟩,fun ⟨⟨k,r,h⟩,u⟩ => ⟨u,c.inj r ▸ h⟩⟩

def sound (H : Host) (c : Chart Q x g m) (z : Nat) :=
  ∀ v, names c z v → omitted Q H v

private theorem centre (r : PathCore Q H x y b t) : omitted Q H x :=
  ⟨⟨_,r.path.vx⟩,r.centre⟩

variable {c : Chart Q x g m}

theorem under (r : PathCore Q H x y b t) (ok : sound H c z) :
    fast g.rows.length z < count (omitted Q H) := by
  rw [names_size c]
  exact count_lt ok (centre r) fun h => Q.loopless x (names_adj c _ h)

theorem upper_row (r : PathCore Q H x y b t) (ok : sound H c z)
    (j : Fin g.rows.length) :
    fast g.rows.length (g.rows.get j &&& z) < into Q (omitted Q H) (c.f j) := by
  rw [names_row c]
  exact count_lt (fun _ h => ⟨ok _ h.1,h.2⟩) ⟨centre r,Q.symm (c.adj j)⟩
    (fun h => Q.loopless x (names_adj c _ h.1))

theorem exact_row (r : PathCore Q H x y b t) (ok : sound H c z)
    (hi : count (omitted Q H) ≤ 3) (lo : 2 ≤ fast g.rows.length z)
    (j : Fin g.rows.length) :
    into Q (omitted Q H) (c.f j) ≤ fast g.rows.length (g.rows.get j &&& z) + 1 := by
  have cover : ∀ v, omitted Q H v → names c z v ∨ v = x := by
    intro v hv
    by_contra no
    let U := fun i => names c z i ∨ i = x
    have a : count U < count (omitted Q H) :=
      count_lt (fun i h => h.elim (ok i) (fun eq => eq.symm ▸ centre r)) hv no
    have d : count (names c z) < count U :=
      count_lt (fun _ h => Or.inl h) (Or.inr rfl) (fun h => Q.loopless x (names_adj c _ h))
    rw [names_size c] at lo
    omega
  rw [names_row c,← count_singleton x]
  exact count_cover_le fun v h => (cover v h.1).imp_left fun h' => ⟨h',h.2⟩

theorem propagate (k : K4Free Q) (r : PathCore Q H x y b t)
    (eq : ∀ i : Fin g.rows.length, p.testBit i.val = true ↔ pathSet y b t (c.f i))
    (u : Vec g) (hi : ∀ i, degree Q (c.f i) ≤ 8 + u i)
    (js : List (Fin g.rows.length)) (ok : sound H c z) :
    sound H c (js.foldl (pathStep g u p) z) := by
  induction js generalizing z with
  | nil => exact ok
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    unfold pathStep
    split
    · exact ok
    rename_i out
    unfold step
    split
    · exact ok
    split
    · rename_i lost
      rintro v ⟨i,rfl,h⟩
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
      rcases h with old|new
      · exact ok _ ⟨i,rfl,old⟩
      have ij : i = j := Fin.ext (by omega)
      subst i
      refine ⟨⟨_,Q.symm (c.adj j)⟩,?_⟩
      intro sj
      have low := r.minimum k sj (mt (eq j).mpr out)
      have le := kept_mono r.subQ (c.f j)
      rw [keptDegree,inside_degree sj] at le
      have := upper_row r ok j
      have := hi j
      have := degree_partition Q H (c.f j)
      omega
    exact ok

end Erdos151.Order67.Master.Price124
