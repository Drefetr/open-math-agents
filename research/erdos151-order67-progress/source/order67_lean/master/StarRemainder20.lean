import order67_lean.master.StarDefect20
import order67_lean.master.StarCheck20
import order67_lean.pathrank.Pivot

/-! Transport the two debits used by the closed-star check from a
numbered link to the actual remainder on the original vertex set. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
open private transport from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem remainder_edges (Q : Host) (x : V) :
    2*edges (cut Q (PathRank.residual Q x)) + 2*neighbours Q (fun y => degree Q y) x =
      twice Q + linkPairs Q x := by
  let U : Set67 := fun _ => True
  let B := Q.adj x
  let T := diff U B
  have sub : ∀ i, B i → U i := fun _ _ => trivial
  have a := part_mass Q sub U
  have b := part_mass Q sub B
  have c := part_mass Q sub T
  have univ : mass Q U U = twice Q := by
    rw [← sum_degree]
    apply total_congr
    intro i
    simp [keep,U,into,degree]
  have nb : mass Q B U = neighbours Q (fun y => degree Q y) x := by
    apply total_congr
    intro i
    simp [keep,U,B,into,degree]
  have diag : mass Q B B = linkPairs Q x := by
    rw [mass_eq,← twice_edges]
    rfl
  have sub1 : Sub (cut Q T) (cut Q (PathRank.residual Q x)) := by
    intro i j ij
    exact ⟨ij.1, ⟨⟨j,ij.1⟩,fun e => ij.2.2.2 (show Q.adj x j from e ▸ ij.1),ij.2.1.2⟩,
      ⟨⟨i,Q.symm ij.1⟩,fun e => ij.2.1.2 (show Q.adj x i from e ▸ Q.symm ij.1),ij.2.2.2⟩⟩
  have sub2 : Sub (cut Q (PathRank.residual Q x)) (cut Q T) :=
    fun _ _ ij => ⟨ij.1,⟨trivial,ij.2.1.2.2⟩,⟨trivial,ij.2.2.2.2⟩⟩
  change mass Q U U = mass Q B U + mass Q T U at a
  change mass Q U B = mass Q B B + mass Q T B at b
  change mass Q U T = mass Q B T + mass Q T T at c
  rw [univ,nb,mass_symm Q T U] at a
  rw [mass_symm Q U B,diag,nb,mass_symm Q T B] at b
  rw [mass_eq] at c
  have := le_edges sub1
  have := le_edges sub2
  omega

private theorem neighbour_count (Q : Host) (x y : V) (xy : Q.adj x y) :
    1 + joint Q x y (fun _ => True) + into Q (PathRank.residual Q x) y = degree Q y := by
  let A := fun i => i = x ∨ Q.adj x i ∧ Q.adj y i
  have a : count (fun i => i = x) + joint Q x y (fun _ => True) = count A := by
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr ⟨h.1,h.2.1⟩)
        (fun _ h k => Q.loopless x (h ▸ k.1))
    exact count_cover_le fun _ h => h.imp_right fun t => ⟨t.1,t.2,trivial⟩
  rw [count_singleton] at a
  rw [a]
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.elim (fun eq => eq.symm ▸ Q.symm xy)
      (fun e => e.2)) (fun _ h => h.2) (fun _ h t => h.elim t.1.2.1 (fun z => t.1.2.2 z.1))
  apply count_cover_le
  intro i e
  by_cases h : i = x
  · exact .inl (.inl h)
  by_cases u : Q.adj x i
  · exact .inl (.inr ⟨u,e⟩)
  exact .inr ⟨⟨⟨_,Q.symm e⟩,h,u⟩,e⟩

def startsAt (a : Chart Q x g m) : Set67 :=
  fun y => ∃ i : Fin g.rows.length, start g m i = true ∧ a.f i = y

theorem adjacent (a : Chart Q x g m) : ∀ y, startsAt a y → Q.adj x y := by
  rintro _ ⟨i,_,rfl⟩
  exact a.adj i

theorem counted (a : Chart Q x g m) :
    ((List.finRange g.rows.length).filter (start g m)).length = count (startsAt a) := by
  have perm := a.perm (startsAt a) (start g m) (adjacent a) (by
    intro i
    exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨j,h,e⟩ => a.inj e ▸ h⟩)
  rw [← List.length_map (f := a.f)]
  exact perm.length_eq

private theorem transport_le (a : Chart Q x g m) (price : Fin g.rows.length → Int)
    (f : V → Int) (h : ∀ i, price i ≤ f (a.f i)) :
    ((List.finRange g.rows.length).map price).sum ≤ neighbours Q f x := by
  rw [← transport a]
  induction List.finRange g.rows.length with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (h i) ih

private theorem low_le (k : K4Free Q) (minQ : Minimal Q) (a : Chart Q x g m)
    (i : Fin g.rows.length) : low g m i ≤ (degree Q (a.f i) : Int) := by
  have h := WitnessCore.minimum_degree k minQ (show support Q (a.f i) from ⟨x,Q.symm (a.adj i)⟩)
  unfold low
  split
  · rename_i t
    have := (a.heavy i).mp t
    omega
  omega

theorem budget (k : K4Free Q) (minQ : Minimal Q) (a : Chart Q x g m) :
    2*edges (cut Q (PathRank.residual Q x)) ≤ twice Q + g.ordered -
      2*((List.finRange g.rows.length).map (low g m)).sum := by
  have le := transport_le a (low g m) (fun y => degree Q y) (low_le k minQ a)
  rw [a.ordered_transfer]
  have := remainder_edges Q x
  omega

theorem charged (k : K4Free Q) (minQ : Minimal Q) (a : Chart Q x g m) :
    2*(edges (cut Q (PathRank.residual Q x)) + mass Q (startsAt a) (PathRank.residual Q x)) ≤
      twice Q + g.ordered - 2*((List.finRange g.rows.length).map (debit g m)).sum := by
  let f : V → Int := fun y => (degree Q y : Int) -
    keep (startsAt a y) (into Q (PathRank.residual Q x) y)
  have le : ((List.finRange g.rows.length).map (debit g m)).sum ≤ neighbours Q f x := by
    apply transport_le a
    intro i
    by_cases t : start g m i = true
    · have b : startsAt a (a.f i) := ⟨i,t,rfl⟩
      simp only [debit,if_pos t, f,keep,if_pos b,a.codegree]
      have := neighbour_count Q x _ (a.adj i)
      omega
    have b : ¬ startsAt a (a.f i) := fun ⟨j,h,e⟩ => t (a.inj e ▸ h)
    simpa only [debit,if_neg t,f,keep,if_neg b,Int.sub_zero] using low_le k minQ a i
  have eq : neighbours Q f x = neighbours Q (fun y => degree Q y) x -
      mass Q (startsAt a) (PathRank.residual Q x) := by
    unfold neighbours mass
    rw [← total_sub]
    apply total_congr
    intro y
    by_cases t : Q.adj x y
    · simp [keep,t,f]
    have b : ¬ startsAt a y := fun h => t (adjacent a y h)
    simp [keep,t,b]
  rw [a.ordered_transfer]
  have := remainder_edges Q x
  omega

end Erdos151.Order67.Master.SmallStar
