import ImmediateFee

/-! The sorted linear test is necessary for any scaled representation of
    the deleted rows and the marked slack of a graph trial. -/
namespace Erdos151.Cap21.Limit.ImmediateFee
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.PriceCheck.Paired.Live.Second
open Erdos151.Adaptive Erdos151.Adaptive.Immediate LiveCell
open scoped Classical

private theorem cheapest {α : Type} [DecidableEq α] (f : α → ℤ) {xs : List α}
    (nd : xs.Nodup) {ell : ℕ} (le : ell ≤ xs.length) :
    ∃ S ⊆ xs.toFinset, S.card = ell ∧
      ∑ x ∈ S, f x = (((xs.map f).insertionSort (· ≤ ·)).take ell).sum := by
  let r := fun a b => f a ≤ f b
  let ys := xs.insertionSort r
  have perm : ys.Perm xs := List.perm_insertionSort r xs
  have sub := List.take_sublist ell ys
  have uniq := (perm.symm.nodup nd).sublist sub
  refine ⟨(ys.take ell).toFinset,?_,?_,?_⟩
  · intro x hx
    exact List.mem_toFinset.mpr (perm.subset (sub.subset (List.mem_toFinset.mp hx)))
  · rw [List.toFinset_card_of_nodup uniq,List.length_take,perm.length_eq,min_eq_left le]
  · rw [List.sum_toFinset _ uniq,← List.map_insertionSort r _ f xs (fun _ _ _ _ => Iff.rfl),
      List.map_take]

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T : Finset (Fin n)} {i z : Fin n} {D : Fin n → Finset (Fin n)}

theorem funded (s : Series C q β G T z D univ k p) (hi : i ∈ univ \ T) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (xs : List (Fin n)) (nd : xs.Nodup) (roots : xs.toFinset = univ \ D i)
    {d : ℤ} (pos : 0 < d) (L : Profile) (U : Entries) :
    let t := Trial.record G T z D (fun j => graphDegree (side (untrimmed good) j))
    (∀ f : CutRow → ℤ, ws L (fun y => if y.gone then f y.x else 0) =
      d * ∑ y ∈ univ \ T.erase z, f (t.row y)) →
    (jointSeven L (tags U)).slack2 = d * t.seven.slack2 →
    test d L U (xs.map t.state) (t.state i).score = true := by
  intro t counts slack
  apply test_iff.mpr
  intro ell le
  rw [List.length_map] at le
  obtain ⟨S,sub,size,cost⟩ := cheapest (fun x => capacity (t.state x)) nd le
  rw [roots] at sub
  have len : (univ \ D i).card = xs.length := by rw [← roots,List.toFinset_card_of_nodup nd]
  let f := charge (t.state i).score xs.length ell
  let g := fun x => f (t.row x)
  have bound : (∑ y ∈ D i \ T.erase z, g y) ≤
      (∑ y ∈ univ \ T.erase z, missed G (D y) y) + ∑ x ∈ S, capacity (t.state x) := by
    have h := loss_bill s hi S sub
    rw [len,size] at h
    exact h
  have past : univ \ D i ⊆ univ \ T.erase z :=
    sdiff_subset_sdiff Subset.rfl ((erase_subset z T).trans (s.pre hi).1)
  have eq : ((univ \ T.erase z) \ (univ \ D i)) = D i \ T.erase z := by
    ext
    simp [and_comm]
  have split := sum_sdiff (f:=g) past
  rw [eq,← roots,List.sum_toFinset _ nd] at split
  have total : ws L (due (t.state i).score xs.length ell) =
      d * ((∑ y ∈ D i \ T.erase z, g y) + (xs.map g).sum) :=
    (counts f).trans (congrArg (d * ·) split.symm)
  rw [cost] at bound
  have twice : t.seven.slack2 = _ := Trial.slack_record s good
  simp only [bill,List.length_map,total,slack,twice,List.map_map,Function.comp_def]
  change 2 * (d * ((∑ y ∈ D i \ T.erase z, g y) + (xs.map g).sum)) -
    d * (2 * ∑ y ∈ univ \ T.erase z, missed G (D y) y) -
    2*d*((((xs.map fun x => capacity (t.state x)).insertionSort (· ≤ ·)).take ell).sum +
       (xs.map g).sum) ≤ 0
  linear_combination 2*d*bound

#print axioms funded
end Erdos151.Cap21.Limit.ImmediateFee
