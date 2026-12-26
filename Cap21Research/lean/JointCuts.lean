import Reweighted

/-! Connect the executable assignment test to the same weighted matching
    predicate that ruled out the detached histograms. -/
namespace Erdos151.Adaptive.Trial
open Finset Erdos151.GeneralLower.PaidDeletion.DirectBand

private def hostAt (rows : List (ℕ × CutRow)) (j : ℕ) : CutRow :=
  (rows[j]?.map Prod.snd).getD ⟨0,0,0,0,false⟩

def jointRows (rows : List (ℕ × CutRow)) (tags : List Tag) : Marginals :=
  ⟨fun f => ∑ j ∈ range rows.length,
    (((rows[j]?.map Prod.fst).getD 0 : ℕ) : ℤ) * f (hostAt rows j),
   fun g => ∑ i : Fin tags.length,
    ((tags.get i).count : ℤ) * (g (tags.get i).left + g (tags.get i).right)⟩

private theorem atIndex (tags : List Tag) (j : ℕ) :
    (((tags.filter fun a => a.index == j).map Tag.count).sum : ℤ) =
    ∑ i : Fin tags.length, if (tags.get i).index = j then ((tags.get i).count : ℤ) else 0 := by
  let f (a : Tag) : ℤ := if a.index = j then a.count else 0
  have h (L : List Tag) : (((L.filter fun a => a.index == j).map Tag.count).sum : ℤ) =
      (L.map f).sum := by
    induction L with
    | nil => simp
    | cons a l ih =>
      by_cases e : a.index = j
      · simp only [List.filter_cons,beq_iff_eq,e,↓reduceIte,List.map_cons,List.sum_cons,
          Nat.cast_add,ih]
        simp [f,e]
      · simp [e,ih,f]
  rw [h]
  have eq := List.map_ofFn (f := tags.get) (g := f)
  rw [List.ofFn_get] at eq
  rw [eq,List.sum_ofFn]
  rfl

theorem attached_matched {rows : List (ℕ × CutRow)} {tags : List Tag}
    (ok : attached rows tags) : (jointRows rows tags).Matched := by
  simp only [attached,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  have valid (i : Fin tags.length) :
      (tags.get i).index < rows.length ∧
      ((tags.get i).left : ℤ) + (tags.get i).right ≤ (hostAt rows (tags.get i).index).width := by
    have v := ok.2 _ (List.get_mem tags i)
    unfold hostAt
    cases e : rows[(tags.get i).index]? with
    | none => rw [e] at v; contradiction
    | some p =>
      obtain ⟨c,x⟩ := p
      rw [e] at v
      have v := of_decide_eq_true v
      exact ⟨(List.getElem?_eq_some_iff.mp e).choose, v.2.2.2⟩
  refine ⟨Fin tags.length,univ,fun i => hostAt rows (tags.get i).index,
    fun b i => (tags.get i).degree b,fun i => (tags.get i).count,1,by decide,
    fun i _ => (valid i).2,?_,?_⟩
  · intro f
    simp only [jointRows,one_mul]
    calc
      _ = ∑ j ∈ range rows.length, ∑ i : Fin tags.length,
          if (tags.get i).index = j then ((tags.get i).count : ℤ) * f (hostAt rows j) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        rw [← ok.1 j (mem_range.mp hj),atIndex,Finset.sum_mul]
        simp [ite_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_eq,if_pos (mem_range.mpr (valid i).1)]
  · intro g
    simp [jointRows,Tag.degree]

#print axioms attached_matched
end Erdos151.Adaptive.Trial

open Erdos151.Adaptive.Trial

namespace Erdos151.Cap20.Limit

def jointMargins (L : Profile) (tags : List Tag) : Marginals :=
  jointRows ((L.filter fun a => decide (a.2.role = Role.stay)).map fun a => (a.1,a.2.x)) tags

theorem jointCut {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag}
    (h : joint n D L tags) (r : ℤ) : (jointMargins L tags).deficit r ≤ 0 :=
  (attached_matched h.2.2.1).cut r

theorem jointCuts20 (r : ℤ) :
    (jointMargins pairs160 tags160).deficit r ≤ 0 ∧
    (jointMargins hosts161 tags161).deficit r ≤ 0 :=
  ⟨jointCut joint160 r,
   jointCut joint161.2 r⟩

#print axioms jointCuts20
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit

def jointMargins (L : Profile) (tags : List Tag) : Marginals :=
  jointRows ((L.filter fun a => decide (a.2.role = Role.stay)).map fun a => (a.1,a.2.x)) tags

theorem jointCut {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag}
    (h : joint n D L tags) (r : ℤ) : (jointMargins L tags).deficit r ≤ 0 :=
  (attached_matched h.2.2.1).cut r

theorem jointCuts21 (r : ℤ) :
    (jointMargins pairs173 tags173).deficit r ≤ 0 ∧
    (jointMargins pairs174 tags174).deficit r ≤ 0 ∧
    (jointMargins pairs175 tags175).deficit r ≤ 0 ∧
    (jointMargins hosts176 tags176).deficit r ≤ 0 ∧
    (jointMargins pairs177 tags177).deficit r ≤ 0 ∧
    (jointMargins hosts178 tags178).deficit r ≤ 0 :=
  ⟨jointCut joint173 r,
   jointCut joint174 r,
   jointCut joint175 r,
   jointCut joint176.2 r,
   jointCut joint177 r,
   jointCut joint178.2 r⟩

#print axioms jointCuts21
end Erdos151.Cap21.Limit
