import SortedProfile177
import FifthTrial
import ImmediateBridge

/-! A single ordered list of graph vertices funds every prefix test.
The residual maximum is computed on the remaining preliminary rows. -/
namespace Erdos151.Cap21.Limit.ImmediateFee
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.PriceCheck.Paired.Live.Second
open Erdos151.Adaptive LiveCell
open scoped Classical

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T P : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Record the next maximum even at the end of the chosen prefix. -/
theorem chronological (s : Series C q β G T z D P k p) (deg : Bool → Fin n → ℕ)
    (m : ℕ) (lt : m < k) :
    let t := Trial.record G T z D deg
    ∃ (xs : List (Fin n)) (g : ℤ), xs.length = m ∧ xs.Nodup ∧
      (∀ i ∈ xs, i ∈ P ∧ i ∈ t.pre) ∧
      ∀ j ≤ m, ∃ i ∈ t.pre, i ∈ D i ∧ D i = P \ (xs.take j).toFinset ∧
        ((xs.map t.state)[j]?.map State.score).getD g = (t.state i).score ∧
        ∀ y ∈ t.pre, y ∈ D i → (t.state y).score ≤ (t.state i).score := by
  intro t
  induction m generalizing k p P with
  | zero =>
    obtain ⟨x,_,hp,pre,_,eq,_,highest,_⟩ := Trial.next_record s lt deg
    refine ⟨[],(t.state x).score,rfl,by simp,by simp,?_⟩
    intro j le
    obtain rfl : j = 0 := by omega
    exact ⟨x,pre,eq.symm ▸ hp,by simpa using eq,rfl,by rw [eq]; exact highest⟩
  | succ m ih =>
    obtain ⟨x,_,hp,pre,_,eq,_,highest,tail⟩ := Trial.next_record s (by omega) deg
    obtain ⟨xs,g,len,nd,mem,steps⟩ := ih tail (by omega)
    refine ⟨x::xs,g,by simp [len],List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
    · intro hx
      exact (notMem_erase _ _) (mem x hx).1
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact ⟨hp,pre⟩
      exact ⟨(mem_erase.mp (mem y h).1).2,(mem y h).2⟩
    · rintro (_|j) le
      · exact ⟨x,pre,eq.symm ▸ hp,by simpa using eq,rfl,by rw [eq]; exact highest⟩
      obtain ⟨i,hi,hD,hd,score,maximal⟩ := steps j (by omega)
      refine ⟨i,hi,hD,?_,score,maximal⟩
      rw [hd]
      ext y
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.take_succ_cons,List.mem_cons]
      tauto

private theorem removed_eq (t : Trial n) (xs : List (Fin n)) (nd : xs.Nodup) (g : ℤ) :
    removed (xs.map t.state) g =
      ∑ i ∈ xs.toFinset, if g ≤ (t.state i).score then (1:ℤ) else 0 := by
  rw [List.sum_toFinset _ nd]
  unfold removed
  clear nd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : g ≤ (t.state x).score <;> simp [h,ih,add_comm]

theorem fundedPrefixes (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    {d : ℤ} (pos : 0 < d) (L : Profile) (U : Entries) (m : ℕ) (lt : m < k) :
    let t := Trial.record G T z D (fun j => graphDegree (side (untrimmed good) j))
    (∀ f : CutRow → ℤ, ws L (fun y => if y.gone then f y.x else 0) =
      d * ∑ y ∈ univ \ T.erase z, f (t.row y)) →
    (jointSeven L (tags U)).slack2 = d * t.seven.slack2 →
    (∀ a, ws L (bandWeight (a-26)) =
      d * ∑ i ∈ t.pre, if a ≤ (t.state i).score then (1:ℤ) else 0) →
    ∃ (xs : List (Fin n)) (g : ℤ), xs.length = m ∧ xs.Nodup ∧ xs.toFinset ⊆ t.pre ∧
      nextHeight d L (xs.map t.state) g ∧ prefixTests d L U (xs.map t.state) g = true := by
  intro t counts slack bands
  obtain ⟨xs,g,len,nd,mem,steps⟩ :=
    chronological s (fun j => graphDegree (side (untrimmed good) j)) m lt
  have sub : xs.toFinset ⊆ t.pre := fun i hi => (mem i (List.mem_toFinset.mp hi)).2
  refine ⟨xs,g,len,nd,sub,?_,?_⟩
  · obtain ⟨x,hx,hD,eq,grade,maximal⟩ := steps xs.length len.le
    rw [List.take_length] at eq
    have endRow : (xs.map t.state)[xs.length]? = none :=
      List.getElem?_eq_none (by simp)
    change ((xs.map t.state)[xs.length]?.map State.score).getD g = (t.state x).score at grade
    rw [endRow] at grade
    change g = (t.state x).score at grade
    have eq' : t.pre \ xs.toFinset = t.pre ∩ D x := by rw [eq]; ext; simp
    let f := fun (a : ℤ) i => if a ≤ (t.state i).score then (1:ℤ) else 0
    have split (a) : ws L (bandWeight (a-26)) =
        d * ((∑ i ∈ t.pre ∩ D x, f a i) + removed (xs.map t.state) a) := by
      rw [bands,removed_eq t xs nd,← eq',sum_sdiff sub]
    have zero : ∑ i ∈ t.pre ∩ D x, f (g+1) i = 0 := by
      apply sum_eq_zero
      intro i hi
      have le : (t.state i).score ≤ (t.state x).score := maximal i (mem_inter.mp hi).1 (mem_inter.mp hi).2
      exact if_neg (by omega)
    have one : 0 < ∑ i ∈ t.pre ∩ D x, f g i := by
      refine sum_pos' (fun i _ => by unfold f; split <;> decide)
        ⟨x,mem_inter.mpr ⟨hx,hD⟩,by simp [f,grade]⟩
    unfold nextHeight
    rw [split,split,zero,zero_add]
    exact ⟨rfl,mul_lt_mul_of_pos_left (by omega) pos⟩
  · apply List.all_eq_true.mpr
    intro j hj
    rw [List.mem_range,List.length_map,len] at hj
    obtain ⟨x,hx,_,eq,grade,_⟩ := steps j (by omega)
    have past : (xs.take j).toFinset = univ \ D x := by rw [eq]; ext; simp
    rw [← List.map_take,grade]
    exact funded s hx good _ (nd.sublist (List.take_sublist _ _)) past pos L U counts slack

#print axioms chronological
#print axioms fundedPrefixes
end Erdos151.Cap21.Limit.ImmediateFee
