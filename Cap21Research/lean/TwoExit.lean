import ComponentExit

/-! The two restrictions can share one edge. Globally interchange the
    colours on the second restriction when the colours there differ. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

theorem two_exit {z : Fin n} (m : Minimal Q) (hit : y ∈ K) (on : y ∈ Q.support)
    (closed : ∀ i ∈ K, ∀ j, Q.Adj i j → j ∈ insert x (insert z K)) :
    sites Q ⊆ insert x (insert z K) := by
  intro v hv
  by_contra off
  obtain ⟨w,edge⟩ := mem_sites.mp hv
  obtain ⟨a,ha⟩ := m.2 (restrict Q (insert x (insert z K))) (fun _ _ e => e.1)
    (fun h => off (h edge).2.1)
  obtain ⟨u,hu⟩ := on
  obtain ⟨b,hb⟩ := m.2 (restrict Q Kᶜ) (fun _ _ e => e.1)
    (fun h => mem_compl.mp (h hu).2.1 hit)
  let flip (v : Bool) := if b x z = a x z then v else !v
  have inj : Function.Injective flip := by
    intro i j h
    by_cases e : b x z = a x z <;> simpa [flip,e] using h
  have common : flip (b x z) = a x z := by
    unfold flip
    cases b x z <;> cases a x z <;> decide
  let c i j := if i ∈ K ∨ j ∈ K then a i j else flip (b i j)
  have agree (i j) (e : Q.Adj i j) (hi : i ∈ insert x (insert z K)) (hj : j ∈ insert x (insert z K)) :
      c i j = a i j := by
    unfold c
    split
    · rfl
    · rename_i off
      push Not at off
      simp only [mem_insert,off.1,off.2,or_false] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (e.ne rfl).elim
      · exact common
      · rw [hb.1,ha.1]
        exact common
      · exact (e.ne rfl).elim
  apply m.1
  refine ⟨c,fun i j => by simp only [c,or_comm (a:=i ∈ K),ha.1 i j,hb.1 i j],?_⟩
  intro i j l ij jl li mono
  by_cases some : i ∈ K ∨ j ∈ K ∨ l ∈ K
  · have all : i ∈ insert x (insert z K) ∧ j ∈ insert x (insert z K) ∧ l ∈ insert x (insert z K) := by
      rcases some with h|h|h
      · exact ⟨mem_insert_of_mem (mem_insert_of_mem h),closed i h j ij,closed i h l li.symm⟩
      · exact ⟨closed j h i ij.symm,mem_insert_of_mem (mem_insert_of_mem h),closed j h l jl⟩
      · exact ⟨closed l h i li,closed l h j jl.symm,mem_insert_of_mem (mem_insert_of_mem h)⟩
    obtain ⟨si,sj,sl⟩ := all
    rw [agree i j ij si sj,agree j l jl sj sl,agree l i li sl si] at mono
    exact ha.2 i j l ⟨ij,si,sj⟩ ⟨jl,sj,sl⟩ ⟨li,sl,si⟩ mono
  · push Not at some
    obtain ⟨hi,hj,hl⟩ := some
    simp only [c,hi,hj,hl,or_self,if_false] at mono
    exact hb.2 i j l ⟨ij,mem_compl.mpr hi,mem_compl.mpr hj⟩
      ⟨jl,mem_compl.mpr hj,mem_compl.mpr hl⟩ ⟨li,mem_compl.mpr hl,mem_compl.mpr hi⟩ ⟨inj mono.1,inj mono.2⟩

#print axioms two_exit
end
end Erdos151.Adaptive.Component
