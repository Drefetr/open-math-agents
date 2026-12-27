import Intrinsic20
import SevenNeighbours

/-! A minimal witness meeting K cannot extend past a single cut vertex.
    Two colourings on the pieces agree on the empty common edge set. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

theorem single_exit (m : Minimal Q) (hit : y ∈ K) (on : y ∈ Q.support)
    (closed : ∀ i ∈ K, ∀ j, Q.Adj i j → j ∈ insert x K) :
    sites Q ⊆ insert x K := by
  intro v hv
  by_contra off
  obtain ⟨w,edge⟩ := mem_sites.mp hv
  obtain ⟨a,ha⟩ := m.2 (restrict Q (insert x K)) (fun _ _ e => e.1)
    (fun h => off (h edge).2.1)
  obtain ⟨u,hu⟩ := on
  obtain ⟨b,hb⟩ := m.2 (restrict Q Kᶜ) (fun _ _ e => e.1)
    (fun h => mem_compl.mp (h hu).2.1 hit)
  let c i j := if i ∈ K ∨ j ∈ K then a i j else b i j
  have agree (i j) (e : Q.Adj i j) (hi : i ∈ insert x K) (hj : j ∈ insert x K) :
      c i j = a i j := by
    apply if_pos
    simp only [mem_insert] at hi hj
    exact or_iff_not_imp_left.mpr fun ni => hj.resolve_left fun eq =>
      e.ne ((hi.resolve_right ni).trans eq.symm)
  apply m.1
  refine ⟨c,fun i j => by simp only [c,or_comm (a:=i ∈ K),ha.1 i j,hb.1 i j],?_⟩
  intro i j l ij jl li mono
  by_cases some : i ∈ K ∨ j ∈ K ∨ l ∈ K
  · have all : i ∈ insert x K ∧ j ∈ insert x K ∧ l ∈ insert x K := by
      rcases some with h|h|h
      · exact ⟨mem_insert_of_mem h,closed i h j ij,closed i h l li.symm⟩
      · exact ⟨closed j h i ij.symm,mem_insert_of_mem h,closed j h l jl⟩
      · exact ⟨closed l h i li,closed l h j jl.symm,mem_insert_of_mem h⟩
    obtain ⟨si,sj,sl⟩ := all
    rw [agree i j ij si sj,agree j l jl sj sl,agree l i li sl si] at mono
    exact ha.2 i j l ⟨ij,si,sj⟩ ⟨jl,sj,sl⟩ ⟨li,sl,si⟩ mono
  · push Not at some
    obtain ⟨hi,hj,hl⟩ := some
    simp only [c,hi,hj,hl,or_self,if_false] at mono
    exact hb.2 i j l ⟨ij,mem_compl.mpr hi,mem_compl.mpr hj⟩
      ⟨jl,mem_compl.mpr hj,mem_compl.mpr hl⟩ ⟨li,mem_compl.mpr hl,mem_compl.mpr hi⟩ mono

theorem clean_size {L : ℕ} (floor : OrderFloor G (L+1)) (hit : y ∈ K) (on : y ∈ activeSet G)
    (closed : ∀ i ∈ K, ∀ j ∈ activeSet G, (markedGraph G).Adj i j → j ∈ insert x K) :
    L ≤ K.card := by
  obtain ⟨Q,w,u,e⟩ := (mem_filter.mp on).2
  have sub := single_exit (x:=x) w.2 hit ⟨u,e⟩ fun i hi j a =>
    closed i hi j (mem_filter.mpr ⟨mem_univ _,Q,w,i,a.symm⟩) (w.1 a)
  have bound := (card_le_card sub).trans (card_insert_le ..)
  rw [sites_card] at bound
  have := floor Q w
  omega

#print axioms single_exit
#print axioms clean_size
end
end Erdos151.Adaptive.Component
