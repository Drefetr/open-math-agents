import NestedRetain
import InitialLink

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27 Component
open scoped Classical
noncomputable section

variable {n p : ℕ} {G : SimpleGraph (Fin n)} {x z : Fin n} {T P : Finset (Fin n)}

theorem through (h4 : G.CliqueFree 4) (xa : x ∈ activeSet G)
    (zL : z ∈ link G x) (hp : 1 ≤ p) (lp : p ≤ 3) :
    ∃ T ⊆ link G x, z ∈ T ∧ T.card = p ∧ G.IsIndepSet (T : Set (Fin n)) := by
  let B := (activeSet G).filter (endpoint G z x)
  have b := three_endpoints h4 xa (link_near z zL).symm
  have inc : B ⊆ link G x := fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
  have size : p-1 = 0 ∨ limit (p-1-1) < B.card := by
    change 3 ≤ B.card at b
    have ll : limit (p-1-1) ≤ 2 := by
      rcases (show p-1-1=0 ∨ p-1-1=1 by omega) with h|h <;> rw [h] <;> decide
    exact Or.inr (by omega)
  obtain ⟨U,u,sz,ind⟩ := retain h4 (fun y hy => link_near y (inc hy)) (by omega : p-1 ≤ 5) size
  have nz : z ∉ U := fun c => (mem_filter.mp (u c)).2.2.2.1 rfl
  refine ⟨insert z U,insert_subset zL (u.trans inc),mem_insert_self ..,by
    rw [card_insert_of_notMem nz];omega,?_⟩
  intro i hi j hj ne e
  rcases mem_insert.mp hi with rfl|hi'
  · exact (mem_filter.mp (u ((mem_insert.mp hj).resolve_left ne.symm))).2.2.1 e
  rcases mem_insert.mp hj with rfl|hj'
  · exact (mem_filter.mp (u hi')).2.2.1 e.symm
  exact ind hi' hj' ne e

theorem full_twenty (h4 : G.CliqueFree 4) (sz : (P ∩ activeSet G).card = 20)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    176 ≤ mass (markedGraph G) (P ∩ activeSet G) ∧
    ∀ y ∈ P ∩ activeSet G, 8 ≤ into (markedGraph G) (P ∩ activeSet G) y := by
  obtain ⟨x,Q,w,sub,hit⟩ := exists_live_of_bad bad
  have inc : sites Q ⊆ P ∩ activeSet G := by
    intro y hy
    have e := mem_sites.mp hy
    exact live_in_active (G:=G) (P:=P) (mem_filter.mpr ⟨sub y e,Q,w,sub,e⟩)
  obtain ⟨lo,ex⟩ := intrinsic20 h4 w
  have eq := eq_of_subset_of_card_le inc (by rw [sites_card,sz];exact lo)
  rw [← eq]
  constructor
  · have h := mass_mono_graph w.1 (sites Q)
    rw [supported_mass (F:=Q) (fun _ _ e => ⟨member e,member e.symm⟩),← twice_eq_edges] at h
    unfold exc at ex
    omega
  intro y hy
  have sub' : Q.neighborFinset y ⊆ (sites Q).filter ((markedGraph G).Adj y) := by
    intro i hi
    have e := (mem_neighborFinset _ _ _).mp hi
    exact mem_filter.mpr ⟨member e.symm,w.1 e⟩
  have d := card_le_card sub'
  rw [card_neighborFinset_eq_degree] at d
  have := minimum (h4.anti (show Q ≤ G from fun _ _ e => (w.1 e).1)) w.2 hy
  rw [into_card]
  omega

#print axioms through
#print axioms full_twenty
end
end Erdos151.Cap21.Nested
