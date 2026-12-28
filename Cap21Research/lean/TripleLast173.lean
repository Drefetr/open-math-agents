import TripleBalance173

/-! Retain maximality at the last step of the triple-weight walk. -/
namespace Erdos151.Cap21.TripleLast
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section


open Erdos151.Cap21.Triple
variable {n C q : ℕ} {β : ℤ} {G : SimpleGraph (Fin n)}

open private Erdos151.Adaptive.trace_floor from Trace19

theorem maxRun (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {i : ℕ} {p a : ℤ} (w : Walk G i P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k T z D u v, Run C q β G T z D P k u ∧
      (∀ y ∈ liveSet G T, priorityScore C G T z ≤ priorityScore C G T y) ∧
      Walk G (i+(k+1)) (T.erase z) (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) (T.erase z)) := by
  obtain ⟨x,mx,xs⟩ := exists_min_image _ (priorityScore C G P) (liveSet_nonempty_of_bad bad)
  have hx := (mem_filter.mp mx).2
  by_cases gx : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨lo,en⟩ := Erdos151.Adaptive.trace_floor h4 sz fl hx
    exact ⟨0,P,x,fun _ => P,_,_,.stop hx lo en rfl,xs,w.step hx,gx⟩
  obtain ⟨k,T,z,D,u,v,path,least,tail,good⟩ := maxRun h4 sz fl (w.step hx) gx
  refine ⟨k+1,T,z,Function.update D x P,payAt G P x+u,creditAt G P x+v,
    .step hx xs (by simp) (path.change ?_),least,?_,good⟩
  · exact fun y hy => Function.update_of_ne (mem_erase.mp hy).1 _ _
  · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
    exact tail
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega

open private Erdos151.Cap21.Triple.terminal_positive from TriplePeak173

variable {T : Finset (Fin n)} {D : Fin n → Finset (Fin n)} {z : Fin n} {k : ℕ} {p : ℤ}

theorem exactPeak (s : Run 21 20 16 G T z D univ k p)
    (least : ∀ y ∈ liveSet G T, priorityScore 21 G T z ≤ priorityScore 21 G T y)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    ∃ m : ℤ, 3 ≤ m ∧ m ≤ 39 ∧
      (∀ y ∈ liveSet G T, -m ≤ priorityScore 21 G T y) ∧
      (∀ x ∈ univ \ T, m ≤ levelAt 21 G D x) ∧
      levelAt 21 G D z = m := by
  obtain ⟨_,last,lo,_,atZ⟩ := s.last
  have live : z ∈ liveSet G T := mem_filter.mpr ⟨last.mem,last⟩
  refine ⟨-priorityScore 21 G T z,?_,?_,?_,?_,?_⟩
  · obtain ⟨y,hy,high⟩ := Erdos151.Cap21.Triple.terminal_positive s
    have score := least y hy
    have bareBound := into_nonneg (bare G) T y
    unfold priorityScore at score ⊢
    omega
  · have bound := (deficit_bounds h4 cap live).2
    have bareBound := into_nonneg (bare G) T z
    unfold deficit at bound
    unfold priorityScore
    omega
  · simpa only [neg_neg] using least
  · intro x hx
    obtain ⟨sub,_,sel⟩ := s.pre hx
    exact neg_le_neg ((sel z (liveSet_subset sub live)).trans (priority_mono sub 21 G z))
  · unfold levelAt
    rw [atZ]

#print axioms maxRun
#print axioms exactPeak

end
end Erdos151.Cap21.TripleLast
