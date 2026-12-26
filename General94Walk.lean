import General94Profile
import GeneralDirectWalk

/-!
# A payment certificate priced at the last witness order

The shortfall choice does not depend on the excess floor. Carry the
floor selected at the last deletion backwards through the same walk.
Shrinking by at least one at each step bounds that last order.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates Order27
open scoped Classical
open private next_step from GeneralDirectWalk

variable {n C q : Nat} {G : SimpleGraph (Fin n)}

theorem profile_suffix (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (qpos : 0 < q) (sz : OrderFloor G q)
    (base : ∀ Q, Witness G Q → 8 ≤ exc Q)
    (fl : ∀ Q, Witness G Q → excessAt (order Q) ≤ exc Q)
    {P : Finset (Fin n)} {i : Nat} {p a : Int} (w : Walk G i P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v, Walk G (i+(k+1)) S (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) S) ∧ q+k ≤ (liveSet G P).card ∧
      ∀ β : Int, β ≤ excessAt ((liveSet G P).card-k) → β+8*k ≤ energy G P ∧
      bonus q β k ≤ ((q : Int)+k)*(u-(4*(C : Int)-16)*(k+1)) + 2*(k+1)*reserve C G P := by
  obtain ⟨x,mem,least⟩ := exists_min_image _ (shortfall C G P) (liveSet_nonempty_of_bad bad)
  have hx : Live G P x := (mem_filter.mp mem).2
  have pick (β : Int) (j : Nat) (size : q+j ≤ (liveSet G P).card) (en : β+8*j ≤ energy G P) :
      ((q : Int)+j)*shortfall C G P x + (β+8*j) ≤ reserve C G P := by
    have h := shortfall_price h4 cap mem least size
    rw [Nat.cast_add] at h
    omega
  by_cases good : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨Q,h,inside,_⟩ := hx
    have orderBound : order Q ≤ (liveSet G P).card := by
      unfold order gcount graphSupport
      apply card_le_card
      intro y hy
      simp only [mem_filter,mem_univ,true_and] at hy
      have inQ : y ∈ Q.support := hy
      exact mem_filter.mpr ⟨inside y inQ,Q,h,inside,inQ⟩
    have size : q+0 ≤ (liveSet G P).card := (sz Q h).trans orderBound
    refine ⟨0,_,payAt G P x,creditAt G P x,w.step (mem_filter.mp mem).2,good,
      size,fun β b => ?_⟩
    have en : β ≤ energy G P := (b.trans (excessAt_anti (show order Q ≤ (liveSet G P).card-0 by omega))).trans
      ((fl _ h).trans (energy_contains h4 h inside))
    refine ⟨by simpa using en,?_⟩
    have bound := pick β 0 size (by simpa using en)
    rw [shortfall_eq C,bonus]
    simp only [Nat.cast_zero,add_zero,mul_zero] at bound ⊢
    linarith only [bound]
  obtain ⟨k,S,u,v,tail,last,small,bound⟩ :=
    profile_suffix h4 cap qpos sz base fl (w.step hx) good
  have shrink := liveSet_card_step hx
  have size : q+(k+1) ≤ (liveSet G P).card := by omega
  refine ⟨k+1,S,payAt G P x+u,creditAt G P x+v,?_,last,size,fun β b => ?_⟩
  · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
    exact tail
  obtain ⟨energy',price⟩ := bound β (b.trans (excessAt_anti (by omega)))
  have gain := energy_erase h4 base hx
  have en : β+8*(↑(k+1 : Nat) : Int) ≤ energy G P := by omega
  refine ⟨en,?_⟩
  have decrease : reserve C G (P.erase x) + shortfall C G P x ≤ reserve C G P := by
    have h := reserve_erase h4 cap hx
    have e := (deficit_bounds h4 cap mem).1
    unfold shortfall
    omega
  have best := pick β _ size en
  rw [Nat.cast_add,Nat.cast_one,← add_assoc (q : Int)] at best
  have le := next_step (a := (q : Int)+k) (j := (k : Int)+1)
    (by omega) (by omega) (by omega) best decrease price
  rw [show (q : Int)+k-(k+1) = q-1 by omega] at le
  rw [shortfall_eq C,bonus,Nat.cast_add,Nat.cast_one,← add_assoc (q : Int)]
  exact le.trans_eq (by ring)
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega

theorem profiled_walk (lo : 94 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 15)
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      24+k ≤ supportSize G ∧ excessAt (supportSize G-k)+8*k ≤ exc (J G) ∧
      bonus 24 (excessAt (supportSize G-k)) k ≤ (24+(k : Int))*(p-44*(k+1)) +
        2*(k+1)*reserve 15 G univ := by
  have start : ¬ GraphColourable (restrict (markedGraph G) univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,mem_univ _,mem_univ _⟩ ⟨yz,mem_univ _,mem_univ _⟩ ⟨zx,mem_univ _,mem_univ _⟩⟩
  obtain ⟨k,S,p,a,w,good,size,h⟩ :=
    profile_suffix h4 cap (by decide : 0 < 24) (floor24_of_cap15 lo h4 cap)
      (fun _ h => le_trans (by decide) (floor16_of_cap15 lo h4 cap h))
      (fun _ h => witness_profile lo h4 cap h) (Walk.root (G := G)) start
  obtain ⟨en,price⟩ := h _ le_rfl
  rw [root_live] at size en price
  rw [energy_root] at en
  simp only [Nat.zero_add,Int.zero_add] at w
  exact ⟨k,S,p,a,w,good,size,en,price⟩

end Erdos151.GeneralLower.PaidDeletion.DirectBand
