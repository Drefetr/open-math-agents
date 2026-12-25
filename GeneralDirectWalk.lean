import GeneralCap14Walk

/-!
A maximum-payment walk at an arbitrary literal safe-set cap.

The reserve is twice the current bare deficit plus the internal bare
mass of the live set. A bare edge leaving the live set pays for its own
effect on the surviving deficit. This permits maximizing the full
payment, and charging the live energy at every stage of the walk.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n C q : Nat} {β : Int} {G Q : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {x : Fin n}

def deficit (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  (C : Int) - 8 - into (bare G) P x

def reserve (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Int :=
  2 * (∑ x ∈ liveSet G P, deficit C G P x) + mass (bare G) (liveSet G P)

/-- Half the shortfall from the maximum step payment. -/
def shortfall (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  2 * deficit C G P x - extraAt G P x

theorem shortfall_eq (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :
    payAt G P x = 4*(C : Int)-16-2*shortfall C G P x := by
  unfold payAt shortfall deficit extraAt
  ring

theorem deficit_bounds (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (mem : x ∈ liveSet G P) :
    0 ≤ extraAt G P x ∧ extraAt G P x ≤ deficit C G P x := by
  refine ⟨live_weight_nonneg h4 mem,?_⟩
  have b := into_mono (bare G) (subset_univ P) x
  have m := into_mono (markedGraph G) (subset_univ (liveSet G P)) x
  rw [into_card (bare G) univ] at b
  rw [into_card (markedGraph G) univ] at m
  have d := degree_partition G x
  have capD := graphDegree_le_of_cap h4 cap x
  change into (bare G) P x ≤ (graphDegree (bare G) x : Int) at b
  change into (markedGraph G) (liveSet G P) x ≤
    (graphDegree (markedGraph G) x : Int) at m
  unfold deficit extraAt
  omega

theorem reserve_root (C : Nat) (G : SimpleGraph (Fin n)) :
    ∑ x, (cutRow G x).reserve C = reserve C G univ := by
  simp only [CutRow.reserve,cutRow,decide_eq_true_eq]
  rw [sum_live,reserve,root_live,sum_add_distrib,← mul_sum,mass]
  simp only [deficit,into_card]
  rfl

theorem reserve_energy (h4 : G.CliqueFree 4) (cap : graphCap G C) :
    2*energy G P ≤ reserve C G P := by
  have le : energy G P ≤ ∑ x ∈ liveSet G P, deficit C G P x := by
    rw [energy_sum]
    exact sum_le_sum fun _ mem => (deficit_bounds h4 cap mem).2
  have pos : 0 ≤ mass (bare G) (liveSet G P) := sum_nonneg fun _ _ => into_nonneg _ _ _
  rw [reserve]
  omega

/-- The internal bare term is counted in both directions. Deleting more
live vertices can only improve the estimate. -/
theorem reserve_erase (h4 : G.CliqueFree 4) (cap : graphCap G C) (hx : Live G P x) :
    reserve C G (P.erase x) + 2*deficit C G P x ≤ reserve C G P := by
  let U := liveSet G P
  let S := liveSet G (P.erase x)
  have liveX : x ∈ U := mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : S ⊆ U.erase x := fun v hv => mem_erase.mpr
    ⟨(mem_erase.mp (mem_filter.mp hv).1).1, liveSet_subset (erase_subset x P) hv⟩
  have old : (∑ v ∈ S, deficit C G P v) ≤ ∑ v ∈ U.erase x, deficit C G P v := by
    refine sum_le_sum_of_subset_of_nonneg sub fun v hv _ => ?_
    have h := deficit_bounds h4 cap (mem_of_mem_erase hv)
    exact h.1.trans h.2
  have links : mass (bare G) S ≤ mass (bare G) (U.erase x) := by
    unfold mass
    exact (sum_le_sum (s := S) fun v _ => into_mono (bare G) sub v).trans
      (sum_le_sum_of_subset_of_nonneg sub fun v _ _ => into_nonneg _ _ _)
  have inc := into_mono (bare G) (sub.trans (erase_subset x U)) x
  have row (v : Fin n) : deficit C G (P.erase x) v =
      deficit C G P v + incidence (bare G) x v := by
    have cut : into (bare G) (P.erase x) v + incidence (bare G) v x =
        into (bare G) P v := sum_erase_add P _ hx.mem
    have sym : incidence (bare G) v x = incidence (bare G) x v := by
      simp only [incidence, (bare G).adj_comm v x]
    rw [sym] at cut
    unfold deficit
    omega
  have decomp := sum_erase_add U (deficit C G P) liveX
  have bareDrop := mass_erase (bare G) liveX
  unfold reserve
  change 2 * (∑ v ∈ S, deficit C G (P.erase x) v) + mass (bare G) S + _ ≤
    2 * (∑ v ∈ U, deficit C G P v) + mass (bare G) U
  simp only [row,sum_add_distrib]
  change (∑ v ∈ S, incidence (bare G) x v) ≤ into (bare G) U x at inc
  omega

theorem shortfall_price (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (mem : x ∈ liveSet G P) (least : ∀ y ∈ liveSet G P,
      shortfall C G P x ≤ shortfall C G P y)
    {l : Nat} (size : l ≤ (liveSet G P).card) :
    (l : Int) * shortfall C G P x + energy G P ≤ reserve C G P := by
  have h := deficit_bounds h4 cap mem
  have pos : 0 ≤ shortfall C G P x := by unfold shortfall; omega
  have le := mul_le_mul_of_nonneg_right (show (l : Int) ≤ (liveSet G P).card by omega) pos
  have avg : (∑ _y ∈ liveSet G P, shortfall C G P x) ≤
      ∑ y ∈ liveSet G P, shortfall C G P y := sum_le_sum least
  have m : 0 ≤ mass (bare G) (liveSet G P) := sum_nonneg fun _ _ => into_nonneg _ _ _
  rw [sum_const,nsmul_eq_mul] at avg
  unfold shortfall at avg le
  rw [sum_sub_distrib,← mul_sum] at avg
  have e : energy G P = ∑ y ∈ liveSet G P, extraAt G P y := energy_sum
  rw [reserve,e,shortfall]
  omega

/-- The bonus counts energy at each live stage. The denominator in the
walk bound itself is q+k, the least possible initial live count. -/
def bonus (q : Nat) (β : Int) : Nat → Int
  | 0 => 2*β
  | k+1 =>
    (((q : Int)+k+1)*bonus q β k + 2*(q-1 : Int)*(β+8*(k+1))) / (q+k : Int)

private theorem next_step {a j b e M R r y : Int} (pos : 0 < a) (hj : 0 ≤ j)
    (le : j ≤ a) (selection : (a+1)*r + e ≤ M) (update : R + r ≤ M)
    (tail : b ≤ a*y+2*j*R) :
    ((a+1)*b+2*(a-j)*e)/a ≤ (a+1)*(y-2*r)+2*(j+1)*M := by
  have round := Int.ediv_mul_le ((a+1)*b+2*(a-j)*e) pos.ne'
  have step := mul_le_mul_of_nonneg_left selection (show 0 ≤ 2*(a-j) by omega)
  have price := mul_le_mul_of_nonneg_left tail (show 0 ≤ a+1 by omega)
  have save := mul_le_mul_of_nonneg_left update
    (show 0 ≤ 2*j*(a+1) by positivity)
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [round, step, price, save]

theorem weighted_suffix (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (qpos : 0 < q) (sz : OrderFloor G q) (base : 8 ≤ β)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {i : Nat} {p a : Int} (w : Walk G i P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v, Walk G (i+(k+1)) S (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) S) ∧ q+k ≤ (liveSet G P).card ∧
      β+8*k ≤ energy G P ∧
      bonus q β k ≤ ((q : Int)+k)*(u-(4*(C : Int)-16)*(k+1)) + 2*(k+1)*reserve C G P := by
  obtain ⟨x,mem,least⟩ := exists_min_image _ (shortfall C G P) (liveSet_nonempty_of_bad bad)
  have hx : Live G P x := (mem_filter.mp mem).2
  have pick (j : Nat) (size : q+j ≤ (liveSet G P).card) (en : β+8*j ≤ energy G P) :
      ((q : Int)+j)*shortfall C G P x + (β+8*j) ≤ reserve C G P := by
    have h := shortfall_price h4 cap mem least size
    rw [Nat.cast_add] at h
    omega
  by_cases good : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨Q,h,inside,_⟩ := hx
    have size : q+0 ≤ (liveSet G P).card := by
      apply (sz _ h).trans
      unfold order gcount graphSupport
      apply card_le_card
      intro y hy
      simp only [mem_filter,mem_univ,true_and] at hy
      have inQ : y ∈ Q.support := hy
      exact mem_filter.mpr ⟨inside y inQ,Q,h,inside,inQ⟩
    have en := (fl _ h).trans (energy_contains h4 h inside)
    refine ⟨0,_,payAt G P x,creditAt G P x,w.step (mem_filter.mp mem).2,good,
      size,by simpa using en,?_⟩
    have bound := pick 0 size (by simpa using en)
    rw [shortfall_eq C,bonus]
    simp only [Nat.cast_zero,add_zero,mul_zero] at bound ⊢
    linarith only [bound]
  obtain ⟨k,S,u,v,tail,last,small,energy',price⟩ :=
    weighted_suffix h4 cap qpos sz base fl (w.step hx) good
  have shrink := liveSet_card_step hx
  have size : q+(k+1) ≤ (liveSet G P).card := by omega
  have gain := energy_erase h4 (fun R h => base.trans (fl R h)) hx
  have en : β+8*(↑(k+1 : Nat) : Int) ≤ energy G P := by omega
  refine ⟨k+1,S,payAt G P x+u,creditAt G P x+v,?_,last,size,en,?_⟩
  · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
    exact tail
  have decrease : reserve C G (P.erase x) + shortfall C G P x ≤ reserve C G P := by
    have h := reserve_erase h4 cap hx
    have e := (deficit_bounds h4 cap mem).1
    unfold shortfall
    omega
  have best := pick _ size en
  rw [Nat.cast_add,Nat.cast_one,← add_assoc (q : Int)] at best
  have le := next_step (a := (q : Int)+k) (j := (k : Int)+1)
    (by omega) (by omega) (by omega) best decrease price
  rw [show (q : Int)+k-(k+1) = q-1 by omega] at le
  rw [shortfall_eq C,bonus,Nat.cast_add,Nat.cast_one,← add_assoc (q : Int)]
  exact le.trans_eq (by ring)
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega

/-- No completion, signing reduction, or local price source is needed
for this walk. The two lower floors describe the actual witnesses. -/
theorem weighted_walk (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (qpos : 0 < q) (sz : OrderFloor G q) (base : 8 ≤ β)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q) (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      q+k ≤ supportSize G ∧ β+8*k ≤ exc (J G) ∧
      bonus q β k ≤ ((q : Int)+k)*(p-(4*(C : Int)-16)*(k+1)) +
        2*(k+1)*reserve C G univ := by
  have start : ¬ GraphColourable (restrict (markedGraph G) univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,mem_univ _,mem_univ _⟩ ⟨yz,mem_univ _,mem_univ _⟩ ⟨zx,mem_univ _,mem_univ _⟩⟩
  obtain ⟨k,S,p,a,w,good,size,en,price⟩ :=
    weighted_suffix h4 cap qpos sz base fl (Walk.root (G := G)) start
  rw [root_live] at size
  rw [energy_root] at en
  simp only [Nat.zero_add,Int.zero_add] at w
  exact ⟨k,S,p,a,w,good,size,en,price⟩

private theorem three_misses (h : Nat) :
    (3+h).choose 3 = (3+h)*(2+h)*(1+h)/6 := by
  rw [add_comm 3,Nat.choose_eq_asc_factorial_div_factorial]
  norm_num [Nat.ascFactorial,Nat.factorial]
  congr 1
  ring

private theorem hit_at_le {cost : Nat → Nat → Nat} (covers : Covers C cost)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    (cutRow G v).hitCharge cost C (supportSize G) ≤
      ∑ x ∈ activeSet G, (budget G v x : Int) := by
  have out := inactive_outgoing G v (activeSet G)
  have hit := first_contacts h4 (activeSet G) v
  have lo := directional_repair_of covers h4 cap (activeSet G) v
  have room := contact_room G (activeSet G) v
  have nv := mem_compl.mp hv
  rw [degTo_partition,if_neg nv,add_zero] at room
  change _ + _ = supportSize G at room
  have unh := unhit_bound_of h4 cap v
  rw [three_misses] at unh
  rw [CutRow.hitCharge,row_degree,← Nat.cast_sum]
  simp only [cutRow,decide_eq_true_eq,mt mem_activeSet.mpr nv,if_false]
  omega

theorem hit_at_sum {cost : Nat → Nat → Nat} (covers : Covers C cost)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) {s : Nat} (low : s ≤ supportSize G) :
    0 ≤ ∑ v, (cutRow G v).hitAt cost C s := by
  have est := sum_le_sum (s := (activeSet G)ᶜ) fun _ hv => hit_at_le covers h4 cap hv
  have ignore : (∑ v, (cutRow G v).hitCharge cost C (supportSize G)) =
      ∑ v ∈ (activeSet G)ᶜ, (cutRow G v).hitCharge cost C (supportSize G) := by
    symm
    rw [← sum_inactive]
    apply sum_congr rfl
    intro v _
    by_cases h : active G v <;> simp [CutRow.hitCharge,cutRow,h]
  have bound : 0 ≤ ∑ v, (cutRow G v).hitAt cost C (supportSize G) := by
    simp only [CutRow.hitAt,sum_sub_distrib,← Nat.cast_sum,inactive_raw_sum,ignore]
    simp only [← Nat.cast_sum] at est
    omega
  apply bound.trans
  apply sum_le_sum
  intro v _
  unfold CutRow.hitAt CutRow.hitCharge
  dsimp only
  split <;> omega

/-- Combining the two directed contact estimates with a local price.
Both flows cancel on the original active cut. -/
theorem WalkPrice.bound {cost : Nat → Nat → Nat} {n₀ : Nat} (p : WalkPrice)
    (covers : Covers C cost) (valid : p.valid C n₀ cost = true)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (tri : 8*(supportSize G : Int) + β ≤ 2*(insideTriangles G (activeSet G)).card)
    (low : p.lo ≤ supportSize G) :
    p.width*graphWidth G + p.reserve*DirectBand.reserve C G univ +
    p.roots*(3*β + 4*((n : Int)-n₀)*supportSize G) + p.energy*exc (J G) ≤
      n*p.ic + (p.ac-p.ic)*supportSize G := by
  obtain ⟨signs,test⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨a,b,c⟩ := of_decide_eq_true signs
  have row (v) := of_decide_eq_true (checkRowAt test h4 cap v)
  have total := sum_le_sum (s := univ) fun v _ => row v
  simp only [sum_add_distrib,← mul_sum,markFlow_zero,bareFlow_zero,count_live,width_sum,
    reserve_root,excess_live,mul_zero,add_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at total
  have reverse : 0 ≤ ∑ v, (cutRow G v).inactiveAt cost p.lo := by
    apply (inactive_reserve_sum_of covers h4 cap).trans
    apply sum_le_sum
    intro v _
    unfold CutRow.inactiveAt CutRow.inactiveCharge
    split <;> omega
  have hits := hit_at_sum covers h4 cap low
  have roots : 3*β + 4*((n : Int)-n₀)*supportSize G ≤
      ∑ v, (cutRow G v).activeAt cost n₀ := by
    have per (x : CutRow) :
        x.activeAt cost n₀ = x.activeAt cost n + 4*((n : Int)-n₀)*x.count := by
      unfold CutRow.activeAt CutRow.activeCharge CutRow.count
      split <;> ring
    simp only [per,sum_add_distrib,← mul_sum,count_live]
    exact add_le_add_left (active_reserve_sum_rank covers h4 cap tri) _
  linarith only [total,mul_nonneg b reverse,mul_nonneg c hits,mul_le_mul_of_nonneg_left roots a]

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
