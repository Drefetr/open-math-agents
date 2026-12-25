import GeneralCap14Average
import GeneralCap14Endpoint

/-!
# Active degrees along a walk

The original active set matters even when several witnesses disappear
at once. Only the selected vertex is erased from that set. The load
on the survivors is the sum of their degrees on the two terminal sides.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n C j : Nat} {G F : SimpleGraph (Fin n)} {P S : Finset (Fin n)}
  {x : Fin n} {p a : Int}

theorem supported_degree (sub : ∀ ⦃x y⦄, F.Adj x y → x ∈ P ∧ y ∈ P) (x : Fin n) :
    into F P x = (graphDegree F x : Int) := by
  have full : into F P x = into F univ x := by
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    simp [incidence,show ¬ F.Adj x y from fun e => hy (sub e).2]
  rw [full,into_card]
  rfl

theorem initial_active_load (h4 : G.CliqueFree 4) (cap : graphCap G C) :
    loadOn G univ (activeSet G) + exc (J G) ≤ (2*(C : Int)-8)*supportSize G := by
  rw [← energy_root,energy_sum,root_live,loadOn,← sum_add_distrib]
  have price (x) (_ : x ∈ activeSet G) :
      weighted G univ x + (into (markedGraph G) (activeSet G) x-8) ≤ 2*(C : Int)-8 := by
    have deg := graphDegree_le_of_cap h4 cap x
    have parts := degree_partition G x
    have mono := into_mono (markedGraph G) (subset_univ (activeSet G)) x
    rw [into_card (markedGraph G) univ] at mono
    change _ ≤ (graphDegree (markedGraph G) x : Int) at mono
    unfold weighted
    rw [into_card (bare G) univ,into_card (markedGraph G) univ]
    change 2*(graphDegree (bare G) x : Int) + graphDegree (markedGraph G) x + _ ≤ _
    omega
  have bound := sum_le_sum price
  rw [sum_const,nsmul_eq_mul,mul_comm] at bound
  exact bound

theorem live_in_active : liveSet G P ⊆ P ∩ activeSet G := by
  intro v hv
  refine mem_inter.mpr ⟨(mem_filter.mp hv).1,?_⟩
  rw [← root_live]
  exact liveSet_subset (subset_univ _) hv

private theorem active_load_step (h4 : G.CliqueFree 4) (hx : Live G P x)
    (inc : S ⊆ P) (all : liveSet G P ⊆ S) :
    2 * loadOn G (P.erase x) (S.erase x) + payAt G P x + 16 ≤ 2 * loadOn G P S := by
  have mem := all (mem_filter.mpr ⟨hx.mem,hx⟩)
  have paid := (pay_step hx).2.1
  have b := into_nonneg (bare G) (S.erase x) x
  have m := into_mono (markedGraph G) all x
  have erase : into (markedGraph G) (S.erase x) x = into (markedGraph G) S x := by
    simpa [into,incidence] using sum_erase_add S (incidence (markedGraph G) x) mem
  have low : 8 ≤ into (markedGraph G) (liveSet G P) x := by
    rw [into_card]
    exact_mod_cast live_degree h4 hx
  rw [load_erase G inc mem]
  unfold payAt weighted
  unfold creditAt at paid
  omega

theorem walk_active_load (h4 : G.CliqueFree 4) (cap : graphCap G C) (w : Walk G j P p a) :
    (P ∩ activeSet G).card + j = supportSize G ∧
    2 * loadOn G P (P ∩ activeSet G) + p + 16*j ≤
      2*((2*(C : Int)-8)*supportSize G - exc (J G)) := by
  induction w with
  | root =>
    rw [univ_inter]
    exact ⟨rfl,by have := initial_active_load h4 cap; omega⟩
  | @step j P p a x prev hx ih =>
    have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
    have step := active_load_step h4 hx inter_subset_left live_in_active
    have change := card_erase_add_one (live_in_active live)
    rw [show P.erase x ∩ activeSet G = (P ∩ activeSet G).erase x by
      ext v
      simp]
    constructor <;> omega

/-- With ambient labels, each bare edge occurs on both sides and
each marked edge on precisely one side. This holds on every row. -/
theorem sides_active_load (inc : S ⊆ P) {c} (t : Trim G P (markedGraph G) c) :
    (∑ x ∈ S, (graphDegree (side t false) x : Int)) +
      (∑ x ∈ S, (graphDegree (side t true) x : Int)) = loadOn G P S := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hs
  have hx := inc hs
  rw [← supported_degree (F := side t false) (P := P) (fun {_ _} e => e.2),
    ← supported_degree (F := side t true) (P := P) (fun {_ _} e => e.2)]
  unfold weighted into
  rw [two_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  by_cases hd : (markedGraph G).Adj x y
  · have hb : ¬ graphBare G x y := fun h => h.2 hd.2
    cases hc : c x y <;> simp [incidence,side,restrict,bare,hx,hy,hd,hb,hc]
  · by_cases hb : graphBare G x y <;> simp [incidence,side,restrict,bare,hx,hy,hd,hb]

/-- Supporting lines on all rows and on a designated subset. The
common shift buys at least one edge per unit of the shift after
summing the rounded half-degrees. -/
theorem mixed_side {m : Nat} {f : Nat → Nat} {g a u t v : Int}
    (inc : S ⊆ P) (sz : P.card = m) (tf : F.CliqueFree 3)
    (sub : ∀ ⦃x y⦄, F.Adj x y → x ∈ P ∧ y ∈ P)
    (cap : ∀ A : Finset (Fin n), A ⊆ P → F.IsIndepSet A → A.card ≤ C)
    (closed : ∀ d, d ≤ C → d < m →
      GeneralAllowance.ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (f d))
    (g0 : 0 ≤ g)
    (lines : ∀ d : Nat, d ≤ C → d < m →
      max (a*d+u) (t*d+v) + g*(5+((d : Int)+1)/2) ≤ (d : Int)*d + f d) :
    (m : Int)*u + 5*g*m + (v-u)*S.card -
      (a-t)*(∑ x ∈ S, (graphDegree F x : Int)) ≤
        ((m : Int)-g-2*a)*GeneralAllowance.graphEdgeCount F := by
  let d (x : Fin n) : Int := graphDegree F x
  let half (x : Fin n) := 5 + (d x+1)/2
  let bonus (x : Fin n) := g * half x + if x ∈ S then v-u-(a-t)*d x else 0
  have sumDegree : (∑ x ∈ P, d x) = 2 * GeneralAllowance.graphEdgeCount F := by
    rw [← supported_mass sub]
    exact sum_congr rfl fun x _ => (supported_degree sub x).symm
  have rounded : 5*(m : Int) + GeneralAllowance.graphEdgeCount F ≤ ∑ x ∈ P, half x := by
    have bound := sum_le_sum (s := P) (fun x _ =>
      show 10 + d x ≤ 2*half x by dsimp only [half]; omega)
    rw [sum_add_distrib,sum_const,sz,nsmul_eq_mul,sumDegree,← mul_sum] at bound
    omega
  have row (x) (_ : x ∈ P) (hd : graphDegree F x ≤ C) (hm : graphDegree F x < m) :
      a*d x+u + bonus x ≤ d x*d x + f (graphDegree F x) := by
    apply le_trans _ (lines _ hd hm)
    change _ ≤ max (a*d x+u) (t*d x+v) + g*half x
    unfold bonus
    split
    · have b := le_max_right (a*d x+u) (t*d x+v)
      linarith only [b]
    · linarith only [le_max_left (a*d x+u) (t*d x+v)]
  have main := comparison_supporting_line_with_bonus (slope := a) (intercept := u)
    sz tf sub cap closed bonus row
  have exactSum : (∑ x ∈ P, bonus x) =
      g*(∑ x ∈ P, half x)+(S.card : Int)*(v-u)-(a-t)*(∑ x ∈ S, d x) := by
    unfold bonus
    rw [sum_add_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr inc,
      sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,add_sub_assoc]
  rw [exactSum] at main
  have paid := mul_le_mul_of_nonneg_left rounded g0
  dsimp only [d] at main ⊢
  linarith only [paid,main]

/-- The active slope is lower, so an *upper* bound on the surviving
active load supplies a lower bound on both edge counts together. -/
theorem mixed_terminal {m : Nat} {f : Nat → Nat} {g a u t v : Int}
    (h4 : G.CliqueFree 4) (cap : graphCap G C) {credit : Int} (w : Walk G j P p credit)
    (good : GraphColourable (restrict (markedGraph G) P)) (sz : P.card = m)
    (closed : ∀ d, d ≤ C → d < m →
      GeneralAllowance.ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (f d))
    (g0 : 0 ≤ g) (slopes : t ≤ a) (positive : 0 ≤ (m : Int)-g-2*a)
    (lines : ∀ d : Nat, d ≤ C → d < m →
      max (a*d+u) (t*d+v) + g*(5+((d : Int)+1)/2) ≤ (d : Int)*d + f d) :
    4*((m : Int)*u + 5*g*m + (v-u)*((supportSize G : Int)-j)) -
      (a-t)*(2*((2*(C : Int)-8)*supportSize G - exc (J G))-16*j) +
      ((m : Int)-g-2*a+(a-t))*p ≤ ((m : Int)-g-2*a)*graphWidth G := by
  obtain ⟨c,ok⟩ := good
  let S := P ∩ activeSet G
  have inc : S ⊆ P := inter_subset_left
  have one (b : Bool) := mixed_side inc sz (side_triangleFree (untrimmed ok) b)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed ok) b cap) closed g0 lines
  have both := add_le_add (one false) (one true)
  obtain ⟨count,load⟩ := walk_active_load h4 cap w
  have card : (S.card : Int) = (supportSize G : Int)-j := by dsimp [S]; omega
  have eq := sides_active_load inc (untrimmed ok)
  have adj := mul_le_mul_of_nonneg_left (le_of_eq eq) (sub_nonneg.mpr slopes)
  have use := mul_le_mul_of_nonneg_left load (sub_nonneg.mpr slopes)
  have paid := mul_nonneg positive (accounting w).2.2.1
  rw [card] at both
  rw [raw_terminal_width w ok]
  dsimp only [S] at both adj
  linarith only [both,adj,use,paid]

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
