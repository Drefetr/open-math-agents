import DownContact174

/-! Charge the vertices that cannot reach all inactive vertices by
direct contacts and paths whose first step is bare. Choose them
simultaneously and bound the remaining two-step paths once. -/
namespace Erdos151.Cap21.Nested.Contact
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section


structure Axis where
  band : ℕ
  inside : ℕ
  outside : ℕ

variable (a : Axis)

def holes (d : ℕ) := min a.band ((3+(21-d)).choose 3 - 1)

def tail (x : CutRow) := 2 * (x.h+x.r - if x.live then a.inside else a.outside)

def links (x : CutRow) := 2*(x.h+x.r) + x.a*(2*a.inside) + x.h*(2*a.outside)

def supply (x : CutRow) : ℕ :=
  x.r*x.q + (if x.live then 0 else 2*holes a x.d) + x.a*tail a x

def gain (x : CutRow) : ℤ :=
  (supply a x : ℤ) - if x.live then ((2*(173-a.band)-links a x : ℕ) : ℤ) else 0

variable {n : ℕ} {G : SimpleGraph (Fin n)} {Y : Finset (Fin n)}
private theorem demand (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (inc : Y ⊆ activeSet G) {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    2*Y.card ≤ 2*degTo G Y v + (∑ x ∈ Y, budget G v x) + 2*holes a (G.degree v) + 2*(supportSize G-a.band) := by
  have h := first_contacts h4 Y v
  have b := unhit_bound_of h4 cap v
  have room := contact_room G Y v
  rw [if_neg (fun e => mem_compl.mp hv (inc e))] at room
  have le : clippedTo G Y v ≤ ∑ x ∈ Y, budget G v x := by
    rw [← sum_clipped]
    exact sum_le_sum (fun _ _ => clipped_le ..)
  have sz : Y.card ≤ supportSize G := card_le_card inc
  unfold holes
  omega


theorem short (x : Fin n) :
    2*degTo G (activeSet G)ᶜ x +
    (∑ z ∈ univ.filter ((bare G).Adj x), 2*degTo G (activeSet G)ᶜ z) ≤
    links a (cutRow G x) + ∑ z ∈ univ.filter ((bare G).Adj x), tail a (cutRow G z) := by
  let f := fun z => 2*degTo G (activeSet G)ᶜ z
  let W := (univ : Finset (Fin n)).filter ((bare G).Adj x)
  have bound : ∑ z ∈ W, f z ≤
      ∑ z ∈ W, ((if z ∈ activeSet G then 2*a.inside else 2*a.outside) + tail a (cutRow G z)) := by
    apply sum_le_sum
    intro z _
    have eq : degTo G (activeSet G)ᶜ z = (cutRow G z).h + (cutRow G z).r := by
      rw [degTo_partition,row_h,row_r]; rfl
    simp only [f,eq,tail,row_live179,root_live]
    split <;> omega
  rw [sum_add_distrib] at bound
  have inside : (W.filter (· ∈ activeSet G)).card = (cutRow G x).a := by
    change _ = ((activeSet G).filter (Bare G x)).card
    congr 1
    ext z
    simp only [W,mem_filter,mem_univ,true_and]
    exact and_comm
  have outside : (W.filter (fun z => z ∉ activeSet G)).card = (cutRow G x).h := by
    rw [row_h]
    unfold degTo
    congr 1
    ext z
    simp [W,and_comm]
  rw [← sum_filter_add_sum_filter_not W (· ∈ activeSet G) (fun z =>
    if z ∈ activeSet G then 2*a.inside else 2*a.outside),sum_congr rfl (fun z hz => if_pos (mem_filter.mp hz).2),
      sum_congr (s₁:=W.filter (fun z => z ∉ activeSet G)) rfl
        (fun z hz => if_neg (mem_filter.mp hz).2),sum_const,sum_const,inside,outside,
      smul_eq_mul,smul_eq_mul] at bound
  have eq : degTo G (activeSet G)ᶜ x = (cutRow G x).h + (cutRow G x).r := by
    rw [degTo_partition,row_h,row_r]; rfl
  change 2*degTo G (activeSet G)ᶜ x + (∑ z ∈ W, f z) ≤ _
  unfold links
  dsimp only [W] at *
  omega


theorem overage (inc : Y ⊆ activeSet G) :
    (∑ x ∈ Y, ∑ z ∈ univ.filter ((bare G).Adj x), tail a (cutRow G z)) ≤
    ∑ z, (cutRow G z).a * tail a (cutRow G z) := by
  simp only [sum_filter]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro z _
  have same : (∑ x ∈ Y, if (bare G).Adj x z then tail a (cutRow G z) else 0) =
      ∑ _x ∈ Y.filter ((bare G).Adj z), tail a (cutRow G z) := by
    rw [sum_filter]
    exact sum_congr rfl (fun x _ => by simp only [(bare G).adj_comm x z])
  rw [same,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ inc))

theorem contacts (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (inc : Y ⊆ activeSet G) :
    2*Y.card*(n-supportSize G) ≤ (∑ z, supply a (cutRow G z)) + (∑ x ∈ Y, links a (cutRow G x)) + (n-supportSize G)*(2*(supportSize G-a.band)) := by
  let I := (activeSet G)ᶜ
  have low := sum_le_sum (s:=I) (fun y hy => demand a h4 cap inc hy)
  have up := sum_le_sum (s:=Y) (fun x hx => short a (G:=G) x)
  have flow : (∑ z, degTo (markedGraph G) I z * degTo (markedGraph G) Y z) ≤
      ∑ z, (cutRow G z).r * (cutRow G z).q := by
    apply sum_le_sum
    intro z _
    rw [row_r]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ inc))
  have eq : (∑ z, supply a (cutRow G z)) =
      (∑ z, (cutRow G z).r * (cutRow G z).q) + ∑ y ∈ I, 2*holes a (G.degree y) + ∑ z, (cutRow G z).a * tail a (cutRow G z) := by
    unfold supply
    rw [sum_add_distrib,sum_add_distrib]
    congr 2
    simp only [row_degree,show ∀ y, (cutRow G y).live = true ↔ active G y from fun _ => decide_eq_true_iff]
    rw [sum_ite]
    simp [show univ.filter (fun x => ¬ active G x) = I by ext; simp [I]]
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,cut_symm,
    budget_total,sum_add_distrib] at low
  rw [sum_add_distrib,← mul_sum,degTo_sum, sum_add_distrib] at up
  have fee := overage a inc
  have c : I.card = n - supportSize G := by rw [show I = (activeSet G)ᶜ from rfl, card_compl, Fintype.card_fin]; rfl
  rw [sum_const,smul_eq_mul,c,mul_comm _ (2*Y.card)] at low
  have bareEq : (∑ z, 2*degTo G I z * bareInto G Y z) =
      ∑ z, degTo (bare G) Y z * (2*degTo G I z) :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [bareEq] at low
  rw [eq]
  dsimp only [I] at *
  omega


theorem deficit_bound {G : SimpleGraph (Fin 173)} (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    -(346 * ((supportSize G - a.band : ℕ) : ℤ)) ≤ ∑ z, gain a (cutRow G z) := by
  let A := activeSet G
  let Y := A.filter (fun x => links a (cutRow G x) < (2*(173-a.band)))
  have sub : Y ⊆ activeSet G := filter_subset ..
  have sz : Y.card ≤ supportSize G := card_le_card sub
  have sn : supportSize G ≤ 173 := by
    change (activeSet G).card ≤ 173
    simpa only [Fintype.card_fin] using card_le_univ (activeSet G)
  have low := contacts a h4 cap sub
  have bound : (2*(173-a.band))*Y.card ≤ (∑ z, supply a (cutRow G z)) + (∑ x ∈ Y, links a (cutRow G x)) +
      346 * (supportSize G - a.band) := by
    have h := Nat.mul_le_mul_left (2*Y.card)
      (show (173-a.band) ≤ 173 - supportSize G + (supportSize G - a.band) by omega)
    have p := Nat.mul_le_mul_right (2*(supportSize G - a.band))
      (show 173 - supportSize G + Y.card ≤ 173 by omega)
    nlinarith only [h,p,low]
  have eq : (∑ z, gain a (cutRow G z)) = (∑ z, (supply a (cutRow G z) : ℤ)) -
      (∑ z ∈ Y, (((2*(173-a.band):ℕ):ℤ)-(links a (cutRow G z) : ℤ))) := by
    rw [← univ_inter Y,← sum_ite_mem]
    unfold gain
    rw [sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    simp only [Y,A,mem_filter,row_live179,root_live]
    by_cases hz : z ∈ activeSet G
    · simp only [hz,if_true,true_and]
      split <;> omega
    · simp [hz]
  rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum]
  have h := (Nat.cast_le (α:=ℤ)).mpr bound
  push_cast at h ⊢
  linarith only [h]

#print axioms contacts
#print axioms deficit_bound

end
end Erdos151.Cap21.Nested.Contact
