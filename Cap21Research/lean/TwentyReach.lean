import HostPrice21

/-! Restrict the first-contact count to a chosen twenty-set. At a bare
intermediate vertex there are at most twenty outgoing edges to inactive
vertices, or twelve if that intermediate vertex is active. -/
namespace Erdos151.Cap21.Reach
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

def holes (d : ℕ) := min 20 ((3+(21-d)).choose 3 - 1)
def supply (x : CutRow) : ℕ := x.r*x.q + if x.live then 0 else 2*holes x.d
def links (x : CutRow) : ℕ := 2*(21*x.h+12*x.a+x.r)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {Y : Finset (Fin n)}
private theorem demand (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (inc : Y ⊆ activeSet G) (size : Y.card = 20) {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    40 ≤ 2*degTo G Y v + (∑ x ∈ Y, budget G v x) + 2*holes (G.degree v) := by
  have h := first_contacts h4 Y v
  have b := unhit_bound_of h4 cap v
  have room := contact_room G Y v
  rw [if_neg (fun e => mem_compl.mp hv (inc e)),size] at room
  have le : clippedTo G Y v ≤ ∑ x ∈ Y, budget G v x := by
    rw [← sum_clipped]
    exact sum_le_sum (fun _ _ => clipped_le ..)
  unfold holes
  omega

private theorem short (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    {x : Fin n} (hx : x ∈ activeSet G) :
    2*degTo G (activeSet G)ᶜ x +
    (∑ z ∈ univ.filter ((bare G).Adj x), 2*degTo G (activeSet G)ᶜ z) ≤ links (cutRow G x) := by
  let f := fun z => 2*degTo G (activeSet G)ᶜ z
  let W := (univ : Finset (Fin n)).filter ((bare G).Adj x)
  have bound : ∑ z ∈ W, f z ≤ ∑ z ∈ W, (if z ∈ activeSet G then 24 else 40) := by
    apply sum_le_sum
    intro z hz
    have e : Bare G z x := bare_flip (mem_filter.mp hz).2
    have one : 1 ≤ bareInto G (activeSet G) z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    have total := degTo_compl G (activeSet G) z
    rw [degTo_partition G (activeSet G),degTo_univ] at total
    have top := degree_cap h4 cap z
    dsimp [f]
    split
    · rename_i hit
      have row := (validRow179 h4 cap z).2.2.2.2
        ((row_live179 G z).mpr (by rwa [root_live]))
      change 8 ≤ degTo (markedGraph G) (activeSet G) z at row
      omega
    · omega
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
    if z ∈ activeSet G then 24 else 40),sum_congr rfl (fun z hz => if_pos (mem_filter.mp hz).2),
      sum_congr (s₁:=W.filter (fun z => z ∉ activeSet G)) rfl
        (fun z hz => if_neg (mem_filter.mp hz).2),sum_const,sum_const,inside,outside,
      smul_eq_mul,smul_eq_mul] at bound
  have eq : degTo G (activeSet G)ᶜ x = (cutRow G x).h + (cutRow G x).r := by
    rw [degTo_partition,row_h,row_r]; rfl
  change 2*degTo G (activeSet G)ᶜ x + (∑ z ∈ W, f z) ≤ _
  unfold links
  omega

theorem twenty (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (inc : Y ⊆ activeSet G) (size : Y.card = 20) :
    40*(n-supportSize G) ≤ (∑ z, supply (cutRow G z)) + ∑ x ∈ Y, links (cutRow G x) := by
  let I := (activeSet G)ᶜ
  have low := sum_le_sum (s:=I) (fun y hy => demand h4 cap inc size hy)
  have up := sum_le_sum (s:=Y) (fun x hx => short h4 cap (inc hx))
  have flow : (∑ z, degTo (markedGraph G) I z * degTo (markedGraph G) Y z) ≤
      ∑ z, (cutRow G z).r * (cutRow G z).q := by
    apply sum_le_sum
    intro z _
    rw [row_r]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ inc))
  have eq : (∑ z, supply (cutRow G z)) =
      (∑ z, (cutRow G z).r * (cutRow G z).q) + ∑ y ∈ I, 2*holes (G.degree y) := by
    unfold supply
    rw [sum_add_distrib]
    congr 1
    simp only [row_degree,show ∀ y, (cutRow G y).live = true ↔ active G y from fun _ => decide_eq_true_iff]
    rw [sum_ite]
    simp [show univ.filter (fun x => ¬ active G x) = I by ext; simp [I]]
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,cut_symm,
    budget_total,sum_add_distrib] at low
  rw [sum_add_distrib,← mul_sum,degTo_sum] at up
  have c : I.card = n - supportSize G := by rw [show I = (activeSet G)ᶜ from rfl, card_compl, Fintype.card_fin]; rfl
  rw [c] at low
  have bareEq : (∑ z, 2*degTo G I z * bareInto G Y z) =
      ∑ z, degTo (bare G) Y z * (2*degTo G I z) :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [bareEq] at low
  rw [eq]
  dsimp only [I] at *
  omega

#print axioms twenty
end
end Erdos151.Cap21.Reach
