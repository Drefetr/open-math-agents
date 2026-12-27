import TenIncidence

/-! A ten with four light neighbours cannot be lost under the
    93-edge budget. Keeping it at every position also gives a
    contradiction by counting edges from light to heavy positions. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {x v : Fin n}

theorem ten_retained (k : Q.CliqueFree 4) (m : Minimal Q) (d : Q.degree x = 10)
    (small : Q.edgeFinset.card ≤ 93) (many : 4 ≤ (lights Q (Q.neighborFinset x)).card)
    (r : Response Q x v) : x ∈ sites r.residual := by
  by_contra gone
  obtain ⟨Z,sub,four⟩ := exists_subset_card_eq many
  have inside : Z ⊆ Q.neighborFinset x := sub.trans (filter_subset _ _)
  have cost := bill_of_missing k m r.sub r.sixty inside ((r.no_light gone).mono_left sub) gone
  have bound := Order27.link_bound k inside
  rw [four] at bound
  norm_num at bound
  rw [lossBill,card_neighborFinset_eq_degree,d,four] at cost
  omega

theorem ten_three_lights (k : Q.CliqueFree 4) (m : Minimal Q) (ok : Responds Q x)
    (d : Q.degree x = 10) (small : Q.edgeFinset.card ≤ 93) :
    (lights Q (Q.neighborFinset x)).card ≤ 3 := by
  let H := Q.neighborFinset x
  let L := lights Q H
  have size : H.card = 10 := (card_neighborFinset_eq_degree ..).trans d
  have sub : L ⊆ H := filter_subset _ _
  by_contra! many
  have keep (v) (hv : v ∈ H) : Nonempty (Kept Q H v) := by
    obtain ⟨r⟩ := ok v hv
    exact r.kept (ten_retained k m d small many r)
  have lower (y) (hy : y ∈ L) : 2 ≤ into Q (H \ L) y := by
    have zero : degIn Q L y = 0 := ten_light (two_link m x) size keep hy
    have two : 2 ≤ degIn Q H y := two_link m x y (sub hy)
    have := deg_split Q sub y
    rw [valence]
    omega
  have upper (y) (hy : y ∈ H \ L) : into Q L y ≤ 1 := by
    obtain ⟨r⟩ := keep y (mem_sdiff.mp hy).1
    have := r.space
    have lim : degIn Q L y + 1 ≤ r.gone.card := r.light_bound
    rw [valence]
    omega
  have b := (sum_le_sum lower).trans ((cross_comm Q L (H \ L)).trans_le (sum_le_sum upper))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  have := card_sdiff_add_card_eq_card sub
  change 3 < L.card at many
  omega

#print axioms ten_retained
#print axioms ten_three_lights
end
end Erdos151.Adaptive.Intrinsic
