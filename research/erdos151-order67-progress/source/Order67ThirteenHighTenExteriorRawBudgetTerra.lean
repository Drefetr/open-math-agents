import Order67ThirteenHighTenEightExcessProbe

/-! The original endpoint raw budget charged to the eight omitted high row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_terminal_raw_charged {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {x y : Fin 67} (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (hSize : e.J.card = 10) (hWidth : e.width = 4)
    (hxJ : x ∈ e.J) (hy : y ∈ H.filter (Bare G x))
    (hRetain : bareDegree G y ≤ bareContacts G e.J y + 1)
    (m j : ℕ)
    (hHighRaw : (∑ z ∈ e.J ∩ H, bareDegree G z) ≤ 34 + 2*m+j) :
    20 + bareDegree G y +
      (∑ q ∈ (H.filter (Bare G x)).erase y, (bareContacts G e.J q - 2)) ≤
      24 + 2*m+j := by
  let P := H.filter (Bare G x)
  have hOmit (q : Fin 67) (hq : q ∈ P) : q ∉ e.J := by
    intro hqJ
    have hb := (mem_filter.mp hq).2
    exact e.independent hxJ hqJ hb.1.ne hb.1
  have hAll : ∀ q ∈ P, q ∉ e.J := hOmit
  have hCost := AfterIsolation.endpoint_raw_omitted_set_floor ctx e hAll
  have hFloor : e.floor = 63 := by simp [Endpoint.floor,hSize]
  have hSum : (∑ q ∈ P, (bareContacts G e.J q - 2)) =
      (bareContacts G e.J y - 2) +
        ∑ q ∈ P.erase y, (bareContacts G e.J q - 2) := by
    have hyP : y ∈ P := hy
    have hSplit := sum_erase_add P (fun q => bareContacts G e.J q - 2) hyP
    omega
  rw [hFloor,hSum] at hCost
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ e.J∩H, bareDegree G z at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J ∩ H).card=4 at hWidth
  change 20 + bareDegree G y +
      (∑ q ∈ P.erase y, (bareContacts G e.J q - 2)) ≤ 24 + 2*m+j
  omega

#print axioms eight_terminal_raw_charged
end Erdos151.Order67.RankTenJoint
