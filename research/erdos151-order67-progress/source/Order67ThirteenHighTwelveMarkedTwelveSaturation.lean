import Order67ThirteenHighTwelveMarkedEndpointTwelve
import Order67ThirteenHighTwelveLowPureCapacity

/-! Saturation and retained-low accounting for marked order-twelve endpoints. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_twelve_saturation
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : e.marks.card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) :
    let L := e.J \ H
    let E := ∑ l ∈ L, (bareContacts G H l - 1)
    e.J.card = 12 ∧ e.width = 7 ∧ e.markCount + 1 = e.marks.card ∧
      L.card = 5 ∧ (∀ l ∈ L, Bare G u l) ∧ e.lowExcess = 0 ∧ E + e.deficit ≤ 1 := by
  intro L E
  obtain ⟨hm4,hn12,hw7,hk,hr88,hd⟩ :=
    gen03_marked_endpoint_twelve e ctx hH hAlpha hP hm hGrade huH hu9 hu8 huJ
  have hL5 : L.card = 5 := by
    have hh := card_sdiff_add_card_inter e.J H
    change L.card + e.width = e.J.card at hh
    omega
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  rw [hu9] at hSize
  rw [hu8] at hRet
  have hR5 : e.retainedLow u = 5 := by
    have hh := card_filter_le L (Bare G u)
    change e.retainedLow u ≤ L.card at hh
    omega
  have hAllLow (l : Fin 67) (hl : l ∈ L) : Bare G u l := by
    have he : L.filter (Bare G u) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
      change L.card ≤ e.retainedLow u
      omega)
    exact (mem_filter.mp (he.symm ▸ hl)).2
  have hEach (l : Fin 67) (hl : l ∈ L) : 1 ≤ bareContacts G H l := by
    have h := hAllLow l hl
    have hSymm : Bare G l u := ⟨h.1.symm,fun ⟨x,hux,hlx⟩ => h.2 ⟨x,hlx,hux⟩⟩
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨huH,hSymm⟩⟩
  have hSum : (∑ l ∈ L, bareContacts G H l) = L.card + E := by
    have hh : (∑ l ∈ L, (1 + (bareContacts G H l - 1))) = ∑ l ∈ L, bareContacts G H l := by
      apply sum_congr rfl
      intro l hl
      have := hEach l hl
      omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hh
    exact hh.symm
  have hBalance := e.exact_balance ctx hH
  change effective G e.J + (∑ l ∈ L, bareContacts G H l) + _ + e.lowExcess + _ + e.deficit =
    5 * e.J.card + 26 + e.markCount at hBalance
  rw [hSum,hL5,hn12] at hBalance
  have hFloor := e.floor_le ctx
  have hFloor84 : 84 ≤ effective G e.J := by simpa [Endpoint.floor,hn12] using hFloor
  have hSlack : E + e.deficit + e.lowExcess ≤ 1 := by omega
  let S := e.J ∩ H
  have hHigh : (∑ x ∈ S, bareDegree G x) ≤ 9 * S.card + e.deficit := by
    have hh := sum_le_sum (s := S) (fun x hx => hGrade x (mem_inter.mp hx).2)
    simpa [sum_add_distrib,Endpoint.deficit,Nat.mul_comm] using hh
  have hLow : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    have hh := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    simpa [Nat.mul_comm] using hh
  have hRawPart := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawPart
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRawPart
  have hRawUpper : e.raw ≤ 88 + e.deficit := by
    have hS : S.card = 7 := hw7
    omega
  have hRootFloor := e.raw_root_floor ctx huH huJ
  have hRootLower : 88 + e.lowExcess ≤ e.raw := by
    simp only [Endpoint.floor,hn12,hu9] at hRootFloor hContact
    omega
  have hZero : e.lowExcess = 0 := by omega
  exact ⟨hn12,hw7,hk,hL5,hAllLow,hZero,by omega⟩

#print axioms gen03_marked_twelve_saturation
end Erdos151.Order67.LocalEndpoint
