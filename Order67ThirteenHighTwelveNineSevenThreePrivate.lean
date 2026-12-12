import Order67ThirteenHighTwelveTwoMarkPrivateLowPool
import Order67ThirteenHighTwelveLocalEndpointBudget

/-! A tight eleven-vertex (9,7) probe containing a (10,6) high has three private lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem nine_seven_eleven_one_mark_three_private_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {a x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G a))
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hx : x ∈ e.J ∩ H) (hx6 : spokes G H x = 6)
    (hSize : e.J.card = 11) (hWidth : e.width = 6) (hk : e.markCount = 1) :
    3 ≤ (privateHighLows G H a).card := by
  let L := e.J \ H
  let E := ∑ l ∈ L, (bareContacts G H l - 1)
  have hL5 : L.card = 5 := by
    have hh := card_sdiff_add_card_inter e.J H
    change L.card + e.width = e.J.card at hh
    omega
  obtain ⟨hSteps,_,hRet,_⟩ := e.bare_row_bounds
  rw [ha9,hSize] at hSteps
  rw [ha7] at hRet
  have hR5 : e.retainedLow a = 5 := by
    have hh := card_filter_le L (Bare G a)
    change e.retainedLow a ≤ L.card at hh
    omega
  have hAll (l : Fin 67) (hl : l ∈ L) : Bare G a l := by
    have he : L.filter (Bare G a) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
      change L.card ≤ e.retainedLow a
      omega)
    exact (mem_filter.mp (he.symm ▸ hl)).2
  have hRowPos (l : Fin 67) (hl : l ∈ L) : 1 ≤ bareContacts G H l := by
    have hal := hAll l hl
    have hla : Bare G l a := ⟨hal.1.symm,fun ⟨t,hat,hlt⟩ => hal.2 ⟨t,hlt,hat⟩⟩
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨haH,hla⟩⟩
  have hSum : (∑ l ∈ L, bareContacts G H l) = L.card + E := by
    have hh : (∑ l ∈ L, (1 + (bareContacts G H l - 1))) = ∑ l ∈ L, bareContacts G H l := by
      apply sum_congr rfl
      intro l hl
      have := hRowPos l hl
      omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hh
    exact hh.symm
  have hXdef := single_le_sum (s := e.J ∩ H) (f := fun y => 7 - spokes G H y)
    (fun _ _ => Nat.zero_le _) hx
  change 7 - spokes G H x ≤ e.deficit at hXdef
  have hDef : 1 ≤ e.deficit := by omega
  have hBalance := e.exact_balance ctx hH
  change effective G e.J + (∑ l ∈ L, bareContacts G H l) + _ + e.lowExcess + _ + e.deficit =
    5 * e.J.card + 26 + e.markCount at hBalance
  rw [hSum,hL5,hSize,hk] at hBalance
  have hFloor := e.floor_le ctx
  have hFloor74 : 74 ≤ effective G e.J := by simpa [LocalEndpoint.Endpoint.floor,hSize] using hFloor
  have hE : E ≤ 2 := by omega
  let F := L.filter fun l => H.filter (Bare G l) = {a}
  let B := L.filter fun l => H.filter (Bare G l) ≠ {a}
  have hEach (l : Fin 67) (hl : l ∈ L) :
      (if l ∈ B then 1 else 0) ≤ bareContacts G H l - 1 := by
    by_cases hlB : l ∈ B
    · have hNe := (mem_filter.mp hlB).2
      have hpos := hRowPos l hl
      have hCardNe : bareContacts G H l ≠ 1 := by
        intro h1
        obtain ⟨q,hq⟩ := card_eq_one.mp h1
        have hal := hAll l hl
        have hla : Bare G l a := ⟨hal.1.symm,fun ⟨t,hat,hlt⟩ => hal.2 ⟨t,hlt,hat⟩⟩
        have ha : a ∈ H.filter (Bare G l) := mem_filter.mpr ⟨haH,hla⟩
        have he : a = q := by simpa [hq] using ha
        exact hNe (by simpa [he] using hq)
      simp only [hlB,if_true]
      omega
    · simp [hlB]
  have hBad := sum_le_sum hEach
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hBad
  have hBF : L.filter (fun l => l ∈ B) = B := by ext l; simp [B]
  rw [hBF] at hBad
  change B.card ≤ E at hBad
  have hPart : F.card + B.card = L.card := card_filter_add_card_filter_not (s := L) (p := fun l => H.filter (Bare G l) = {a})
  have hFsub : F ⊆ privateHighLows G H a := by
    intro l hl
    obtain ⟨hlL,hRow⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hlL).2⟩,hRow⟩
  have hh := card_le_card hFsub
  omega

#print axioms nine_seven_eleven_one_mark_three_private_lows
end Erdos151.Order67.AfterIsolation
