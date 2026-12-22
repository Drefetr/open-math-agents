import Order67ThirteenHighTwelveNoPMarked
import Order67ThirteenHighTwelveTerminalIdentity

/-! Local independent terminals with their ordinary enlargement history. -/
namespace Erdos151.Order67.LocalEndpoint

open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card)
open scoped Classical

structure Endpoint (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) where
  J : Finset (Fin 67)
  steps : ℕ
  independent : G.IsIndepSet J
  isLocal : OrdinaryLocal G J
  chain : OrdinaryEnlargementChain G I J steps

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem exists_endpoint (hI : G.IsIndepSet I) : Nonempty (Endpoint G H I) := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hI
  exact ⟨⟨J,m,hJ,hLocal,hChain⟩⟩

namespace Endpoint

variable (e : Endpoint G H I)

def width : ℕ := (e.J ∩ H).card
noncomputable def marks (_ : Endpoint G H I) : Finset (Fin 67) := H.filter fun x => spokes G H x = 8
noncomputable def markCount : ℕ := (e.J ∩ e.marks).card
noncomputable def deficit : ℕ := ∑ x ∈ e.J ∩ H, (7 - spokes G H x)
noncomputable def lowExcess : ℕ := ∑ l ∈ lows H \ e.J, (bareContacts G e.J l - 2)
noncomputable def raw : ℕ := ∑ x ∈ e.J, bareDegree G x
noncomputable def retainedLow (x : Fin 67) : ℕ := bareContacts G (e.J \ H) x
noncomputable def totalContacts (x : Fin 67) : ℕ := bareContacts G e.J x

def floor : ℕ :=
  match e.J.card with
  | 9 => 52
  | 10 => 63
  | 11 => 74
  | 12 => 84
  | _ => 0

theorem floor_cases (hn : 9 ≤ e.J.card) (hAlpha : G.indepNum = 12) :
    (e.J.card = 9 ∧ e.floor = 52) ∨ (e.J.card = 10 ∧ e.floor = 63) ∨
    (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84) := by
  have ht := e.independent.card_le_indepNum.trans_eq hAlpha
  rcases (show e.J.card = 9 ∨ e.J.card = 10 ∨ e.J.card = 11 ∨ e.J.card = 12 by omega) with h | h | h | h <;>
    simp [floor,h]

theorem floor_le (ctx : ManyHigh.Context G H) : e.floor ≤ effective G e.J := by
  by_cases h9 : e.J.card = 9
  · simpa [floor,h9] using effective_floor_at_local_nine ctx.fourFree ctx.no14 e.independent e.isLocal h9
  by_cases h10 : e.J.card = 10
  · simpa [floor,h10] using effective_floor_at_local_ten ctx.fourFree ctx.no14 e.independent e.isLocal h10
  by_cases h11 : e.J.card = 11
  · simpa [floor,h11] using effective_floor_at_local_eleven ctx.fourFree ctx.no14 e.independent e.isLocal h11
  by_cases h12 : e.J.card = 12
  · simpa [floor,h12] using effective_floor_at_local_twelve ctx.fourFree ctx.no14 e.independent e.isLocal h12
  simp [floor]

theorem size : e.J.card = I.card + e.steps := (enlargement_chain_bounds e.chain.toEnlargementChain).1

theorem high_growth : e.width + ((I ∩ H) \ e.J).card ≤ (I ∩ H).card + 2 * e.steps :=
  enlargement_chain_high_count e.chain.toEnlargementChain

theorem retains_contacts (A : Finset (Fin 67)) (hA : A ⊆ I) : A.card ≤ (A ∩ e.J).card + e.steps := by
  have hLost := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  have hBound := (card_le_card (sdiff_subset_sdiff_left e.J hA)).trans hLost
  have hPart := card_sdiff_add_card_inter A e.J
  omega

theorem bare_row_bounds {x : Fin 67} (e : Endpoint G H (bareRow G x)) :
    e.J.card = bareDegree G x + e.steps ∧
    e.width + ((bareRow G x ∩ H) \ e.J).card + spokes G H x ≤ bareDegree G x + 2 * e.steps ∧
    spokes G H x ≤ e.retainedLow x + e.steps ∧ bareDegree G x ≤ e.totalContacts x + e.steps := by
  let A := bareRow G x
  have hA : A.card = bareDegree G x := bare_row_card x
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change (A ∩ H).card + spokes G H x = bareDegree G x at hCut
  have hSize := e.size
  change e.J.card = A.card + e.steps at hSize
  have hW := e.high_growth
  change e.width + ((A ∩ H) \ e.J).card ≤ (A ∩ H).card + 2 * e.steps at hW
  have hLow := e.retains_contacts (A \ H) sdiff_subset
  have hLowSpokes : (A \ H).card = spokes G H x := by
    have hPart := card_sdiff_add_card_inter A H
    omega
  have hLowInc : ((A \ H) ∩ e.J).card ≤ e.retainedLow x := card_le_card (fun y hy => by
    obtain ⟨hyA,hyJ⟩ := mem_inter.mp hy
    obtain ⟨hyRow,hyH⟩ := mem_sdiff.mp hyA
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ,hyH⟩,(mem_filter.mp hyRow).2⟩)
  have hKeep := e.retains_contacts A Subset.rfl
  have hInc : (A ∩ e.J).card ≤ e.totalContacts x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩)
  change e.J.card = bareDegree G x + e.steps ∧
    e.width + ((A ∩ H) \ e.J).card + spokes G H x ≤ bareDegree G x + 2 * e.steps ∧
    spokes G H x ≤ e.retainedLow x + e.steps ∧ bareDegree G x ≤ e.totalContacts x + e.steps
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem raw_root_floor (ctx : ManyHigh.Context G H) {x : Fin 67} (hxH : x ∈ H) (hxJ : x ∉ e.J) :
    e.floor + (e.totalContacts x - 2) + e.lowExcess ≤ e.raw := by
  let B := lows H \ e.J
  let A := univ \ e.J
  have hxB : x ∉ B := fun hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hxH
  have hSub : insert x B ⊆ A := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G e.J y - 2) hSub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hxB] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + _ at hRaw
  have hF := e.floor_le ctx
  change e.totalContacts x - 2 + e.lowExcess ≤ (∑ y ∈ univ \ e.J, (bareContacts G e.J y - 2)) at hEx
  omega

theorem exact_balance (ctx : ManyHigh.Context G H) (hH : H.card = 13) :
    effective G e.J + (∑ l ∈ e.J \ H, bareContacts G H l) +
      (∑ l ∈ e.J \ H, (5 - bareDegree G l)) + e.lowExcess +
      (∑ y ∈ H \ e.J, (2 - e.totalContacts y)) + e.deficit =
    5 * e.J.card + 26 + e.markCount := by
  have h := TerminalIdentity.threshold_balance (H := H) (b := 5) e.independent
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
  have hEach (x : Fin 67) (hx : x ∈ e.J ∩ H) :
      bareContacts G (univ \ H) x - (5 + 2) = if spokes G H x = 8 then 1 else 0 := by
    have hCap := ctx.spokesCap x (mem_inter.mp hx).2
    change spokes G H x - 7 = _
    split <;> omega
  have hSel : (e.J ∩ H).filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
    ext x
    simp only [marks,mem_filter,mem_inter,and_assoc]
  rw [sum_congr rfl hEach,← sum_filter,hSel,sum_const,smul_eq_mul,mul_one,hH] at h
  change effective G e.J + (∑ l ∈ e.J \ H, bareContacts G H l) +
    ((∑ l ∈ e.J \ H, (5 - bareDegree G l)) + e.lowExcess + (∑ y ∈ H \ e.J, (2 - e.totalContacts y))) +
    e.deficit = 5 * e.J.card + 26 + e.markCount at h
  omega

#print axioms exists_endpoint
#print axioms bare_row_bounds
#print axioms raw_root_floor
#print axioms exact_balance

end Endpoint
end Erdos151.Order67.LocalEndpoint
