import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-!
A second terminal K selecting root u of the first terminal has to pay for
its pure high set. Missed highs cost at most one. The actual overlap on R
and actual excess on D are retained. This lemma uses no mark count.
-/
namespace Erdos151.Order67.DiscardedSpokes
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem mutual_capacity
    {G : SimpleGraph (Fin 67)} {H K R : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hR : R ⊆ (lows H).filter (Bare G u))
    (hK : G.IsIndepSet K) (huK : u ∈ K) :
    let C := (lows H).filter (Bare G u)
    let D := C \ R
    ((K ∩ H).filter (PureAt G)).card ≤
      2 + D.card + (∑ l ∈ R, (bareContacts G H l - 1)) +
        (∑ l ∈ D, (bareContacts G K l - 2)) := by
  intro C D
  let P := (K ∩ H).filter (PureAt G)
  let Y := P.erase u
  let M := H.filter (fun x => ∀ l ∈ C, ¬ G.Adj x l)
  have hClique : G.IsClique (M : Set (Fin 67)) :=
    rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP huH hu8
  have hKH (v : Fin 67) (hv : v ∈ Y) : v ∈ K ∩ H :=
    (mem_filter.mp (mem_of_mem_erase hv)).1
  have hMiss : (Y ∩ M).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    by_contra hne
    exact hK (mem_inter.mp (hKH v (mem_inter.mp hv).1)).1
      (mem_inter.mp (hKH w (mem_inter.mp hw).1)).1 hne
      (hClique (mem_inter.mp hv).2 (mem_inter.mp hw).2 hne)
  have hPay (v : Fin 67) (hv : v ∈ Y \ M) : 1 ≤ bareContacts G C v := by
    obtain ⟨hvY,hvM⟩ := mem_sdiff.mp hv
    have hvPure := (mem_filter.mp (mem_of_mem_erase hvY)).2
    have hSome : ∃ l ∈ C, G.Adj v l := by
      by_contra hn
      exact hvM (mem_filter.mpr ⟨(mem_inter.mp (hKH v hvY)).2,fun l hl h => hn ⟨l,hl,h⟩⟩)
    obtain ⟨l,hl,hvl⟩ := hSome
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hvPure l hvl⟩⟩
  have hNeed := sum_le_sum hPay
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hNeed
  have hR' : R ⊆ C := hR
  have hPart : (∑ l ∈ D, bareContacts G (Y \ M) l) +
      (∑ l ∈ R, bareContacts G (Y \ M) l) = ∑ l ∈ C, bareContacts G (Y \ M) l :=
    sum_sdiff hR'
  have hPayAt {A : Finset (Fin 67)} (hu : u ∈ A) (hY : Y ⊆ A)
      (l : Fin 67) (hl : l ∈ C) : bareContacts G (Y \ M) l + 1 ≤ bareContacts G A l := by
    have he := flipBare (mem_filter.mp hl).2
    have hSub : insert u ((Y \ M).filter (Bare G l)) ⊆ A.filter (Bare G l) :=
      insert_subset (mem_filter.mpr ⟨hu,he⟩) (filter_subset_filter _ ((show Y \ M ⊆ Y from sdiff_subset).trans hY))
    have hn : u ∉ (Y \ M).filter (Bare G l) := fun h =>
      (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
    have hh := card_le_card hSub
    rw [card_insert_of_notMem hn] at hh
    exact hh
  have hLeft (l : Fin 67) (hl : l ∈ D) :
      bareContacts G (Y \ M) l ≤ 1 + (bareContacts G K l - 2) := by
    have h := hPayAt huK (fun v hv => (mem_inter.mp (hKH v hv)).1) l (mem_sdiff.mp hl).1
    omega
  have hRight (l : Fin 67) (hl : l ∈ R) :
      bareContacts G (Y \ M) l ≤ bareContacts G H l - 1 := by
    have h := hPayAt huH (fun v hv => (mem_inter.mp (hKH v hv)).2) l (hR' hl)
    omega
  have hl := sum_le_sum hLeft
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hl
  have hr := sum_le_sum hRight
  have hSizes := card_sdiff_add_card_inter Y M
  have hY : P.card ≤ Y.card + 1 := by
    dsimp only [Y]
    by_cases h : u ∈ P
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  change P.card ≤ _
  omega

/-- Counts m <= 5. The first two inequalities for each terminal are the
marked shortage budget and exclusion of its own root. -/
theorem small_mark_cycle {m k j δ ε : ℕ} (hm : m ≤ 5)
    (hk : k+1 ≤ m) (hj : j+1 ≤ m)
    (hK : m+2+δ ≤ 2*k) (hJ : m+2+ε ≤ 2*j)
    (forward : k+1 = m → 5+δ ≤ k+ε)
    (reverse : j+1 = m → 5+ε ≤ j+δ) : False := by
  have ha := forward (by omega)
  have hb := reverse (by omega)
  omega

#print axioms mutual_capacity
#print axioms small_mark_cycle
end Erdos151.Order67.DiscardedSpokes
