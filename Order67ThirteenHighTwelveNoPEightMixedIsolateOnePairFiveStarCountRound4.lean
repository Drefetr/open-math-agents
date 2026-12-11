import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairFiveSinglesRound4
/-! Five disjoint star fibers and five two-contact bounds force degree at most two. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_twelve_no_p_eight_mixed_five_star_count_round4
    {G : SimpleGraph (Fin 67)} {X L : Finset (Fin 67)} {F : Fin 67 → Finset (Fin 67)} {l : Fin 67}
    (hX5 : X.card = 5) (hL : L = X.biUnion F)
    (hDis : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → Disjoint (F p) (F q))
    (hBound : ∀ p ∈ X, bareContacts G (L \ F p) l ≤ 2) :
    bareContacts G L l ≤ 2 := by
  let B := L.filter (Bare G l)
  let Q : Fin 67 → Finset (Fin 67) := fun p => (F p).filter (Bare G l)
  let d : Nat := bareContacts G L l
  let m : Fin 67 → Nat := fun p => bareContacts G (F p) l
  have hFsub (p : Fin 67) (hp : p ∈ X) : F p ⊆ L := by
    intro t ht
    rw [hL]
    exact mem_biUnion.mpr ⟨ p,hp,ht⟩
  have hQdis (p : Fin 67) (hp : p ∈ X) (q : Fin 67) (hq : q ∈ X) (hpq : p ≠ q) : Disjoint (Q p) (Q q) := by
    exact (hDis p hp q hq hpq).mono (filter_subset _ _) (filter_subset _ _)
  have hBunion : B = X.biUnion Q := by
    ext t
    constructor
    · intro ht
      have htL := (mem_filter.mp ht).1
      have hlt := (mem_filter.mp ht).2
      rw [hL] at htL
      obtain ⟨ p,hp,htF⟩ := mem_biUnion.mp htL
      exact mem_biUnion.mpr ⟨ p,hp,mem_filter.mpr ⟨ htF,hlt⟩⟩
    · intro ht
      obtain ⟨ p,hp,htQ⟩ := mem_biUnion.mp ht
      exact mem_filter.mpr ⟨ hFsub p hp (mem_filter.mp htQ).1,(mem_filter.mp htQ).2⟩
  have hSum : (∑ p ∈ X, m p) = d := by
    change (∑ p ∈ X, (Q p).card) = B.card
    rw [hBunion,card_biUnion (fun p hp q hq hpq => hQdis p hp q hq hpq)]
  have hEach (p : Fin 67) (hp : p ∈ X) : d ≤ 2 + m p := by
    have hpPart := bareContacts_partition (G := G) (I := L) (H := F p) l
    rw [inter_eq_right.mpr (hFsub p hp)] at hpPart
    have hb := hBound p hp
    change bareContacts G (L \ F p) l + m p = d at hpPart
    omega
  have hSumIneq := sum_le_sum hEach
  have hh : (∑ _p ∈ X, d) ≤ ∑ p ∈ X, (2 + m p) := hSumIneq
  rw [sum_add_distrib,sum_const,sum_const] at hh
  simp only [nsmul_eq_mul,hX5] at hh
  change d ≤ 2
  omega
#print axioms rank_twelve_no_p_eight_mixed_five_star_count_round4
end Erdos151.Order67
