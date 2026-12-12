import Order67ThirteenHighTwelveAfterIsolationLowCapacity

/-! Actual private-low fibers cannot supply the two-mark 58-contact support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

noncomputable def privateHighLows (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (p : Fin 67) : Finset (Fin 67) :=
  (lows H).filter fun l => H.filter (Bare G l) = {p}

theorem private_high_lows_disjoint {p q : Fin 67} (hpq : p ≠ q) :
    Disjoint (privateHighLows G H p) (privateHighLows G H q) := by
  apply Finset.disjoint_left.mpr
  intro l hp hq
  have he := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
  exact hpq (singleton_inj.mp he)

theorem two_mark_private_low_pool_impossible
    (e : Endpoint G H I) (hH : H.card = 13) (hEx : e.lowExcess = 0)
    {P Q : Finset (Fin 67)} (hP : Disjoint P (e.J ∩ H)) (hQ : Q ⊆ e.J ∩ H)
    (hPQ : Disjoint P Q)
    (hPcount : 20 ≤ ∑ p ∈ P, (privateHighLows G H p).card)
    (hQcount : 12 ≤ ∑ q ∈ Q, (privateHighLows G H q).card)
    (hSpokes : 58 ≤ ∑ x ∈ e.J ∩ H, spokes G H x) : False := by
  let D := P.biUnion (privateHighLows G H)
  let F := Q.biUnion (privateHighLows G H)
  have hFib (a : Fin 67) (_ : a ∈ P) (b : Fin 67) (_ : b ∈ P) (hab : a ≠ b) :
      Disjoint (privateHighLows G H a) (privateHighLows G H b) := private_high_lows_disjoint hab
  have hFibQ (a : Fin 67) (_ : a ∈ Q) (b : Fin 67) (_ : b ∈ Q) (hab : a ≠ b) :
      Disjoint (privateHighLows G H a) (privateHighLows G H b) := private_high_lows_disjoint hab
  have hDcard : D.card = ∑ p ∈ P, (privateHighLows G H p).card := card_biUnion hFib
  have hFcard : F.card = ∑ q ∈ Q, (privateHighLows G H q).card := card_biUnion hFibQ
  have hD : D ⊆ lows H := by
    intro l hl
    obtain ⟨p,_,hlp⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hlp).1
  have hF : F ⊆ lows H := by
    intro l hl
    obtain ⟨q,_,hlq⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hlq).1
  have hDis : Disjoint D F := Finset.disjoint_left.mpr fun l hlD hlF => by
    obtain ⟨p,hp,hlp⟩ := mem_biUnion.mp hlD
    obtain ⟨q,hq,hlq⟩ := mem_biUnion.mp hlF
    have hpq : p ≠ q := fun he => (Finset.disjoint_left.mp hPQ) hp (he.symm ▸ hq)
    exact (Finset.disjoint_left.mp (private_high_lows_disjoint hpq)) hlp hlq
  have hAbsent (l : Fin 67) (hl : l ∈ D) : bareContacts G (e.J ∩ H) l = 0 := by
    obtain ⟨p,hp,hlp⟩ := mem_biUnion.mp hl
    have hRow := (mem_filter.mp hlp).2
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨haS,hla⟩ := mem_filter.mp ha
    have haRow : a ∈ H.filter (Bare G l) := mem_filter.mpr ⟨(mem_inter.mp haS).2,hla⟩
    rw [hRow] at haRow
    have he := mem_singleton.mp haRow
    exact (Finset.disjoint_left.mp hP) hp (he ▸ haS)
  have hSingle (l : Fin 67) (hl : l ∈ F) : bareContacts G (e.J ∩ H) l ≤ 1 := by
    obtain ⟨q,hq,hlq⟩ := mem_biUnion.mp hl
    have hRow := (mem_filter.mp hlq).2
    have hSub : (e.J ∩ H).filter (Bare G l) ⊆ {q} := by
      intro a ha
      obtain ⟨haS,hla⟩ := mem_filter.mp ha
      have haRow : a ∈ H.filter (Bare G l) := mem_filter.mpr ⟨(mem_inter.mp haS).2,hla⟩
      simpa [hRow] using haRow
    have hh := card_le_card hSub
    change bareContacts G (e.J ∩ H) l ≤ ({q} : Finset (Fin 67)).card at hh
    simpa using hh
  have hBudget := e.low_capacity_with_private_sets hH hEx hD hF hDis hAbsent hSingle
  omega

#print axioms private_high_lows_disjoint
#print axioms two_mark_private_low_pool_impossible
end Erdos151.Order67.AfterIsolation
