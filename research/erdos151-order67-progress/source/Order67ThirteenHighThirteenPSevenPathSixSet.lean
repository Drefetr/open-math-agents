import Order67ThirteenHighThirteenPSevenPathTerminal

/-!
# The unique independent six-set inside `P`

For the path `a-v-b` plus four isolates, the only independent six-element
subset of `P` is `P \ {v}`: the two endpoints together with all four isolates.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
variable {a b v : Fin 67}

open Classical in
/-- Every independent six-set inside `P` is the whole of `P` except the centre
`v`. -/
theorem path_independent_six_P_eq
    (C : PathThreeConfig G H a b v)
    (hp7 : (eightTenHighs G H).card = 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hi6 : (I ∩ eightTenHighs G H).card = 6) :
    I ∩ eightTenHighs G H = eightTenHighs G H \ {v} := by
  classical
  let P := eightTenHighs G H
  let J := I ∩ P
  have hJcard : J.card = 6 := hi6
  have hJsub : J ⊆ P := inter_subset_right
  have hPcard : P.card = 7 := hp7
  have hdiff : (P \ J).card = 1 := by
    have h := card_sdiff_of_subset hJsub
    change (P \ J).card = P.card - J.card at h
    rw [hPcard, hJcard] at h
    omega
  obtain ⟨t, ht⟩ := card_eq_one.mp hdiff
  have htPJ : t ∈ P \ J := by rw [ht]; simp
  have htP : t ∈ P := (mem_sdiff.mp htPJ).1
  have htNotJ : t ∉ J := (mem_sdiff.mp htPJ).2
  have hcomplement : ∀ x ∈ P, x ≠ t → x ∈ J := by
    intro x hxP hxt
    by_contra hxJ
    have hx : x ∈ P \ J := mem_sdiff.mpr ⟨hxP, hxJ⟩
    rw [ht] at hx
    exact hxt (mem_singleton.mp hx)
  have htv : t = v := by
    by_contra htv
    have hvJ : v ∈ J := hcomplement v C.vP (fun h => htv h.symm)
    have htP' : t ∈ pathIsolates G H a b v ∪ {a, b, v} := by
      rw [← path_P_eq_union C]
      exact htP
    rcases mem_union.mp htP' with htS | htABV
    · obtain ⟨hta, htb, -⟩ := pathIsolates_not_mem (G := G) (H := H) htS
      have haJ : a ∈ J := hcomplement a C.aP (fun h => hta h.symm)
      have hav : G.Adj a v :=
        ((C.edges a C.aP v C.vP).mpr (Or.inl ⟨rfl, rfl⟩)).1
      exact hI (mem_inter.mp haJ).1 (mem_inter.mp hvJ).1 C.av hav
    · rcases mem_insert.mp htABV with hta | htBV
      · subst hta
        have hbJ : b ∈ J := hcomplement b C.bP (fun h => C.ab h.symm)
        have hvb : G.Adj v b :=
          ((C.edges v C.vP b C.bP).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1
        exact hI (mem_inter.mp hvJ).1 (mem_inter.mp hbJ).1 C.vb hvb
      · rcases mem_insert.mp htBV with htb | htv'
        · subst htb
          have haJ : a ∈ J := hcomplement a C.aP (fun h => C.ab h)
          have hav : G.Adj a v :=
            ((C.edges a C.aP v C.vP).mpr (Or.inl ⟨rfl, rfl⟩)).1
          exact hI (mem_inter.mp haJ).1 (mem_inter.mp hvJ).1 C.av hav
        · exact absurd (mem_singleton.mp htv') htv
  have hsubset : J ⊆ P \ {v} := by
    intro x hxJ
    have hxP : x ∈ P := hJsub hxJ
    have hxv : x ≠ v := by
      intro hxv
      exact htNotJ ((hxv.trans htv.symm) ▸ hxJ)
    exact mem_sdiff.mpr ⟨hxP, by simp [hxv]⟩
  have hcardV : (P \ {v}).card = 6 := by
    have hsub : ({v} : Finset (Fin 67)) ⊆ P := by
      intro x hx
      rw [mem_singleton.mp hx]
      exact C.vP
    have h := card_sdiff_of_subset hsub
    change (P \ {v}).card = P.card - ({v} : Finset (Fin 67)).card at h
    rw [hPcard, card_singleton] at h
    omega
  have hJeq : J = P \ {v} :=
    eq_of_subset_of_card_le hsubset (by rw [hJcard, hcardV])
  simpa [J, P] using hJeq

#print axioms path_independent_six_P_eq

end Erdos151.Order67.ThirteenHighThirteen
