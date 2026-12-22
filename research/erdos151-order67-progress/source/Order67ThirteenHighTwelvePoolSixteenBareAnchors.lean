import Order67ThirteenHighTwelvePoolSixteenLedger

/-! Three bare contacts and four ordinary contacts make four independent neighbours. -/
namespace Erdos151.Order67.Reservoir
open Finset SimpleGraph
open scoped Classical

theorem pool_four_anchor_bare_at_most_two {n : Nat} {G : SimpleGraph (Fin n)}
    {D I : Finset (Fin n)} (hID : I ⊆ D)
    (hNoFour : ∀ J ⊆ D, G.IsIndepSet J → J.card = 4 →
      ∀ v ∈ D \ J, (J.filter (G.Adj v)).card ≤ 3)
    (hAnchor : ∀ x ∈ I, 4 ≤ (D.filter fun y => G.Adj y x).card) :
    ∀ x ∈ I, (D.filter (Bare G x)).card ≤ 2 := by
  intro x hx
  let B := D.filter (Bare G x)
  let N := D.filter fun y => G.Adj y x
  change B.card ≤ 2
  by_contra! hB
  obtain ⟨T,hTB,hT3⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
  have hTN : T ⊆ N := by
    intro y hy
    have hh := mem_filter.mp (hTB hy)
    exact mem_filter.mpr ⟨hh.1,hh.2.1.symm⟩
  have hN : 4 ≤ N.card := hAnchor x hx
  have hw : ∃ w ∈ N, w ∉ T := by
    by_contra hw
    have hSub : N ⊆ T := by
      intro v hv
      by_contra hnot
      exact hw ⟨v,hv,hnot⟩
    have hh := card_le_card hSub
    omega
  obtain ⟨w,hwN,hwT⟩ := hw
  let J := insert w T
  have hJN : J ⊆ N := insert_subset hwN hTN
  have hJD : J ⊆ D := hJN.trans (filter_subset _ _)
  have hJ4 : J.card = 4 := by rw [show J = insert w T from rfl,card_insert_of_notMem hwT,hT3]
  have hJind : G.IsIndepSet J := by
    intro a ha b hb hne hab
    change a ∈ insert w T at ha
    change b ∈ insert w T at hb
    rcases mem_insert.mp ha with haW | haT
    · rcases mem_insert.mp hb with hbW | hbT
      · exact hne (haW.trans hbW.symm)
      · have hwb : G.Adj w b := by simpa only [haW] using hab
        exact (mem_filter.mp (hTB hbT)).2.2 ⟨w,(mem_filter.mp hwN).2,hwb⟩
    · rcases mem_insert.mp hb with hbW | hbT
      · have haw : G.Adj a w := by simpa only [hbW] using hab
        exact (mem_filter.mp (hTB haT)).2.2 ⟨w,(mem_filter.mp hwN).2,haw.symm⟩
      · have hba := (mem_filter.mp (hTB haT)).2
        exact (mem_filter.mp (hTB hbT)).2.2 ⟨a,hba.1.symm,hab⟩
  have hxJ : x ∉ J := by
    intro hxJ
    exact G.irrefl ((mem_filter.mp (hJN hxJ)).2)
  have hTest := hNoFour J hJD hJind hJ4 x (mem_sdiff.mpr ⟨hID hx,hxJ⟩)
  have hFilter : J.filter (G.Adj x) = J := by
    apply filter_eq_self.mpr
    intro y hy
    exact (mem_filter.mp (hJN hy)).2.symm
  rw [hFilter,hJ4] at hTest
  omega

#print axioms pool_four_anchor_bare_at_most_two
end Erdos151.Order67.Reservoir
