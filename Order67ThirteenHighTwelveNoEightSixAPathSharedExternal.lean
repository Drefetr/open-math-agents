import Order67ThirteenHighTwelveNoEightSixAPathIsolateSpokes

/-! Both A path endpoints have the same seventh external high neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_path_shared_external_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hd : d ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) :
    ∃ q ∈ H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)),
      q ∉ sixAIsolateSpokes G H ∧ Bare G a q ∧ Bare G d q := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let W := sixAIsolateSpokes G H
  let C := (H \ A) \ W
  have hPack := rank_twelve_no_eight_six_a_path_isolate_spokes c hH hAlpha hSpokes hA6 ha hb hd hab hbd had
  have hAsub : A ⊆ H := filter_subset _ _
  have hOutside : (H \ A).card = 7 := by
    rw [card_sdiff_of_subset hAsub, hH]
    change A.card = 6 at hA6
    omega
  have hC1 : C.card = 1 := by
    change ((H \ A) \ W).card = 1
    rw [card_sdiff_of_subset hPack.2.1, hOutside, hPack.1]
  have hGet : ∀ x ∈ A, x ≠ b → G.Adj x b →
      (∀ q ∈ W, ¬ Bare G x q) → ∃ q ∈ C, Bare G x q := by
    intro x hxA hxb hxbAdj hAvoid
    have hxH := (mem_filter.mp hxA).1
    have hxType := (mem_filter.mp hxA).2
    have hxbBare := rank_twelve_nine_seven_pure c hH hAlpha hSpokes hxH hxType.1 hxType.2 b hxbAdj
    let B := bareRow G x ∩ H
    have hB2 : B.card = 2 := by
      have hc := (bare_row_cut (G := G) (H := H) x).1
      change B.card + spokes G H x = bareDegree G x at hc
      omega
    have hbB : b ∈ B := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxbBare⟩, (mem_filter.mp hb).1⟩
    have hNon : (B.erase b).Nonempty := card_pos.mp (by rw [card_erase_of_mem hbB, hB2]; omega)
    obtain ⟨q, hqB⟩ := hNon
    have hqb := (mem_erase.mp hqB).1
    have hqRow := (mem_erase.mp hqB).2
    have hqH := (mem_inter.mp hqRow).2
    have hxq := (mem_filter.mp (mem_inter.mp hqRow).1).2
    have hqA : q ∉ A := by
      intro hqA
      have hc := rank_twelve_no_eight_six_a_two_edges_common_center c hH hAlpha hSpokes hA6
        ha hb hd hxA hqA hab hbd had hxq.1
      exact hqb (hc.resolve_left hxb)
    have hqW : q ∉ W := fun he => (hAvoid q he) hxq
    exact ⟨q, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hqH, hqA⟩, hqW⟩, hxq⟩
  have hAvoidA : ∀ q ∈ W, ¬ Bare G a q := fun q hq => (hPack.2.2 q hq).1
  have hAvoidD : ∀ q ∈ W, ¬ Bare G d q := fun q hq => (hPack.2.2 q hq).2
  obtain ⟨u, huC, hau⟩ := hGet a ha hab.ne hab hAvoidA
  obtain ⟨v, hvC, hdv⟩ := hGet d hd hbd.ne.symm hbd.symm hAvoidD
  have huv : u = v := (card_le_one.mp (by omega : C.card ≤ 1)) u huC v hvC
  subst v
  exact ⟨u, (mem_sdiff.mp huC).1, (mem_sdiff.mp huC).2, hau, hdv⟩

#print axioms rank_twelve_no_eight_six_a_path_shared_external_high
end Erdos151.Order67
