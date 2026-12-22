import Order67ThirteenHighTwelveAfterIsolationNearMarked
import Order67ThirteenHighTwelveAfterIsolationGradeSums
import Order67ThirteenHighTwelveFiveMarksTwoTens

/-! Equality at the narrow three-mark endpoint fixes its five selected low grades and the off-root bare incidences. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem narrow_marked_endpoint_incidence {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (e : Endpoint G H I)
    (hn : e.J.card = 12) (hw : e.width = 7) (hk : e.markCount = 2)
    (hr : e.retainedLow u = 4) (hd : e.deficit = 0) (hRaw : e.raw = 86) :
    (∀ l ∈ e.J \ H, bareDegree G l = 5) ∧
    (∀ x ∈ (e.J ∩ H) \ e.marks, bareDegree G x = 9 ∧ spokes G H x = 7) ∧
    ∀ y ∈ (H \ e.J).erase u, bareContacts G (e.J ∩ H) y = 2 ∧ e.retainedLow y = 0 := by
  let S := e.J ∩ H
  let T := S \ e.marks
  let O := (H \ e.J).erase u
  have hDisc (z : Fin 67) (hz : z ∈ H) : bareDegree G z + (if spokes G H z = 8 then 1 else 0) ≤ 9+(7-spokes G H z) := by
    by_cases h8 : spokes G H z = 8
    · rw [if_pos h8,marked_grade h z hz h8,h8]
    · rw [if_neg h8]
      have hCut := (h.2 z hz).2
      by_cases ht : 10 ≤ bareDegree G z
      · have := hCut ht
        omega
      · omega
  obtain ⟨hLow,hSel⟩ := (e.discounted_raw ctx hDisc).2 (by omega)
  have hT (z : Fin 67) (hz : z ∈ T) : bareDegree G z = 9 ∧ spokes G H z = 7 := by
    obtain ⟨hzS,hzM⟩ := mem_sdiff.mp hz
    have hzH := (mem_inter.mp hzS).2
    have hn8 : spokes G H z ≠ 8 := fun he => hzM (mem_filter.mpr ⟨hzH,he⟩)
    have hg := hSel z hzS
    rw [if_neg hn8] at hg
    have hSp := ctx.spokesCap z hzH
    have hOne := single_le_sum (s := S) (f := fun z => 7-spokes G H z) (fun _ _ => Nat.zero_le _) hzS
    change 7-spokes G H z ≤ e.deficit at hOne
    omega
  refine ⟨hLow,hT,?_⟩
  have huJ : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  have huO : u ∈ H \ e.J := mem_sdiff.mpr ⟨hu,huJ⟩
  have hOcard : O.card = 5 := by
    have hv := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at hv
    change (H \ e.J).card + e.width = H.card at hv
    change ((H \ e.J).erase u).card = 5
    rw [card_erase_of_mem huO]
    omega
  have hTcard : T.card = 5 := by
    have hs : S ∩ e.marks = e.J ∩ e.marks := by ext z; simp [S,Endpoint.marks]
    have hv := card_sdiff_add_card_inter S e.marks
    rw [hs] at hv
    change T.card+e.markCount=e.width at hv
    omega
  have hDemand (z : Fin 67) (hz : z ∈ T) : bareContacts G O z = 2 := by
    have hzS := (mem_sdiff.mp hz).1
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzS
    obtain ⟨hg,hc⟩ := hT z hz
    have hGrade : bareDegree G z = spokes G H z + bareContacts G H z := by
      simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
        (bareContacts_partition (I := univ) (H := H) (G := G) z).symm
    have hEq : H.filter (Bare G z) = O.filter (Bare G z) := by
      apply Subset.antisymm _ (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
      intro v hv
      obtain ⟨hvH,hb⟩ := mem_filter.mp hv
      have hvJ : v ∉ e.J := fun hvJ => e.independent hzJ hvJ hb.1.ne hb.1
      have hvu : v ≠ u := fun he => (h.1 u hu hu8).1 z hzH (he ▸ hb.1.symm)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hvu,mem_sdiff.mpr ⟨hvH,hvJ⟩⟩,hb⟩
    change (O.filter (Bare G z)).card = 2
    rw [← hEq]
    change bareContacts G H z = 2
    omega
  have hRoot := bareContacts_partition (G := G) (I := e.J) (H := H) u
  change e.retainedLow u + _ = e.totalContacts u at hRoot
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hn]
  have hCap (y : Fin 67) (hy : y ∈ O) : e.totalContacts y ≤ 2 := by
    obtain ⟨hyu,hyO⟩ := mem_erase.mp hy
    have hs : ({u,y} : Finset (Fin 67)) ⊆ H \ e.J := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact huO
      · exact (mem_singleton.mp hw).symm ▸ hyO
    have hf := endpoint_high_set_raw_floor ctx e {u,y} hs
    rw [sum_insert (by simpa using hyu.symm),sum_singleton,hFloor,hRaw] at hf
    omega
  have hLe (y : Fin 67) (hy : y ∈ O) : bareContacts G T y ≤ 2 := by
    have hSub : T ⊆ e.J := sdiff_subset.trans inter_subset_left
    exact (card_le_card (filter_subset_filter (Bare G y) hSub)).trans (hCap y hy)
  have hSum : (∑ y ∈ O, bareContacts G T y) = ∑ _y ∈ O, (2 : Nat) := by
    rw [sum_bareContacts_comm]
    calc
      (∑ z ∈ T, bareContacts G O z) = ∑ _z ∈ T, (2 : Nat) := sum_congr rfl hDemand
      _ = ∑ _y ∈ O, (2 : Nat) := by simp [hTcard,hOcard]
  have hExact := (sum_eq_sum_iff_of_le hLe).mp hSum
  intro y hy
  have ht := hExact y hy
  have hs : bareContacts G T y ≤ bareContacts G S y := card_le_card (filter_subset_filter _ sdiff_subset)
  have hp := bareContacts_partition (G := G) (I := e.J) (H := H) y
  change e.retainedLow y + bareContacts G S y = e.totalContacts y at hp
  have hc := hCap y hy
  change bareContacts G S y = 2 ∧ _
  omega

#print axioms narrow_marked_endpoint_incidence
end Erdos151.Order67.AfterIsolation
