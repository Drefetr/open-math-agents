import Order67ThirteenHighTwelveGradeNineWidthSix

/-! At a width-six maximum, the six omitted unmarked highs spend all their contact slots on selected highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem rank_twelve_original_grade_nine_width_six_contacts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) {I : Finset (Fin 67)} (hi : G.IsIndepSet I) (h12 : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun j => spokes G H j = 8
    let S := I ∩ H
    let O := (H \ I) \ M
    1 ≤ M.card → (∀ j ∈ H, bareDegree G j ≤ 9) → S.card = 6 →
      M.card = 1 ∧ Disjoint I M ∧ O.card = 6 ∧
      (∀ j ∈ S, bareDegree G j = 9 ∧ spokes G H j = 7) ∧
      (∀ j ∈ O, bareContacts G S j = 2 ∧ bareContacts G (I \ H) j = 0) ∧
      ∀ l ∈ I \ H, bareDegree G l = 5 ∧ ∀ j ∈ H, Bare G l j → j ∈ M := by
  intro H M S O hm hCap hS
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hH : H.card = 13 := hc
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have h := original_graph_after_isolation hG hc hn ha hm
  obtain ⟨hM,hDis,hRows,hL,hSlot⟩ := positive_grade_nine_width_six ctx hH ha h hCap hi h12 hS hm
  have hMO : M ⊆ H \ I := fun j hj => mem_sdiff.mpr ⟨(mem_filter.mp hj).1,fun hjI => disjoint_left.mp hDis hjI hj⟩
  have hOc : O.card = 6 := by
    change ((H \ I) \ M).card = 6
    rw [card_sdiff_of_subset hMO,hM]
    have hh := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at hh
    change _ + S.card = H.card at hh
    omega
  have hSI : S ⊆ I := inter_subset_left
  have hOH : O ⊆ H := sdiff_subset.trans sdiff_subset
  have hZeroI {j : Fin 67} (hj : j ∈ I) : bareContacts G S j = 0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      hi hj (hSI (mem_filter.mp hy).1) (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1))
  have hZeroM {j : Fin 67} (hj : j ∈ M) : bareContacts G S j = 0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1 y
        (mem_inter.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2.1))
  have hSum : (∑ j ∈ O,bareContacts G S j) = ∑ j ∈ H,bareContacts G S j := by
    apply sum_subset hOH
    intro j hjH hjO
    by_cases hjI : j ∈ I
    · exact hZeroI hjI
    · apply hZeroM
      by_contra hjM
      exact hjO (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hjH,hjI⟩,hjM⟩)
  have hTwo (j : Fin 67) (hj : j ∈ S) : bareContacts G H j = 2 := by
    obtain ⟨hb,hs⟩ := hRows j hj
    have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) j
    omega
  rw [sum_bareContacts_comm (G := G) H S,sum_congr rfl hTwo,sum_const,smul_eq_mul,hS] at hSum
  have hp (j : Fin 67) (hj : j ∈ O) : bareContacts G S j ≤ 2 :=
    (card_le_card (filter_subset_filter (Bare G j) hSI)).trans (hSlot j (mem_sdiff.mp (mem_sdiff.mp hj).1).2)
  have hFull := (sum_eq_sum_iff_of_le hp).mp (by rw [sum_const,smul_eq_mul,hOc,hSum])
  have hNo (j : Fin 67) (hj : j ∈ O) : bareContacts G (I \ H) j = 0 := by
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) j
    have hB := hSlot j (mem_sdiff.mp (mem_sdiff.mp hj).1).2
    have hj2 := hFull j hj
    change _ + bareContacts G S j = bareContacts G I j at hPart
    omega
  refine ⟨hM,hDis,hOc,hRows,fun j hj => ⟨hFull j hj,hNo j hj⟩,?_⟩
  intro l hl
  refine ⟨hL l hl,?_⟩
  intro j hj hb
  by_contra hjM
  have hjI : j ∉ I := fun hJ => hi (mem_sdiff.mp hl).1 hJ hb.1.ne hb.1
  have h0 := hNo j (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,hjI⟩,hjM⟩)
  have hp : 0 < bareContacts G (I \ H) j := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,flipBare hb⟩⟩
  omega

#print axioms rank_twelve_original_grade_nine_width_six_contacts
end Erdos151.Order67.AfterIsolation
