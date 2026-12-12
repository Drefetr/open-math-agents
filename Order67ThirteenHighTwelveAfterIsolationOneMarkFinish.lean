import Order67ThirteenHighTwelveAfterIsolationOneMarkFour

/-! Adjacent one-mark supports alternate complementary pairs, ruling out their forced crossing. -/
namespace Erdos151.Order67.AfterIsolation.OneMarkCut.Supports

open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {X A B : Finset (Fin 67)} (s : Supports G X A B)

private theorem adjacent_complement (hB : B.card = 4) {u v : Fin 67}
    (hu : u ∈ A) (hv : v ∈ A) (huv : Bare G u v) : B ∩ s.T v = B \ (B ∩ s.T u) := by
  have hCover := s.adjacent_b_cover hu hv huv
  have hCount := card_inter_add_card_union (B ∩ s.T u) (B ∩ s.T v)
  rw [← hCover,hB,s.countB u hu,s.countB v hv] at hCount
  have hEmpty : (B ∩ s.T u) ∩ (B ∩ s.T v) = ∅ := card_eq_zero.mp (by omega)
  apply eq_of_subset_of_card_le
  · intro y hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).1,fun hy' =>
      notMem_empty y (hEmpty ▸ mem_inter.mpr ⟨hy',hy⟩)⟩
  · rw [card_sdiff_of_subset inter_subset_left,hB,s.countB u hu,s.countB v hv]

private theorem mutual_mates {u : Fin 67} (hu : u ∈ A) (hmA : s.mate u hu ∈ A) :
    s.mate (s.mate u hu) hmA = u := by
  let m := s.mate u hu
  have hmT : m ∈ s.T u := (mem_sdiff.mp (s.mate_mem hu)).1
  have hmN : m ∉ s.neighbors u := (mem_sdiff.mp (s.mate_mem hu)).2
  have huNot : u ∉ s.neighbors m := fun h => hmN (mem_filter.mpr ⟨s.aSub hmA,flipBare (mem_filter.mp h).2⟩)
  have hUne : u ≠ m := fun h => s.rootOut u hu (h.symm ▸ hmT)
  have huT : u ∈ s.T m := by
    by_contra hNo
    have hCols := s.outside m hmA u (mem_erase.mpr ⟨hUne,mem_sdiff.mpr ⟨s.aSub hu,hNo⟩⟩)
    have hSub : (s.T m).filter (Bare G u) ⊆ {s.mate m hmA} := by
      intro y hy
      obtain ⟨hyT,huy⟩ := mem_filter.mp hy
      rw [s.support_eq hmA] at hyT
      rcases mem_insert.mp hyT with h | hyN
      · exact mem_singleton.mpr h
      · obtain ⟨hyX,hmy⟩ := mem_filter.mp hyN
        have hyU := s.keeps u hu (mem_filter.mpr ⟨hyX,huy⟩)
        exact (s.independent u hu hmT hyU hmy.1.ne hmy.1).elim
    have h := card_le_card hSub
    rw [card_singleton] at h
    change ((s.T m).filter (Bare G u)).card = 2 at hCols
    omega
  exact (mem_singleton.mp (s.mate_spec hmA ▸ mem_sdiff.mpr ⟨huT,huNot⟩)).symm

private theorem adjacent_disjoint (hB : B.card = 4) {u v : Fin 67}
    (hu : u ∈ A) (hv : v ∈ A) (huv : Bare G u v) : Disjoint (s.T u) (s.T v) := by
  apply Finset.disjoint_left.mpr
  intro y hyu hyv
  obtain ⟨hyMu,hyMv⟩ := s.adjacent_intersection hu hv huv hyu hyv
  rcases mem_union.mp (s.supportTypes u hu hyu) with hyA | hyB
  · have huM := s.mutual_mates hu (hyMu ▸ hyA)
    have hvM := s.mutual_mates hv (hyMv ▸ hyA)
    have huEq : s.mate y hyA = u := by simpa only [← hyMu] using huM
    have hvEq : s.mate y hyA = v := by simpa only [← hyMv] using hvM
    exact huv.1.ne (huEq.symm.trans hvEq)
  · have hyR : y ∈ B \ (B ∩ s.T u) := s.adjacent_complement hB hu hv huv ▸ mem_inter.mpr ⟨hyB,hyv⟩
    exact (mem_sdiff.mp hyR).2 (mem_inter.mpr ⟨hyB,hyu⟩)

private theorem adjacent_old_contact (hB : B.card = 4) {u v r : Fin 67}
    (hu : u ∈ A) (hv : v ∈ A) (huv : Bare G u v)
    (hrX : r ∈ X) (hrU : r ∉ s.T u) (hrV : r ∉ s.T v) :
    ∃ a ∈ A, Bare G u a ∧ Bare G r a := by
  have huV : u ∈ s.T v := s.keeps v hv (mem_filter.mpr ⟨s.aSub hu,flipBare huv⟩)
  have hru : r ≠ u := fun h => hrV (h.symm ▸ huV)
  have hCount := s.outside u hu r (mem_erase.mpr ⟨hru,mem_sdiff.mpr ⟨hrX,hrU⟩⟩)
  by_contra! hNo
  have hd := s.adjacent_disjoint hB hu hv huv
  have hSub : (s.T u).filter (Bare G r) ⊆ {s.mate u hu} := by
    intro y hy
    obtain ⟨hyU,hry⟩ := mem_filter.mp hy
    have hyA : y ∈ A := by
      rcases mem_union.mp (s.supportTypes u hu hyU) with h | h
      · exact h
      · have hyV : y ∉ s.T v := fun hyV => Finset.disjoint_left.mp hd hyU hyV
        have hrY : r ∈ s.neighbors y := mem_filter.mpr ⟨hrX,flipBare hry⟩
        exact (hrV (s.b_neighbors_subset hv h hyV hrY)).elim
    have hYu : y ∉ s.neighbors u := fun hyN => hNo y hyA (mem_filter.mp hyN).2 hry
    exact s.mate_spec hu ▸ mem_sdiff.mpr ⟨hyU,hYu⟩
  have h := card_le_card hSub
  rw [card_singleton] at h
  change ((s.T u).filter (Bare G r)).card = 2 at hCount
  omega

include s in
theorem impossible (hX : X.card = 12) (hA : A.Nonempty) : False := by
  have hB := s.b_card_four hA
  obtain ⟨u,hu⟩ := hA
  obtain ⟨v,hv,huv⟩ := s.exists_a_neighbor hu
  have hUnion := card_union_le (s.T u) (s.T v)
  rw [s.width u hu,s.width v hv] at hUnion
  have hSub : s.T u ∪ s.T v ⊆ X := union_subset (s.supportSub u hu) (s.supportSub v hv)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (X \ (s.T u ∪ s.T v)).card by
    rw [card_sdiff_of_subset hSub,hX]; omega)
  obtain ⟨hrX,hrUV⟩ := mem_sdiff.mp hr
  have hrU : r ∉ s.T u := fun h => hrUV (mem_union_left _ h)
  have hrV : r ∉ s.T v := fun h => hrUV (mem_union_right _ h)
  obtain ⟨a,ha,hua,hra⟩ := s.adjacent_old_contact hB hu hv huv hrX hrU hrV
  obtain ⟨b,hb,hvb,hrb⟩ := s.adjacent_old_contact hB hv hu (flipBare huv) hrX hrV hrU
  have hrA : r ∈ A := by
    have hrT := s.keeps a ha (mem_filter.mpr ⟨hrX,flipBare hra⟩)
    rcases mem_union.mp (s.supportTypes a ha hrT) with hrA | hrB
    · exact hrA
    · rw [s.adjacent_b_cover hu hv huv] at hrB
      exact (hrUV (mem_union.mpr ((mem_union.mp hrB).imp (fun h => (mem_inter.mp h).2)
        (fun h => (mem_inter.mp h).2)))).elim
  have hU := (s.adjacent_complement hB ha hu (flipBare hua)).trans
    (s.adjacent_complement hB ha hrA (flipBare hra)).symm
  have hV := (s.adjacent_complement hB hb hv (flipBare hvb)).trans
    (s.adjacent_complement hB hb hrA (flipBare hrb)).symm
  have hEq : B ∩ s.T u = B ∩ s.T v := hU.trans hV.symm
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (B ∩ s.T u).card by rw [s.countB u hu]; decide)
  exact Finset.disjoint_left.mp (s.adjacent_disjoint hB hu hv huv) (mem_inter.mp hq).2
    (mem_inter.mp (hEq ▸ hq)).2

#print axioms impossible
end Erdos151.Order67.AfterIsolation.OneMarkCut.Supports
