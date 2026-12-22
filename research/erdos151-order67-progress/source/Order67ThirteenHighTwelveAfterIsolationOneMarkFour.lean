import Order67ThirteenHighTwelveAfterIsolationOneMarkCut

/-! The degree-two vertices in the one-mark support geometry number exactly four. -/
namespace Erdos151.Order67.AfterIsolation.OneMarkCut.Supports

open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {X A B : Finset (Fin 67)} (s : Supports G X A B)

include s in
theorem b_card_four (hA : A.Nonempty) : B.card = 4 := by
  obtain ⟨u,hu⟩ := hA
  obtain ⟨v,hv,huv⟩ := s.exists_a_neighbor hu
  have hUpper := card_union_le (B ∩ s.T u) (B ∩ s.T v)
  rw [← s.adjacent_b_cover hu hv huv,s.countB u hu,s.countB v hv] at hUpper
  by_contra hne
  have hSmall : B.card < 4 := by omega
  have hCommon (z : Fin 67) (hz : z ∈ A) (huz : Bare G u z) : ∃ b ∈ B, b ∈ s.T u ∧ b ∈ s.T z := by
    by_contra! hNo
    have hd : Disjoint (B ∩ s.T u) (B ∩ s.T z) := Finset.disjoint_left.mpr (fun b hb hb' =>
      hNo b (mem_inter.mp hb).1 (mem_inter.mp hb).2 (mem_inter.mp hb').2)
    have he := card_union_of_disjoint hd
    rw [← s.adjacent_b_cover hu hz huz,s.countB u hu,s.countB z hz] at he
    omega
  let m := s.mate u hu
  obtain ⟨b,hb,hbu,hbv⟩ := hCommon v hv huv
  have hmB : m ∈ B := by
    have e : b = m := (s.adjacent_intersection hu hv huv hbu hbv).1
    exact e ▸ hb
  have hmT : m ∈ s.T u := (mem_sdiff.mp (s.mate_mem hu)).1
  have hmN : m ∉ s.neighbors u := (mem_sdiff.mp (s.mate_mem hu)).2
  have hMate (z : Fin 67) (hz : z ∈ A) (huz : Bare G u z) : s.mate z hz = m := by
    obtain ⟨c,_,hcu,hcz⟩ := hCommon z hz huz
    obtain ⟨e,f⟩ := s.adjacent_intersection hu hz huz hcu hcz
    exact f.symm.trans e
  let P := B ∩ s.neighbors u
  have hPair : B ∩ s.T u = insert m P := by
    ext y
    rw [s.support_eq hu]
    simp only [m,P,mem_inter,mem_insert]
    exact ⟨fun h => h.2.elim Or.inl (fun q => Or.inr ⟨h.1,q⟩),
      fun h => h.elim (fun q => ⟨q.symm ▸ hmB,Or.inl q⟩) (fun q => ⟨q.1,Or.inr q.2⟩)⟩
  have hPN : m ∉ P := fun h => hmN (mem_inter.mp h).2
  have hP1 : P.card = 1 := by
    have h := s.countB u hu
    rw [hPair,card_insert_of_notMem hPN] at h
    omega
  obtain ⟨p,hP⟩ := card_eq_one.mp hP1
  have hp : p ∈ P := hP.symm ▸ mem_singleton_self p
  obtain ⟨hpB,hpN⟩ := mem_inter.mp hp
  have hSub : s.neighbors m ⊆ s.neighbors p := by
    intro y hy
    obtain ⟨hyX,hmy⟩ := mem_filter.mp hy
    have hyu : y ≠ u := fun h => hmN (mem_filter.mpr ⟨s.bSub hmB,flipBare (h ▸ hmy)⟩)
    have hyT : y ∉ s.T u := fun h => s.independent u hu hmT h hmy.1.ne hmy.1
    have hyCount := s.outside u hu y (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyX,hyT⟩⟩)
    apply mem_filter.mpr
    refine ⟨hyX,?_⟩
    by_contra hNo
    have hOne : (s.T u).filter (Bare G y) ⊆ {m} := by
      intro z hz
      obtain ⟨hzT,hyz⟩ := mem_filter.mp hz
      by_contra hn
      have hzne : z ≠ m := fun h => hn (mem_singleton.mpr h)
      have hzN : z ∈ s.neighbors u := by
        have h := hzT
        rw [s.support_eq hu] at h
        exact (mem_insert.mp h).resolve_left hzne
      obtain ⟨hzX,huz⟩ := mem_filter.mp hzN
      rcases mem_union.mp (s.supportTypes u hu hzT) with hzA | hzB
      · have hyZ : y ∈ s.T z := s.keeps z hzA (mem_filter.mpr ⟨hyX,flipBare hyz⟩)
        have hmZ : m ∈ s.T z := hMate z hzA huz ▸ (mem_sdiff.mp (s.mate_mem hzA)).1
        exact s.independent z hzA hmZ hyZ hmy.1.ne hmy.1
      · have hzP : z ∈ P := mem_inter.mpr ⟨hzB,hzN⟩
        have hzp := mem_singleton.mp (hP ▸ hzP)
        exact hNo (flipBare (hzp ▸ hyz))
    have hCap := card_le_card hOne
    rw [card_singleton] at hCap
    change ((s.T u).filter (Bare G y)).card = 2 at hyCount
    omega
  have hNEqual : s.neighbors m = s.neighbors p :=
    eq_of_subset_of_card_le hSub ((s.bDegree p hpB).trans (s.bDegree m hmB).symm).le
  have hup := (mem_filter.mp hpN).2
  have huP : u ∈ s.neighbors p := mem_filter.mpr ⟨s.aSub hu,flipBare hup⟩
  have huM := hNEqual.symm ▸ huP
  exact hmN (mem_filter.mpr ⟨s.bSub hmB,flipBare (mem_filter.mp huM).2⟩)

#print axioms b_card_four
end Erdos151.Order67.AfterIsolation.OneMarkCut.Supports
