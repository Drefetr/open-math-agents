import Order67BareEdges
import Mathlib.Tactic

namespace Erdos151.Order67

open Finset SimpleGraph

private def sixNeighborSet (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj]
    (v : Fin 6) : Finset (Fin 6) := Finset.univ.filter (B.Adj v)

/-- A four-set independent away from p, in a six-vertex graph with all
degrees between one and two, forces exactly two disjoint three-vertex paths,
with p one of their centers. -/
theorem six_hub_independent_four_forces_two_p3
    (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj]
    (hdeg : ∀ v, 1 ≤ (sixNeighborSet B v).card ∧ (sixNeighborSet B v).card ≤ 2)
    (p : Fin 6) (A : Finset (Fin 6))
    (hAcard : A.card = 4) (hpA : p ∉ A)
    (hAind : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ B.Adj a b) :
    ∃ x : Fin 6, x ≠ p ∧ x ∉ A ∧ ¬ B.Adj p x ∧
      (sixNeighborSet B p ∩ A).card = 2 ∧
      (sixNeighborSet B x ∩ A).card = 2 ∧
      Disjoint (sixNeighborSet B p ∩ A) (sixNeighborSet B x ∩ A) ∧
      A = (sixNeighborSet B p ∩ A) ∪ (sixNeighborSet B x ∩ A) := by
  classical
  let O := Finset.univ \ A
  have hpO : p ∈ O := mem_sdiff.mpr ⟨mem_univ _,hpA⟩
  have hOcard : O.card = 2 := by
    have hcard := Finset.card_sdiff_add_card_eq_card (s := A)
      (t := (Finset.univ : Finset (Fin 6))) (subset_univ A)
    change O.card + A.card = 6 at hcard
    omega
  obtain ⟨u,v,huv,hOeq⟩ := Finset.card_eq_two.mp hOcard
  have hpO' : p = u ∨ p = v := by
    rw [hOeq] at hpO
    simpa using hpO
  let x := if p = u then v else u
  have hxO : x ∈ O := by
    dsimp [x]
    split_ifs with h
    · rw [hOeq]
      simp
    · rw [hOeq]
      simp
  have hxp : x ≠ p := by
    by_cases h : p = u
    · have hx : x = v := by simp [x,h]
      rw [hx,h]
      exact huv.symm
    · have hpv : p = v := hpO'.resolve_left h
      have hpu : p ≠ u := h
      have hx : x = u := by simp [x,hpu]
      rw [hx,hpv]
      exact huv
  have hxA : x ∉ A := (mem_sdiff.mp hxO).2
  let Np := sixNeighborSet B p ∩ A
  let Nx := sixNeighborSet B x ∩ A
  have hCover : A ⊆ Np ∪ Nx := by
    intro a ha
    have hdegA := hdeg a
    have hpos : 0 < (sixNeighborSet B a).card := by omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    have haz : B.Adj a z := (mem_filter.mp hz).2
    have hzOut : z ∉ A := by
      intro hzA
      by_cases he : a = z
      · subst z
        exact B.irrefl haz
      · exact hAind a ha z hzA he haz
    have hzO : z ∈ O := mem_sdiff.mpr ⟨mem_univ _,hzOut⟩
    have hzpx : z = p ∨ z = x := by
      have hzuv : z = u ∨ z = v := by rw [hOeq] at hzO; simpa using hzO
      rcases hpO' with hpu | hpv
      · have hpu : p = u := hpu
        have hx : x = v := by simp [x,hpu]
        rcases hzuv with h | h
        · exact Or.inl (h.trans hpu.symm)
        · exact Or.inr (h.trans hx.symm)
      · have hpv : p = v := hpv
        have hpu : p ≠ u := by
          intro h
          apply huv
          calc
            u = p := h.symm
            _ = v := hpv
        have hx : x = u := by simp [x,hpu]
        rcases hzuv with h | h
        · exact Or.inr (h.trans hx.symm)
        · exact Or.inl (h.trans hpv.symm)
    rcases hzpx with hzp | hzx
    · apply mem_union.mpr
      left
      have hza : B.Adj p a := by rw [← hzp]; exact B.adj_symm haz
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hza⟩,ha⟩
    · apply mem_union.mpr
      right
      have hza : B.Adj x a := by rw [← hzx]; exact B.adj_symm haz
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hza⟩,ha⟩
  have hNpCard : Np.card ≤ 2 := by
    have hsub : Np ⊆ sixNeighborSet B p := inter_subset_left
    exact (card_le_card hsub).trans (hdeg p).2
  have hNxCard : Nx.card ≤ 2 := by
    have hsub : Nx ⊆ sixNeighborSet B x := inter_subset_left
    exact (card_le_card hsub).trans (hdeg x).2
  have hUnionLower : 4 ≤ (Np ∪ Nx).card := by
    have hle := card_le_card hCover
    rw [hAcard] at hle
    exact hle
  have hCardFormula := card_union_add_card_inter Np Nx
  have hSum : Np.card + Nx.card ≤ 4 := by omega
  have hUnionCard : (Np ∪ Nx).card = 4 := by omega
  have hInterCard : (Np ∩ Nx).card = 0 := by omega
  have hDisjoint : Disjoint Np Nx :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hInterCard)
  have hNpEq : Np.card = 2 := by omega
  have hNxEq : Nx.card = 2 := by omega
  have hNpAll : Np ⊆ sixNeighborSet B p := inter_subset_left
  have hAdjPx : ¬ B.Adj p x := by
    intro hpx
    have hxNotNp : x ∉ Np := by
      intro hx
      exact hxA (mem_inter.mp hx).2
    have hSub : Np ∪ {x} ⊆ sixNeighborSet B p := by
      intro y hy
      rcases mem_union.mp hy with hyNp | hyx
      · exact hNpAll hyNp
      · simp only [mem_singleton] at hyx
        subst y
        exact mem_filter.mpr ⟨mem_univ _,hpx⟩
    have hge := card_le_card hSub
    have hdisj : Disjoint Np ({x} : Finset (Fin 6)) :=
      disjoint_singleton_right.mpr hxNotNp
    have hUnionCardX : (Np ∪ {x}).card = Np.card + 1 := by
      rw [card_union_of_disjoint hdisj, card_singleton]
    rw [hUnionCardX,hNpEq] at hge
    have hdegp := (hdeg p).2
    omega
  have hAeq : A = Np ∪ Nx := by
    apply Finset.eq_of_subset_of_card_le hCover
    rw [hUnionCard,hAcard]
  exact ⟨x,hxp,hxA,hAdjPx,hNpEq,hNxEq,hDisjoint,hAeq⟩

/-- On a six-hub graph of degree 1--2, at most the two centers of the
2P3 profile can have an independent four-set avoiding themselves. -/
theorem six_hub_independent_four_roots_card_le_two
    (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj]
    (hdeg : ∀ v, 1 ≤ (sixNeighborSet B v).card ∧ (sixNeighborSet B v).card ≤ 2)
    (S : Finset (Fin 6))
    (hS : ∀ p ∈ S, ∃ A : Finset (Fin 6), A.card = 4 ∧ p ∉ A ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ B.Adj a b) :
    S.card ≤ 2 := by
  classical
  by_contra hlarge
  have hpos : 0 < S.card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨A,hAcard,hpA,hAind⟩ := hS p hp
  obtain ⟨x,hxp,hxA,hpx,hNpEq,hNxEq,hDisjoint,hAeq⟩ :=
    six_hub_independent_four_forces_two_p3 B hdeg p A hAcard hpA hAind
  let O := Finset.univ \ A
  have hOcard : O.card = 2 := by
    have hcard := Finset.card_sdiff_add_card_eq_card (s := A)
      (t := (Finset.univ : Finset (Fin 6))) (subset_univ A)
    change O.card + A.card = 6 at hcard
    omega
  have hpO : p ∈ O := mem_sdiff.mpr ⟨mem_univ _,hpA⟩
  have hxO : x ∈ O := mem_sdiff.mpr ⟨mem_univ _,hxA⟩
  have hOeq : O = {p,x} := by
    have hsub : ({p,x} : Finset (Fin 6)) ⊆ O := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hpO
      · exact hxO
    have hcard : ({p,x} : Finset (Fin 6)).card = 2 := by
      rw [card_pair (Ne.symm hxp)]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hOcard,hcard])).symm
  have hSsub : S ⊆ {p,x} := by
    intro r hr
    obtain ⟨Ar,hArcard,hrAr,hArind⟩ := hS r hr
    obtain ⟨xr,_,_,_,hNrEq,_,_,_⟩ :=
      six_hub_independent_four_forces_two_p3 B hdeg r Ar hArcard hrAr hArind
    have hrDeg : (sixNeighborSet B r).card = 2 := by
      have hsub : sixNeighborSet B r ∩ Ar ⊆ sixNeighborSet B r := inter_subset_left
      have hle := card_le_card hsub
      have hlow : 2 ≤ (sixNeighborSet B r).card := by rw [← hNrEq]; exact hle
      have hup := (hdeg r).2
      omega
    by_contra hrPair
    have hrA : r ∈ A := by
      by_contra hrNotA
      have hrO : r ∈ O := mem_sdiff.mpr ⟨mem_univ _,hrNotA⟩
      rw [hOeq] at hrO
      have hrpx : r = p ∨ r = x := by simpa using hrO
      have hrMem : r ∈ ({p,x} : Finset (Fin 6)) := by simpa [mem_insert,mem_singleton] using hrpx
      exact hrPair hrMem
    obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp hrDeg
    have haN : a ∈ sixNeighborSet B r := by rw [hEq]; simp
    have hbN : b ∈ sixNeighborSet B r := by rw [hEq]; simp
    have haNotA : a ∉ A := by
      intro haA
      by_cases he : a = r
      · subst a
        exact B.irrefl (mem_filter.mp haN).2
      · exact hAind r hrA a haA (Ne.symm he) (mem_filter.mp haN).2
    have hbNotA : b ∉ A := by
      intro hbA
      by_cases he : b = r
      · subst b
        exact B.irrefl (mem_filter.mp hbN).2
      · exact hAind r hrA b hbA (Ne.symm he) (mem_filter.mp hbN).2
    have haPx : a = p ∨ a = x := by
      have haO : a ∈ O := mem_sdiff.mpr ⟨mem_univ _,haNotA⟩
      rw [hOeq] at haO
      simpa using haO
    have hbPx : b = p ∨ b = x := by
      have hbO : b ∈ O := mem_sdiff.mpr ⟨mem_univ _,hbNotA⟩
      rw [hOeq] at hbO
      simpa using hbO
    have hpAdj : B.Adj r p := by
      rcases haPx with h | h
      · subst a
        exact (mem_filter.mp haN).2
      · rcases hbPx with h' | h'
        · subst b
          exact (mem_filter.mp hbN).2
        · exfalso
          exact hab (by rw [h,h'])
    have hxAdj : B.Adj r x := by
      rcases haPx with h | h
      · rcases hbPx with h' | h'
        · exfalso
          exact hab (by rw [h,h'])
        · subst b
          exact (mem_filter.mp hbN).2
      · subst a
        exact (mem_filter.mp haN).2
    have hrNp : r ∈ sixNeighborSet B p ∩ A :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,B.adj_symm hpAdj⟩,hrA⟩
    have hrNx : r ∈ sixNeighborSet B x ∩ A :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,B.adj_symm hxAdj⟩,hrA⟩
    have hFalse := (Finset.disjoint_left.mp hDisjoint) hrNp hrNx
    exact hFalse
  have hcard := card_le_card hSsub
  have htwo : ({p,x} : Finset (Fin 6)).card = 2 := by
    rw [card_pair (Ne.symm hxp)]
  rw [htwo] at hcard
  omega

#print axioms six_hub_independent_four_forces_two_p3
#print axioms six_hub_independent_four_roots_card_le_two

end Erdos151.Order67
