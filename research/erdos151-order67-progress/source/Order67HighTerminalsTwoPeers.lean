import Order67BarePacking
import Order67HighTerminals

/-! Bare high graphs with two four-spoke selected peers and four two-spoke selected highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped BigOperators Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem no_four_spoke_highs_with_two_peer_successors {A P : Finset (Fin n)}
    (hSize : (A ∪ P).card ≤ 13)
    (hdisj : Disjoint A P)
    (hA : ∀ a ∈ A, ((A ∪ P).filter (Bare G a)).card ≤ 2)
    (hP : ∀ p ∈ P, ((A ∪ P).filter (Bare G p)).card = 4)
    (hnext : ∀ p ∈ P, ∃ S : Finset (Fin n), S ⊆ A ∪ P ∧
      (S ∩ A).card = 4 ∧ (S ∩ P).card = 2 ∧ p ∉ S ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ Bare G x y) ∧
      (∀ q ∈ A ∪ P, Bare G p q → q ∈ S) ∧
      (∀ q ∈ A ∪ P, q ∉ S → q ≠ p → (S.filter (Bare G q)).card = 2)) :
    P = ∅ := by
  have hsymm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩
  have hsplit (q : Fin n) :
      ((A ∪ P).filter (Bare G q)).card =
        (A.filter (Bare G q)).card + (P.filter (Bare G q)).card := by
    rw [filter_union, card_union_of_disjoint]
    exact hdisj.mono (filter_subset _ _) (filter_subset _ _)
  have hSp (q : Fin n) (hq : q ∈ P) : 2 ≤ (A.filter (Bare G q)).card := by
    obtain ⟨T,_,_,hTP,_,_,hKeep,_⟩ := hnext q hq
    have hSub : P.filter (Bare G q) ⊆ T ∩ P := fun x hx =>
      mem_inter.mpr ⟨hKeep x (mem_union_right _ (mem_filter.mp hx).1) (mem_filter.mp hx).2,(mem_filter.mp hx).1⟩
    have hh := card_le_card hSub
    rw [hTP] at hh
    have hr := hP q hq
    rw [hsplit] at hr
    omega
  by_contra hnonempty
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  obtain ⟨S, hS, hSA, hSP, hpS, hind, hkeep, hcross⟩ := hnext p hp
  have hAkeep (a : Fin n) (ha : a ∈ A) (haS : a ∉ S) :
      ∀ q ∈ A ∪ P, Bare G a q → q ∈ S := by
    have hap : a ≠ p := fun h => (Finset.disjoint_left.mp hdisj ha) (h ▸ hp)
    have htwo := hcross a (mem_union_left P ha) haS hap
    have hsub : S.filter (Bare G a) ⊆ (A ∪ P).filter (Bare G a) :=
      filter_subset_filter _ hS
    have hsame := eq_of_subset_of_card_le hsub (by rw [htwo]; exact hA a ha)
    intro q hq hb
    have hmem : q ∈ (A ∪ P).filter (Bare G a) := mem_filter.mpr ⟨hq, hb⟩
    rw [← hsame] at hmem
    exact (mem_filter.mp hmem).1
  let O := P \ S
  let D := O.erase p
  have hOcard : O.card ≤ 4 := by
    have h2 (q : Fin n) (hq : q ∈ O) : 2 ≤ bareContacts G (S ∩ A) q := by
      obtain ⟨hqP,hqS⟩ := mem_sdiff.mp hq
      have hSub : A.filter (Bare G q) ⊆ (S ∩ A).filter (Bare G q) := by
        intro a ha
        obtain ⟨haA,hqa⟩ := mem_filter.mp ha
        have haS : a ∈ S := by
          by_contra h
          exact hqS (hAkeep a haA h q (mem_union_right _ hqP) (hsymm hqa))
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨haS,haA⟩,hqa⟩
      exact (hSp q hqP).trans (card_le_card hSub)
    have hLower := sum_le_sum h2
    rw [sum_const,smul_eq_mul,sum_bareContacts_comm] at hLower
    have hSub : O ⊆ A ∪ P := fun x hx => mem_union_right _ (mem_sdiff.mp hx).1
    have hUpper := sum_le_sum (s := S ∩ A) (g := fun _ => 2) (fun x hx =>
      (card_le_card (filter_subset_filter (Bare G x) hSub)).trans (hA x (mem_inter.mp hx).2))
    rw [sum_const,smul_eq_mul,hSA] at hUpper
    change (∑ x ∈ S ∩ A, bareContacts G O x) ≤ 4 * 2 at hUpper
    omega
  have hpO : p ∈ O := mem_sdiff.mpr ⟨hp,hpS⟩
  have hDcard : D.card = O.card - 1 := card_erase_of_mem hpO
  have hDempty : D = ∅ := by
    by_contra hn
    obtain ⟨q,hq,hsmall⟩ := exists_lt_two_bare_neighbors_of_card_le_three
      (G := G) (Finset.nonempty_iff_ne_empty.mpr hn) (show D.card ≤ 3 by omega)
    obtain ⟨hqp,hqO⟩ := mem_erase.mp hq
    obtain ⟨hqP,hqS⟩ := mem_sdiff.mp hqO
    have hbase := mem_union_right A hqP
    let U := ((A ∪ P).filter (Bare G q)) \ (S.filter (Bare G q))
    have hUcard : U.card = 2 := by
      dsimp [U]
      rw [card_sdiff_of_subset (filter_subset_filter _ hS),hP q hqP,hcross q hbase hqS hqp]
    have hsub : U ⊆ D.filter (Bare G q) := by
      intro x hx
      obtain ⟨hxR,hb⟩ := mem_filter.mp (mem_sdiff.mp hx).1
      have hxS : x ∉ S := fun hm => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hm,hb⟩)
      have hxp : x ≠ p := fun he => hqS (hkeep q hbase (hsymm (he ▸ hb)))
      have hxP : x ∈ P := (mem_union.mp hxR).resolve_left fun hxA =>
        hqS (hAkeep x hxA hxS q hbase (hsymm hb))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxp,mem_sdiff.mpr ⟨hxP,hxS⟩⟩,hb⟩
    have hle := card_le_card hsub
    omega
  have hOone : O.card = 1 := by rw [hDempty,card_empty] at hDcard; have := card_pos.mpr ⟨p,hpO⟩; omega
  have hP3 : P.card = 3 := by
    have h := card_sdiff_add_card_inter P S
    rw [inter_comm P S,hSP] at h
    change O.card + 2 = P.card at h
    omega
  have hA10 : A.card ≤ 10 := by
    rw [card_union_of_disjoint hdisj,hP3] at hSize
    omega
  have hOther {r : Fin n} (hr : r ∈ P) {T : Finset (Fin n)}
      (hTP : (T ∩ P).card = 2) (hrT : r ∉ T) : T ∩ P = P.erase r := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun he => hrT (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    · rw [card_erase_of_mem hr,hP3,hTP]
  have hNoPP (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ P) : ¬ Bare G x y := by
    intro hxy
    let Q : Finset (Fin n) := {x,y}
    have hQ : Q ⊆ P := insert_subset hx (singleton_subset_iff.mpr hy)
    have hRem : (P \ Q).card = 1 := by rw [card_sdiff_of_subset hQ,hP3,show Q.card = 2 from card_pair hxy.1.ne]
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (P \ Q).card by omega)
    obtain ⟨hrP,hrQ⟩ := mem_sdiff.mp hr
    obtain ⟨T,_,_,hTP,hrT,hInd,_,_⟩ := hnext r hrP
    have he := hOther hrP hTP hrT
    have hxT : x ∈ T ∩ P := he.symm ▸ mem_erase.mpr ⟨fun q => hrQ (q ▸ (by simp [Q] : x ∈ Q)),hx⟩
    have hyT : y ∈ T ∩ P := he.symm ▸ mem_erase.mpr ⟨fun q => hrQ (q ▸ (by simp [Q] : y ∈ Q)),hy⟩
    exact hInd x (mem_inter.mp hxT).1 y (mem_inter.mp hyT).1 hxy
  have hPA4 (x : Fin n) (hx : x ∈ P) : bareContacts G A x = 4 := by
    have hr := hP x hx
    rw [hsplit] at hr
    have hz : P.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hNoPP x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    rw [hz,card_empty,add_zero] at hr
    exact hr
  have hAP1 (a : Fin n) (ha : a ∈ A) : bareContacts G P a ≤ 1 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    obtain ⟨hxP,hax⟩ := mem_filter.mp hx
    obtain ⟨hyP,hay⟩ := mem_filter.mp hy
    obtain ⟨T,_,_,hTP,hxT,hInd,hKeep,_⟩ := hnext x hxP
    have he := hOther hxP hTP hxT
    have hyT : y ∈ T ∩ P := he.symm ▸ mem_erase.mpr ⟨Ne.symm hxy,hyP⟩
    have haT := hKeep a (mem_union_left _ ha) (hsymm hax)
    exact hInd a haT y (mem_inter.mp hyT).1 hay
  have hSum : (∑ x ∈ P, bareContacts G A x) = 12 := by
    calc
      _ = ∑ _x ∈ P, (4 : ℕ) := sum_congr rfl hPA4
      _ = _ := by rw [sum_const,smul_eq_mul,hP3]
  rw [sum_bareContacts_comm] at hSum
  have hBound := sum_le_sum hAP1
  rw [sum_const,smul_eq_mul,mul_one] at hBound
  omega

#print axioms no_four_spoke_highs_with_two_peer_successors
end Erdos151.Order67
