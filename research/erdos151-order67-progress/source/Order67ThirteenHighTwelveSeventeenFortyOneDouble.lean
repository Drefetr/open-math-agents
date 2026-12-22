import Order67ThirteenHighTwelveSeventeenFortyOneContacts

/-! A unique exterior vertex meeting two of the degree-four vertices is impossible. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

theorem forty_one_cannot_have_one_double (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    (hOne : ((exterior B).filter (fun x => lowContacts B x = 2)).card = 1) : False := by
  let E := exterior B
  let L := degreeFour B
  let K := E.filter (fun x => lowContacts B x = 2)
  obtain ⟨v,hV⟩ := card_eq_one.mp (show K.card = 1 from hOne)
  have hvK : v ∈ K := hV ▸ mem_singleton_self _
  obtain ⟨hvE,hv2⟩ := mem_filter.mp hvK
  have hvL : v ∉ L := (mem_sdiff.mp hvE).2
  obtain ⟨z,z',hzz,hPair⟩ := card_eq_two.mp (show (L.filter (B.Adj v)).card = 2 from hv2)
  have hzMem : z ∈ L.filter (B.Adj v) := hPair ▸ mem_insert_self _ _
  have hz'Mem : z' ∈ L.filter (B.Adj v) := hPair ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hz,hvz⟩ := mem_filter.mp hzMem
  obtain ⟨hz',hvz'⟩ := mem_filter.mp hz'Mem
  let A := E.filter (B.Adj z)
  have hA : A.card = 2 := h.low_two_exterior_neighbors he hz
  have hvA : v ∈ A := mem_filter.mpr ⟨hvE,hvz.symm⟩
  obtain ⟨w,hwA,hwv⟩ : ∃ w ∈ A, w ≠ v := by
    by_contra! hNone
    have hs : A ⊆ {v} := fun x hx => mem_singleton.mpr (hNone x hx)
    have hh := card_le_card hs
    simp only [hA,card_singleton] at hh
    omega
  have hW : ({v,w} : Finset (Fin 17)) = A :=
    eq_of_subset_of_card_le (insert_subset hvA (singleton_subset_iff.mpr hwA)) (by simp [hA,hwv.symm])
  obtain ⟨hwE,hzw⟩ := mem_filter.mp hwA
  have hwL : w ∉ L := (mem_sdiff.mp hwE).2
  have hOneLow (t : Fin 17) (ht : t ∈ L) (hwt : B.Adj w t) : t = z := by
    by_contra hn
    have hs : ({t,z} : Finset (Fin 17)) ⊆ L.filter (B.Adj w) :=
      insert_subset (mem_filter.mpr ⟨ht,hwt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,hzw.symm⟩))
    have hh := card_le_card hs
    change _ ≤ lowContacts B w at hh
    rw [show ({t,z} : Finset (Fin 17)).card = 2 by simp [hn]] at hh
    have hw2 := Nat.le_antisymm (h.exterior_low_contacts_at_most_two he w) hh
    have hwK : w ∈ K := mem_filter.mpr ⟨hwE,hw2⟩
    exact hwv (mem_singleton.mp (hV ▸ hwK))
  obtain ⟨t,htz,htw⟩ : ∃ t, B.Adj t z ∧ B.Adj t w := by
    by_contra hn
    exact h.degree_four_has_no_bare_edges (mem_filter.mp hz).2 w ⟨hzw,hn⟩
  have htE : t ∈ E := mem_sdiff.mpr ⟨mem_univ _,fun htL => htz.ne (hOneLow t htL htw.symm)⟩
  have htA : t ∈ A := mem_filter.mpr ⟨htE,htz.symm⟩
  have htv : t = v := by
    rw [← hW] at htA
    exact (mem_insert.mp htA).resolve_right (fun h => htw.ne (mem_singleton.mp h))
  subst t
  have hzz' := (h.forty_one_low_triangle he).1 hz hz' hzz
  have ht1 : B.IsNClique 3 ({v,z,z'} : Finset (Fin 17)) :=
    is3Clique_iff.mpr ⟨v,z,z',hvz,hvz',hzz',rfl⟩
  have ht2 : B.IsNClique 3 ({v,z,w} : Finset (Fin 17)) :=
    is3Clique_iff.mpr ⟨v,z,w,hvz,htw,hzw,rfl⟩
  have hEq := (h.forty_one_outside_unique_triangle he hvL).unique
    (show B.IsNClique 3 _ ∧ v ∈ ({v,z,w} : Finset (Fin 17)) from ⟨ht2,by simp⟩)
    (show B.IsNClique 3 _ ∧ v ∈ ({v,z,z'} : Finset (Fin 17)) from ⟨ht1,by simp⟩)
  have hw : w ∈ ({v,z,z'} : Finset (Fin 17)) := hEq ▸ (show w ∈ ({v,z,w} : Finset (Fin 17)) by simp)
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with h | h | h
  · exact hwv h
  · exact hwL (h ▸ hz)
  · exact hwL (h ▸ hz')

#print axioms forty_one_cannot_have_one_double
end Erdos151.Order67.SafeFiveSeventeen
