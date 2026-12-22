import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Exact crossing constraints for the two paired eight-spoke highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A four-set and a six-set cannot each meet the other exactly twice per vertex. -/
theorem exact_four_six_bare_crossings_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)} (S T : Finset (Fin n))
    (hS : S.card = 4) (hT : T.card = 6)
    (hST : ∀ x ∈ S, bareContacts G T x = 2)
    (hTS : ∀ x ∈ T, bareContacts G S x = 2) : False := by
  have hCount := sum_bareContacts_comm (G := G) S T
  have hCountS : (∑ x ∈ S, bareContacts G T x) = 8 := by
    rw [show (∑ x ∈ S, bareContacts G T x) = ∑ _x ∈ S, (2 : Nat) from sum_congr rfl hST]
    simp [hS]
  have hCountT : (∑ x ∈ T, bareContacts G S x) = 12 := by
    rw [show (∑ x ∈ T, bareContacts G S x) = ∑ _x ∈ T, (2 : Nat) from sum_congr rfl hTS]
    simp [hT]
  omega

open Classical in
/-- In a twelve-set, two independent four-sets with crossing degree two
and overlap at most two are disjoint if each selected vertex has degree four.
Each exterior vertex then has at least four neighbors in the twelve-set. -/
theorem two_exact_four_supports_disjoint_and_exterior_degree
    {n : Nat} {G : SimpleGraph (Fin n)} (W S T : Finset (Fin n))
    (hW : W.card = 12) (hS : S.card = 4) (hT : T.card = 4)
    (hSW : S ⊆ W) (hTW : T ⊆ W) (hOverlap : (S ∩ T).card ≤ 2)
    (hSInd : G.IsIndepSet S)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ S ∪ T, (W.filter (G.Adj x)).card = 4)
    (hCrossS : ∀ x ∈ W \ S, (S.filter (G.Adj x)).card = 2)
    (hCrossT : ∀ x ∈ W \ T, (T.filter (G.Adj x)).card = 2) :
    Disjoint S T ∧
      ∀ x ∈ W \ (S ∪ T), 4 ≤ (W.filter (G.Adj x)).card := by
  let A := S \ T
  let B := T \ S
  let C := S ∩ T
  let E := W \ (S ∪ T)
  have hCMax : C.card ≤ 2 := hOverlap
  have hCardA : A.card + C.card = 4 := by
    have hs := card_inter_add_card_sdiff S T
    change C.card + A.card = S.card at hs
    omega
  have hCardB : B.card + C.card = 4 := by
    have ht := card_inter_add_card_sdiff T S
    rw [inter_comm T S] at ht
    change C.card + B.card = T.card at ht
    omega
  have hCardE : E.card = 4 + C.card := by
    have hUnion := card_union_add_card_inter S T
    have hOff := card_sdiff_add_card_eq_card (union_subset hSW hTW)
    change (S ∪ T).card + C.card = S.card + T.card at hUnion
    change E.card + (S ∪ T).card = W.card at hOff
    omega
  have hDis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro u huS huT
    have huC : u ∈ C := mem_inter.mpr ⟨huS, huT⟩
    have hNonempty : 0 < C.card := card_pos.mpr ⟨u, huC⟩
    have huDeg := hDegree u (mem_union_left _ huS)
    have hMissing : ∃ x ∈ E, ¬ G.Adj u x := by
      by_contra hNone
      have hSub : E ⊆ W.filter (G.Adj u) := by
        intro e he
        exact mem_filter.mpr ⟨(mem_sdiff.mp he).1, by
          by_contra hNot
          exact hNone ⟨e, he, hNot⟩⟩
      have hBound := card_le_card hSub
      omega
    obtain ⟨e, heE, hue⟩ := hMissing
    have heW := (mem_sdiff.mp heE).1
    have heNotS : e ∉ S := fun he => (mem_sdiff.mp heE).2 (mem_union_left _ he)
    have heNotT : e ∉ T := fun he => (mem_sdiff.mp heE).2 (mem_union_right _ he)
    have hAff := hCrossS e (mem_sdiff.mpr ⟨heW, heNotS⟩)
    have hBff := hCrossT e (mem_sdiff.mpr ⟨heW, heNotT⟩)
    have hSubS : C.filter (G.Adj e) ⊆ S.filter (G.Adj e) :=
      filter_subset_filter _ inter_subset_left
    have hSubT : C.filter (G.Adj e) ⊆ T.filter (G.Adj e) :=
      filter_subset_filter _ inter_subset_right
    have hFCard : (C.filter (G.Adj e)).card < C.card := by
      apply card_lt_card
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _, ?_⟩
      intro heq
      have hMem : u ∈ C.filter (G.Adj e) := by
        rw [heq]
        exact huC
      exact hue (mem_filter.mp hMem).2.symm
    have hEqA : S.filter (G.Adj e) \ C.filter (G.Adj e) = A.filter (G.Adj e) := by
      ext x
      simp only [A, C, mem_filter, mem_sdiff, mem_inter]
      tauto
    have hEqB : T.filter (G.Adj e) \ C.filter (G.Adj e) = B.filter (G.Adj e) := by
      ext x
      simp only [B, C, mem_filter, mem_sdiff, mem_inter]
      tauto
    have hAffSplit := card_sdiff_add_card_eq_card hSubS
    have hBffSplit := card_sdiff_add_card_eq_card hSubT
    rw [hEqA, hAff] at hAffSplit
    rw [hEqB, hBff] at hBffSplit
    obtain ⟨a, ha⟩ : (A.filter (G.Adj e)).Nonempty := card_pos.mp (by omega)
    obtain ⟨haA, hea⟩ := mem_filter.mp ha
    have haS := (mem_sdiff.mp haA).1
    have haNotT := (mem_sdiff.mp haA).2
    have hCrossA := hCrossT a (mem_sdiff.mpr ⟨hSW haS, haNotT⟩)
    have hAcross : T.filter (G.Adj a) = B.filter (G.Adj a) := by
      ext y
      simp only [B, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hyT, hay⟩
        exact ⟨⟨hyT, fun hyS => hSInd haS hyS hay.ne hay⟩, hay⟩
      · rintro ⟨⟨hyT, _⟩, hay⟩
        exact ⟨hyT, hay⟩
    rw [hAcross] at hCrossA
    have hMeet : (B.filter (G.Adj a) ∩ B.filter (G.Adj e)).Nonempty := by
      by_contra hEmpty
      have hSep : Disjoint (B.filter (G.Adj a)) (B.filter (G.Adj e)) := by
        apply Finset.disjoint_left.mpr
        intro b hbA hbE
        exact hEmpty ⟨b, mem_inter.mpr ⟨hbA, hbE⟩⟩
      have hUnionSub : B.filter (G.Adj a) ∪ B.filter (G.Adj e) ⊆ B :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have hFits := card_le_card hUnionSub
      rw [card_union_of_disjoint hSep, hCrossA] at hFits
      omega
    obtain ⟨b, hb⟩ := hMeet
    exact hTriangle e a b hea (mem_filter.mp (mem_inter.mp hb).1).2
      (mem_filter.mp (mem_inter.mp hb).2).2
  refine ⟨hDis, ?_⟩
  intro x hxE
  have hxW := (mem_sdiff.mp hxE).1
  have hxNotS : x ∉ S := fun hx => (mem_sdiff.mp hxE).2 (mem_union_left _ hx)
  have hxNotT : x ∉ T := fun hx => (mem_sdiff.mp hxE).2 (mem_union_right _ hx)
  have hSCount := hCrossS x (mem_sdiff.mpr ⟨hxW, hxNotS⟩)
  have hTCount := hCrossT x (mem_sdiff.mpr ⟨hxW, hxNotT⟩)
  have hSub : S.filter (G.Adj x) ∪ T.filter (G.Adj x) ⊆ W.filter (G.Adj x) :=
    union_subset (filter_subset_filter _ hSW) (filter_subset_filter _ hTW)
  have hSep : Disjoint (S.filter (G.Adj x)) (T.filter (G.Adj x)) :=
    hDis.mono (filter_subset _ _) (filter_subset _ _)
  have hBound := card_le_card hSub
  rw [card_union_of_disjoint hSep, hSCount, hTCount] at hBound
  exact hBound

end Erdos151.Order67
