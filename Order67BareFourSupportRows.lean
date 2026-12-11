import Order67BareFourSupportCounts

/-! Only the empty marked support can have three omitted bare neighbours. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem bare_four_support_low_residual_rows
    {G : SimpleGraph (Fin 67)} {S P T : Finset (Fin 67)}
    (hS : S.card = 4) (hP : P.card = 2) (hPS : P ⊆ S) (hT : T.card = 7)
    (hPRows : ∀ p ∈ P, bareContacts G T p = 5)
    (hARows : ∀ a ∈ S \ P, bareContacts G T a ≤ 2)
    (hSupport : ∀ x ∈ T, bareContacts G S x = 2) :
    (∀ x ∈ T, 0 < bareContacts G P x → bareContacts G T x ≤ 2) ∧
      (∀ x ∈ T, bareContacts G P x = 0 → ∀ y ∈ T, Bare G x y → bareContacts G P y = 2) := by
  let N := T.filter (fun x => bareContacts G P x = 0)
  obtain ⟨_,_,hN2⟩ := bare_four_support_full_empty_counts hP hT hPRows
  change N.card ≤ 2 at hN2
  have hPart (x : Fin 67) : bareContacts G (S \ P) x + bareContacts G P x = bareContacts G S x := by
    have hh := bareContacts_partition (G := G) (I := S) (H := P) x
    rwa [inter_eq_right.mpr hPS] at hh
  have hBound (x : Fin 67) : bareContacts G P x ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq hP
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  constructor
  · intro x hx hPos
    by_cases h2 : bareContacts G P x = 2
    · have hPFull : P.filter (Bare G x) = P :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP]; exact h2.ge)
      have hSub : T.filter (Bare G x) ⊆ N := by
        intro y hy
        obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
        have hEmpty : P.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
          have haP : a ∈ P := (mem_filter.mp ha).1
          have haX : a ∈ P.filter (Bare G x) := hPFull.symm ▸ haP
          hxy.2 ⟨a,(mem_filter.mp haX).2.1.symm,(mem_filter.mp ha).2.1.symm⟩
        exact mem_filter.mpr ⟨hyT,by simp [bareContacts,hEmpty]⟩
      exact (card_le_card hSub).trans hN2
    · have hxP1 : bareContacts G P x = 1 := by have := hBound x; omega
      have hh := hPart x
      rw [hSupport x hx,hxP1] at hh
      have hA1 : bareContacts G (S \ P) x = 1 := by omega
      have hA2 : (S \ P).card = 2 := by rw [card_sdiff_of_subset hPS,hS,hP]
      obtain ⟨a,ha,hxa⟩ : ∃ a ∈ S \ P, ¬Bare G x a := by
        by_contra! h
        have he : (S \ P).filter (Bare G x) = S \ P := filter_eq_self.mpr h
        have he' := congrArg card he
        change bareContacts G (S \ P) x = _ at he'
        omega
      have hSub : T.filter (Bare G x) ⊆ T.filter (Bare G a) := by
        intro y hy
        obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
        have hY := bare_edge_complementary_two_supports hS (hSupport x hx) (hSupport y hyT) hxy
        have haY : a ∈ S.filter (Bare G y) := hY.symm ▸
          mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun h => hxa (mem_filter.mp h).2⟩
        exact mem_filter.mpr ⟨hyT,hSym (mem_filter.mp haY).2⟩
      exact (card_le_card hSub).trans (hARows a ha)
  · intro x hx hx0 y hy hxy
    have hY := bare_edge_complementary_two_supports hS (hSupport x hx) (hSupport y hy) hxy
    have hEmpty : P.filter (Bare G x) = ∅ := card_eq_zero.mp hx0
    have hPFull : P.filter (Bare G y) = P := filter_eq_self.mpr fun a ha => by
      have hn : a ∉ S.filter (Bare G x) := by
        intro hm
        have he : a ∈ P.filter (Bare G x) := mem_filter.mpr ⟨ha,(mem_filter.mp hm).2⟩
        rw [hEmpty] at he
        exact notMem_empty _ he
      have haY : a ∈ S.filter (Bare G y) := hY.symm ▸ mem_sdiff.mpr ⟨hPS ha,hn⟩
      exact (mem_filter.mp haY).2
    change (P.filter (Bare G y)).card = 2
    rw [hPFull,hP]

#print axioms bare_four_support_low_residual_rows
end Erdos151.Order67
