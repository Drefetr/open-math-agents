import Order67BarePacking

/-! Charging mandatory shared bare lows to discarded source anchors. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem reverse_bare_coverage {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩

open Classical in
/-- Each partner needs a bare low shared with the source center. A shared
low cannot be retained: either the partner is selected in the independent
source row, or it has no bare contacts to selected lows. An exact receiver
choosing both the center and every partner permits at most one partner per
discarded low. The contact-count sum therefore bounds the partners by the
number of discarded old lows. The receiver's two-contact caps and the
shared-low existence are explicit ambient graph inputs. -/
theorem ordinary_discarded_low_partner_coverage
    (L S H R P : Finset (Fin n)) (center : Fin n)
    (hLow : Disjoint L H) (hSourceIndependent : G.IsIndepSet S)
    (hOld : ∀ l ∈ L, Bare G center l)
    (hPartner : ∀ y ∈ P, y ∈ S ∨ bareContacts G (S \ H) y = 0)
    (hShared : ∀ y ∈ P, ∃ l ∈ L, Bare G y l)
    (hCenter : center ∈ R) (hCenterOut : center ∉ P) (hPS : P ⊆ R)
    (hReceiverCap : ∀ l ∈ L \ S, bareContacts G R l ≤ 2) :
    P.card ≤ (L \ S).card := by
  have hWitness (y : Fin n) (hy : y ∈ P) :
      ∃ l ∈ L \ S, Bare G y l := by
    obtain ⟨l, hlL, hyl⟩ := hShared y hy
    have hlNotS : l ∉ S := by
      intro hlS
      rcases hPartner y hy with hyS | hyZero
      · exact hSourceIndependent hyS hlS hyl.1.ne hyl.1
      · have hlH : l ∉ H := fun hlH => (Finset.disjoint_left.mp hLow) hlL hlH
        have hlContact : l ∈ (S \ H).filter (Bare G y) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlS, hlH⟩, hyl⟩
        have hPos : 0 < bareContacts G (S \ H) y := card_pos.mpr ⟨l, hlContact⟩
        omega
    exact ⟨l, mem_sdiff.mpr ⟨hlL, hlNotS⟩, hyl⟩
  have hLower : P.card ≤ ∑ y ∈ P, bareContacts G (L \ S) y := by
    calc
      P.card = ∑ _ ∈ P, (1 : Nat) := by simp
      _ ≤ ∑ y ∈ P, bareContacts G (L \ S) y := by
        apply sum_le_sum
        intro y hy
        obtain ⟨l, hl, hyl⟩ := hWitness y hy
        exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hyl⟩⟩
  have hAtMostOne (l : Fin n) (hl : l ∈ L \ S) : bareContacts G P l ≤ 1 := by
    let contacts := P.filter (Bare G l)
    have hCenterBare : Bare G l center := reverse_bare_coverage (hOld l (mem_sdiff.mp hl).1)
    have hSub : insert center contacts ⊆ R.filter (Bare G l) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hCenter, hCenterBare⟩
      · obtain ⟨hxP, hlx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hPS hxP, hlx⟩
    have hOut : center ∉ contacts := fun hh => hCenterOut (mem_filter.mp hh).1
    have hCount := card_le_card hSub
    rw [card_insert_of_notMem hOut] at hCount
    have hCap := hReceiverCap l hl
    change contacts.card + 1 ≤ bareContacts G R l at hCount
    change contacts.card ≤ 1
    omega
  rw [sum_bareContacts_comm] at hLower
  have hUpper : (∑ l ∈ L \ S, bareContacts G P l) ≤ (L \ S).card := by
    calc
      (∑ l ∈ L \ S, bareContacts G P l) ≤ ∑ _ ∈ L \ S, (1 : Nat) :=
        sum_le_sum hAtMostOne
      _ = (L \ S).card := by simp
  omega

open Classical in
/-- Two exact receivers provide a two-colour version of the coverage bound.
The groups need not be disjoint: each is charged separately. -/
theorem ordinary_discarded_low_two_receivers_coverage
    (L S H R₁ R₂ P₁ P₂ : Finset (Fin n)) (center : Fin n)
    (hLow : Disjoint L H) (hSourceIndependent : G.IsIndepSet S)
    (hOld : ∀ l ∈ L, Bare G center l)
    (hPartner : ∀ y ∈ P₁ ∪ P₂, y ∈ S ∨ bareContacts G (S \ H) y = 0)
    (hShared : ∀ y ∈ P₁ ∪ P₂, ∃ l ∈ L, Bare G y l)
    (hCenter₁ : center ∈ R₁) (hCenter₂ : center ∈ R₂)
    (hCenterOut₁ : center ∉ P₁) (hCenterOut₂ : center ∉ P₂)
    (hPS₁ : P₁ ⊆ R₁) (hPS₂ : P₂ ⊆ R₂)
    (hCap₁ : ∀ l ∈ L \ S, bareContacts G R₁ l ≤ 2)
    (hCap₂ : ∀ l ∈ L \ S, bareContacts G R₂ l ≤ 2) :
    P₁.card + P₂.card ≤ 2 * (L \ S).card := by
  have h₁ := ordinary_discarded_low_partner_coverage L S H R₁ P₁ center hLow
    hSourceIndependent hOld (fun y hy => hPartner y (mem_union_left _ hy))
    (fun y hy => hShared y (mem_union_left _ hy)) hCenter₁ hCenterOut₁ hPS₁ hCap₁
  have h₂ := ordinary_discarded_low_partner_coverage L S H R₂ P₂ center hLow
    hSourceIndependent hOld (fun y hy => hPartner y (mem_union_right _ hy))
    (fun y hy => hShared y (mem_union_right _ hy)) hCenter₂ hCenterOut₂ hPS₂ hCap₂
  omega

end Erdos151.Order67
