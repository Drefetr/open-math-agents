import Order67ThirteenHighTwelveAfterIsolationLowCapacity
import Order67ThirteenHighElevenActualLowIncidence

/-! A low vertex cannot see too many vertices in an eight-vertex 2-regular leaf core
when every core row has at most one such contact.  The second theorem obtains that
column cap from actual endpoint supports. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open scoped Classical
open Erdos151.Order67

variable {G : SimpleGraph (Fin 67)}

theorem leaf_core_low_packing
    (F : Finset (Fin 67)) (l : Fin 67)
    (hF : F.card = 8)
    (hTwo : ∀ x ∈ F, (F.filter (Bare G x)).card = 2)
    (hColumn : ∀ x ∈ F, ((F.filter (Bare G l)).filter (Bare G x)).card ≤ 1) :
    (F.filter (Bare G l)).card ≤ 2 := by
  classical
  let B := F.filter (Bare G l)
  have hBInd : ∀ {b b' : Fin 67}, b ∈ B → b' ∈ B → Bare G b b' → False := by
    intro b b' hb hb' hbb'
    have hbl := (mem_filter.mp hb).2
    have hb'l := (mem_filter.mp hb').2
    exact hbb'.2 ⟨l, hbl.1, hb'l.1⟩
  have hNoB (x : Fin 67) (hx : x ∈ B) : bareContacts G B x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hne : ∃ b ∈ B, Bare G x b := by
      by_contra hn
      have hempty : B.filter (Bare G x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        exact hn ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
      change 0 < (B.filter (Bare G x)).card at hpos
      rw [hempty, card_empty] at hpos
      omega
    obtain ⟨b, hb, hxb⟩ := hne
    have hbEq := hBInd hb hx (by
      exact ⟨hxb.1.symm, fun ⟨w, hwb, hwx⟩ => hxb.2 ⟨w, hwx, hwb⟩⟩)
    exact hbEq
  have hColumnContacts (x : Fin 67) (hx : x ∈ F) :
      bareContacts G B x ≤ if x ∈ F \ B then 1 else 0 := by
    by_cases hxB : x ∈ B
    · simp [hxB, hNoB x hxB]
    · have h := hColumn x hx
      change (B.filter (Bare G x)).card ≤ 1 at h
      change (B.filter (Bare G x)).card ≤ if x ∈ F \ B then 1 else 0
      simp [mem_sdiff, hx, hxB]
      exact h
  have hSumBound := sum_le_sum hColumnContacts
  have hSumF : (∑ x ∈ F, bareContacts G B x) ≤ (F \ B).card := by
    calc
      (∑ x ∈ F, bareContacts G B x)
          ≤ ∑ x ∈ F, (if x ∈ F \ B then 1 else 0) := hSumBound
      _ = (F \ B).card := by
        rw [← sum_filter]
        have hfilter : F.filter (fun x => x ∈ F \ B) = F \ B := by
          ext x
          simp [mem_sdiff]
        rw [hfilter]
        simp
  have hSumB : (∑ x ∈ B, bareContacts G F x) = 2 * B.card := by
    rw [show (∑ x ∈ B, bareContacts G F x) = ∑ x ∈ B, (F.filter (Bare G x)).card by rfl]
    rw [Finset.sum_congr rfl (fun x hx => by rw [hTwo x (mem_filter.mp hx).1])]
    simp [Nat.mul_comm]
  have hSwap := sum_bareContacts_comm (G := G) F B
  have hCard : B.card + (F \ B).card = F.card := by
    have := card_sdiff_add_card_inter F B
    have hInter : F ∩ B = B := inter_eq_right.mpr (filter_subset _ _)
    rw [hInter] at this
    omega
  have hBound : 2 * B.card ≤ (F \ B).card := by
    calc
      2 * B.card = ∑ x ∈ B, bareContacts G F x := hSumB.symm
      _ = ∑ x ∈ F, bareContacts G B x := hSwap.symm
      _ ≤ (F \ B).card := hSumF
  change B.card ≤ 2
  omega

theorem leaf_core_low_column_cap_of_endpoint_supports
    {H F : Finset (Fin 67)} {l u : Fin 67}
    (hF : F.card = 8)
    (hFHigh : F ⊆ H)
    (hTwo : ∀ x ∈ F, (F.filter (Bare G x)).card = 2)
    (hl : l ∈ ElevenHighThirteen.lows H)
    (hMark : u ∈ Erdos151.Order67.RankElevenLowIncidence.highMask G H l)
    (huNotF : u ∉ F)
    (hSupport : ∀ x ∈ F, ∃ e : Erdos151.Order67.LocalEndpoint.Endpoint G H (ManyHigh.bareRow G x),
      e.lowExcess = 0 ∧ u ∈ e.J ∧ F.filter (Bare G x) ⊆ e.J) :
    (∀ x ∈ F, ((F.filter (Bare G l)).filter (Bare G x)).card ≤ 1) ∧
      (F.filter (Bare G l)).card ≤ 2 := by
  have hColumn : ∀ x ∈ F, ((F.filter (Bare G l)).filter (Bare G x)).card ≤ 1 := by
    intro x hx
    obtain ⟨e, hEx, huJ, hRows⟩ := hSupport x hx
    by_contra hNot
    have hAtLeast : 2 ≤ ((F.filter (Bare G l)).filter (Bare G x)).card := by omega
    obtain ⟨b, b2, hb, hb2, hne⟩ := Finset.one_lt_card_iff.mp
      (by omega : 1 < ((F.filter (Bare G l)).filter (Bare G x)).card)
    have hbB : b ∈ F.filter (Bare G l) := (mem_filter.mp hb).1
    have hbX : Bare G x b := (mem_filter.mp hb).2
    have hb2B : b2 ∈ F.filter (Bare G l) := (mem_filter.mp hb2).1
    have hb2X : Bare G x b2 := (mem_filter.mp hb2).2
    let S := e.J ∩ H
    have huS : u ∈ S.filter (Bare G l) := by
      apply mem_filter.mpr
      refine ⟨mem_inter.mpr ⟨huJ, (mem_filter.mp hMark).1⟩, ?_⟩
      exact (mem_filter.mp hMark).2
    have hbS : b ∈ S.filter (Bare G l) := by
      apply mem_filter.mpr
      have hbRow : b ∈ F.filter (Bare G x) := mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
      refine ⟨mem_inter.mpr ⟨hRows hbRow, hFHigh (mem_filter.mp (mem_filter.mp hb).1).1⟩, ?_⟩
      exact (mem_filter.mp hbB).2
    have hb2S : b2 ∈ S.filter (Bare G l) := by
      apply mem_filter.mpr
      have hb2Row : b2 ∈ F.filter (Bare G x) := mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hb2).1).1, (mem_filter.mp hb2).2⟩
      refine ⟨mem_inter.mpr ⟨hRows hb2Row, hFHigh (mem_filter.mp (mem_filter.mp hb2).1).1⟩, ?_⟩
      exact (mem_filter.mp hb2B).2
    have hUb : u ≠ b := fun heq => huNotF (heq ▸ (mem_filter.mp hbB).1)
    have hUb2 : u ≠ b2 := fun heq => huNotF (heq ▸ (mem_filter.mp hb2B).1)
    have hBne : b ≠ b2 := by
      intro heq
      exact hne heq
    have hThree : ({u, b, b2} : Finset (Fin 67)) ⊆ S.filter (Bare G l) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact huS
      · exact hbS
      · exact hb2S
    have hCard3 : ({u, b, b2} : Finset (Fin 67)).card = 3 := by
      simp [hUb, hUb2, hBne]
    have hCapacity := e.selected_high_low_capacity hEx hl
    have hContra := (card_le_card hThree).trans hCapacity
    rw [hCard3] at hContra
    omega
  exact ⟨hColumn, leaf_core_low_packing F l hF hTwo hColumn⟩

#print axioms leaf_core_low_packing
#print axioms leaf_core_low_column_cap_of_endpoint_supports

end Erdos151.Order67.AfterIsolation
