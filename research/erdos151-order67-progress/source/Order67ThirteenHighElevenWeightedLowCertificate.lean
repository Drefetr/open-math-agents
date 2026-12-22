import Order67ThirteenHighElevenLowCertificateRows
import Order67MaskPresenceBatch

/-! A signed certificate on the bare high graph bounds the demand on the 54 physical lows.
Each grade-nine root makes its own choice of genuine ordinary-local probe. -/
namespace Erdos151.Order67.RankElevenLowIncidence
open Finset SimpleGraph
open scoped Classical

def MaskAllowed (G : SimpleGraph Vertex) (H M : Vertices) : Prop :=
  M ⊆ H ∧ M.card ≤ 5 ∧ ∀ a ∈ M, ∀ b ∈ M, ¬ Bare G a b

def indicator (j : Vertex) (M : Vertices) : ℤ := if j ∈ M then 1 else 0

theorem mask_incidence_sum {G : SimpleGraph Vertex} {H R : Vertices} {j : Vertex} (hj : j ∈ H) :
    (∑ l ∈ R, indicator j (highMask G H l)) = (bareContacts G R j : ℤ) := by
  classical
  have hmem (l : Vertex) : j ∈ highMask G H l ↔ Bare G j l := by
    have hr {x y : Vertex} (h : Bare G x y) : Bare G y x :=
      ⟨h.1.symm,fun ⟨w,hw,hv⟩ => h.2 ⟨w,hv,hw⟩⟩
    exact ⟨fun h => hr (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hj,hr h⟩⟩
  simp only [indicator,hmem,← sum_filter,sum_const,nsmul_eq_mul,mul_one,bareContacts]

structure Weights where
  base : Vertex → ℕ
  credit : Vertex → ℤ
  pay : Vertex → Vertices → ℕ
  cap : ℕ

noncomputable def minSpokes (G : SimpleGraph Vertex) (H Y : Vertices) (j : Vertex) : ℕ :=
  (if j ∈ Y then 9 else 6) - bareContacts G H j

def Weights.Valid (w : Weights) (G : SimpleGraph Vertex) (H Y : Vertices) : Prop :=
  (∀ M, MaskAllowed G H M →
    (∑ j ∈ H, (w.base j : ℤ) * indicator j M) + (∑ i ∈ Y, (w.pay i M : ℤ)) ≤ w.cap) ∧
  ∀ i ∈ Y, ∀ S n, Feasible G H Y i S n →
    ∃ (β C : ℕ) (cost : Vertex → ℕ),
      (∀ j ∈ omitted H S i, cost j ≤ C) ∧
      w.credit i ≤ (β : ℤ) * (need G i S n : ℕ) -
        (∑ j ∈ omitted H S i, (cost j : ℤ) * ((2-bareContacts G S j : ℕ) : ℤ)) -
        (C : ℤ) * ((4*S.card-spent G H Y S i n : ℕ) : ℤ) ∧
      ∀ M, MaskAllowed G H M → i ∈ M → Disjoint M S →
        (β : ℤ) ≤ w.pay i M + ∑ j ∈ omitted H S i, (cost j : ℤ) * indicator j M

theorem original_weighted_low_budget {G : SimpleGraph Vertex}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Vertices).filter (fun z => 6 ≤ bareDegree G z)
    let Y := H.filter (fun z => bareDegree G z = 9)
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ w : Weights, w.Valid G H Y →
      (∑ j ∈ H, (w.base j : ℤ) * minSpokes G H Y j) + (∑ i ∈ Y, w.credit i) ≤ 54*(w.cap : ℤ) := by
  intro H Y hCap w hw
  let L := univ \ H
  have hH : H.card = 13 := hc
  have hLow (l : Vertex) (hl : l ∉ H) : bareDegree G l ≤ 5 := by
    by_contra! hBig
    exact hl (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hM (l : Vertex) (hl : l ∈ L) : MaskAllowed G H (highMask G H l) := by
    obtain ⟨h5,hI,_⟩ := actual_low_mask ctx (mem_sdiff.mp hl).2
    exact ⟨filter_subset _ _,h5,fun a ha b hb h => hI ha hb h.1.ne h.1⟩
  have hDeg (j : Vertex) (hj : j ∈ H) : (minSpokes G H Y j : ℤ) ≤
      ∑ l ∈ L, indicator j (highMask G H l) := by
    rw [mask_incidence_sum hj]
    apply Int.ofNat_le.mpr
    have hPart := bareContacts_partition (G := G) (I := univ) (H := H) j
    rw [univ_inter] at hPart
    change bareContacts G L j + bareContacts G H j = bareDegree G j at hPart
    have hb := (mem_filter.mp hj).2
    unfold minSpokes
    split <;> rename_i hy
    · have hg := (mem_filter.mp hy).2
      omega
    · omega
  have hCredit (i : Vertex) (hi : i ∈ Y) :
      w.credit i ≤ ∑ l ∈ L, (w.pay i (highMask G H l) : ℤ) := by
    obtain ⟨hiH,h9⟩ := mem_filter.mp hi
    obtain ⟨e,hF,hr,hs⟩ := actual_grade_nine_certificate_row ctx ha hCap h9
    let S := e.J ∩ H
    let R := retained G H e.J i
    let U := omitted H S i
    let n := e.J.card
    obtain ⟨β,C,cost,hC,hB,hP⟩ := hw.2 i hi S n hF
    have hRL : R ⊆ L := fun z hz => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp hz).1).2⟩
    apply hB.trans
    apply retained_score (R := R) (L := L) (U := U)
      (inc := fun j l => indicator j (highMask G H l))
      (extra := fun j => ((bareContacts G R j - (2-bareContacts G S j) : ℕ) : ℤ))
      hRL (by exact_mod_cast hr) (by positivity) (by positivity)
    · exact fun j hj => ⟨by positivity,by exact_mod_cast hC j hj⟩
    · intro l _; positivity
    · intro l hl
      exact hP _ (hM l (hRL hl)) (retained_mask_contains_root hiH hl)
        ((actual_low_mask ctx (mem_sdiff.mp (hRL hl)).2).2.2 e.J e.independent (mem_sdiff.mp (mem_filter.mp hl).1).1)
    · intro j hj
      have hjH := (mem_sdiff.mp (mem_erase.mp hj).2).1
      rw [mask_incidence_sum hjH]
      exact_mod_cast (show bareContacts G R j ≤ (2-bareContacts G S j) +
        (bareContacts G R j - (2-bareContacts G S j)) by omega)
    · intro j _; positivity
    · exact_mod_cast hs
  have hAll := incidence_budget (L := L) (H := H) (Y := Y)
    (α := fun j => (w.base j : ℤ)) (fun _ _ => by positivity) hDeg hCredit
    (fun l hl => hw.1 _ (hM l hl))
  have hL : L.card = 54 := by simp [L,card_sdiff_of_subset (subset_univ H),hH]
  rw [hL] at hAll
  exact hAll

#print axioms mask_incidence_sum
#print axioms original_weighted_low_budget

theorem original_strict_low_certificate_impossible {G : SimpleGraph Vertex}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Vertices).filter (fun z => 6 ≤ bareDegree G z)
    let Y := H.filter (fun z => bareDegree G z = 9)
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ w : Weights, w.Valid G H Y →
      54*(w.cap : ℤ) < (∑ j ∈ H, (w.base j : ℤ) * minSpokes G H Y j) + (∑ i ∈ Y, w.credit i) → False := by
  intro H Y h9 w hw hStrict
  exact (not_lt_of_ge (original_weighted_low_budget hG hc hn ha h9 w hw)) hStrict

#print axioms original_strict_low_certificate_impossible
end Erdos151.Order67.RankElevenLowIncidence
