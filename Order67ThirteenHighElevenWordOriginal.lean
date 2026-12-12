import Order67ThirteenHighElevenWordWeights
import Order67ThirteenHighElevenWordGeometry

/-! A fully covered labelled certificate supplies weights on the actual vertices and low masks. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open RankTwelveSupport (RowsFor encodeRow_lt setWord setWord_test)
open RankElevenLowIncidence (Weights omitted need spent indicator)
open RankTenJoint (selectedLabels)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H Y : Finset (Fin 67)} {c : Certificate}
variable {e : Fin 13 ↪ Fin 67} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]

theorem from_checked_words_valid (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hRows : RowsFor (fun i => row c.graph i) F)
    (hY : c.nines = setWord (selectedLabels e Y)) (hYH : Y ⊆ H)
    (hWeights : weightsOK c = true) (hDistinct : distinctCosts c)
    (hCov : ∀ s < 8192, rowsCover c s = true) (hMask : ∀ m < 8192, lowMaskOK c m = true) :
    (toWeights e c).Valid G H Y := by
  constructor
  · intro M hm
    rw [original_low_score hImage hYH hY]
    exact_mod_cast physical_mask_word hImage hAdj hRows hm hMask
  intro x hx S n hf
  have hxH := hYH hx
  rw [← hImage] at hxH
  obtain ⟨i,_,rfl⟩ := mem_map.mp hxH
  let A := selectedLabels e S
  let s := setWord A
  let O := (univ \ A).erase i
  have hi9 : c.nines.testBit i.val = true :=
    hY ▸ (setWord_test _ _).mpr (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hSH := hf.1
  obtain ⟨hind,hr⟩ := original_row_allowed hImage hAdj hRows hY hYH i n hf
  obtain ⟨p,_,_,_,hb,hc,hpay⟩ := word_row_payments i.isLt hi9 hWeights hDistinct
    (hCov s (encodeRow_lt _)) hind hf.2.2.2.2.1 hr
  let k := p.costs.foldl (fun t v => max t v.2) 0
  let cost := fromLabels e (fun j => sparseCost p.costs j.val) 0
  have he (j : Fin 13) : cost (e j) = sparseCost p.costs j.val :=
    fromLabels_apply e (fun j => sparseCost p.costs j.val) 0 j
  have ho : O.map e = omitted H S (e i) := by
    change ((univ \ A).erase i).map e = _
    rw [map_erase,Finset.map_sdiff,hImage,show A.map e = S from labels_map_of_subset hImage hSH]
    rfl
  have hov : O.map Fin.valEmbedding = outsideLabels s i.val := outside_labels_map e S i
  obtain ⟨hD,hCard,hNeed,hSpent⟩ := original_row_geometry hImage hAdj hRows hY hYH i n hSH
  change ∀ j : Fin 13, contacts c s j.val = bareContacts G S (e j) at hD
  change pop13 s = S.card at hCard
  change retainedCount c s i.val n = need G (e i) S n at hNeed
  change allowance c s i.val n = spent G H Y S (e i) n at hSpent
  have hCredit : (toWeights e c).credit (e i) = c.credit i := fromLabels_apply e (fun j => c.credit j) 0 i
  refine ⟨p.beta,k,cost,?_,?_,?_⟩
  · intro z hz
    rw [← ho] at hz
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    rw [he]
    exact hb j.val
  · change c.credit i.val ≤ (Int.ofNat _) - (∑ j ∈ outsideLabels s i.val, _ : ℕ) - (_ : ℕ) at hc
    rw [← hov,sum_map] at hc
    rw [hCredit,← ho,sum_map]
    simpa only [Fin.valEmbedding_apply,hD,hCard,hNeed,hSpent,he,Int.ofNat_eq_natCast,
      Nat.cast_mul,Nat.cast_sum,k] using hc
  · intro M _ hiM hd
    let m := setWord (selectedLabels e M)
    have hiM' : m.testBit i.val = true := (setWord_test _ _).mpr (mem_filter.mpr ⟨mem_univ _,hiM⟩)
    have h := hpay m hiM' (projected_words_disjoint e hd)
    have hh : (toWeights e c).pay (e i) M = pay c i.val m :=
      fromLabels_apply e (fun j => pay c j m) 0 i
    change p.beta ≤ pay c i.val m + ∑ j ∈ outsideLabels s i.val, _ at h
    rw [← hov,sum_map] at h
    rw [hh,← ho,sum_map]
    have hAt (j : Fin 13) : m.testBit j.val = true ↔ e j ∈ M := by simp [m,setWord_test,selectedLabels]
    have hz := Int.ofNat_le.mpr h
    simpa only [Fin.valEmbedding_apply,Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero,hAt,indicator,he] using hz

theorem original_strict_word_certificate_impossible (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let Y := H.filter fun z => bareDegree G z = 9
    (∀ z ∈ H, bareDegree G z ≤ 9) → univ.map e = H →
    (∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) → RowsFor (fun i => row c.graph i) F →
    c.nines = setWord (selectedLabels e Y) → weightsOK c = true → distinctCosts c →
    (∀ s < 8192, rowsCover c s = true) → (∀ m < 8192, lowMaskOK c m = true) →
    54 * (c.cap : ℤ) < lowerScore c → False := by
  intro H Y h9 hImg hAdj hRows hY hw hd hCov hMask hs
  have hYH : Y ⊆ H := filter_subset _ _
  apply RankElevenLowIncidence.original_strict_low_certificate_impossible hG hc hn ha h9 (toWeights e c)
    (from_checked_words_valid hImg hAdj hRows hY hYH hw hd hCov hMask)
  rw [original_lower_score hImg hAdj hRows hYH hY]
  exact hs

#print axioms from_checked_words_valid
#print axioms original_strict_word_certificate_impossible
end Erdos151.Order67.RankElevenLowWord
