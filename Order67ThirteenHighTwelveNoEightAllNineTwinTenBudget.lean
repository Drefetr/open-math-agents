import Order67ThirteenHighTwelveNoEightAllNineHighColumns
import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain

/-! A twin consumes the entire off-centre contact excess at a six-spoke ten terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_all_nine_twin_ten_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {d e : Fin 67}
    (ctx : ManyHigh.Context G H) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hdH : d ∈ H) (hd6 : spokes G H d = 6) (hed : e ≠ d)
    (hTwin : H.filter (Bare G e) = H.filter (Bare G d))
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) (hChain : EnlargementChain (bareRow G d) I 1) :
    (I ∩ H).card = 5 ∧ (bareRow G d ∩ H) ⊆ I ∧ e ∉ I ∧ bareContacts G I e = 3 ∧
      (∀ q ∉ I, q ≠ d → q ≠ e → bareContacts G I q ≤ 2) := by
  let X := bareRow G d ∩ H
  let S := I ∩ H
  let O := univ \ I
  let E := fun v => bareContacts G I v - 2
  have hX3 : X.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) d).1
    change X.card + spokes G H d = bareDegree G d at h
    rw [hB d hdH, hd6] at h
    omega
  have hdI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) d)
  have hdO : d ∈ O := mem_sdiff.mpr ⟨mem_univ _, hdI⟩
  have hEx := single_le_sum (s := O) (f := E) (fun _ _ => Nat.zero_le _) hdO
  have hd6E : 6 ≤ E d := by dsimp [E]; omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + ∑ v ∈ O, E v at hRaw
  have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9)
    (fun v hv => (hB v (mem_inter.mp hv).2).le)
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 9 * S.card at hCap
  have hCard : (I \ H).card + S.card = 10 := (card_sdiff_add_card_inter I H).trans hI10
  change S.card ≤ 5 at hWidth
  have hS5 : S.card = 5 := by omega
  have hSum7 : (∑ v ∈ O, E v) ≤ 7 := by omega
  have hKeep : X ⊆ I := (enlargement_chain_of_full_high_gain (H := H) hChain
    (by change S.card = X.card + 2 * 1; omega)).1
  have hAll : X ⊆ I.filter (Bare G e) := by
    intro v hv
    obtain ⟨hvD, hvH⟩ := mem_inter.mp hv
    have he : v ∈ H.filter (Bare G d) := mem_filter.mpr ⟨hvH, (mem_filter.mp hvD).2⟩
    exact mem_filter.mpr ⟨hKeep hv, (mem_filter.mp (hTwin.symm ▸ he)).2⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card from hX3.symm ▸ (by decide : 0 < 3))
  have hex := (mem_filter.mp (hAll hx)).2
  have heI : e ∉ I := fun h => hI h (hKeep hx) hex.1.ne hex.1
  have he3 : 3 ≤ bareContacts G I e := by
    have hc := card_le_card hAll
    change X.card ≤ bareContacts G I e at hc
    omega
  have heO : e ∈ O := mem_sdiff.mpr ⟨mem_univ _, heI⟩
  have hdOe : d ∈ O.erase e := mem_erase.mpr ⟨hed.symm, hdO⟩
  have hSplit1 := sum_erase_add O E heO
  have hSplit2 := sum_erase_add (O.erase e) E hdOe
  have he1 : 1 ≤ E e := by dsimp [E]; omega
  have hRest : (∑ v ∈ (O.erase e).erase d, E v) = 0 := by omega
  have heExact : bareContacts G I e = 3 := by
    have h := show E e = 1 by omega
    dsimp [E] at h
    omega
  refine ⟨hS5, hKeep, heI, heExact, ?_⟩
  intro q hq hqd hqe
  have hqO : q ∈ (O.erase e).erase d := mem_erase.mpr ⟨hqd, mem_erase.mpr ⟨hqe, mem_sdiff.mpr ⟨mem_univ _, hq⟩⟩⟩
  have hqE := single_le_sum (s := (O.erase e).erase d) (f := E) (fun _ _ => Nat.zero_le _) hqO
  rw [hRest] at hqE
  change bareContacts G I q - 2 ≤ 0 at hqE
  omega

#print axioms rank_twelve_all_nine_twin_ten_budget
end Erdos151.Order67
