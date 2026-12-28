import NestedVolume

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27 Component
open scoped Classical
noncomputable section

variable {n p : ℕ} {G : SimpleGraph (Fin n)} {x z : Fin n} {T P : Finset (Fin n)}

theorem equal_bound (h4 : G.CliqueFree 4) (cap : graphCap G 21) (xa : x ∈ activeSet G)
    (hp : 1 ≤ p) (lp : p ≤ 3) (high : ∀ y ∈ activeSet G, (cutRow G y).q ≤ (cutRow G x).q)
    (lo : 9 ≤ (cutRow G x).q) (size : supportSize G + p = 21 + (cutRow G x).q) :
    let r := cutRow G x
    let q : ℤ := r.q
    Bound n (supportSize G) r.d r.b r.q r.a p (exc (J G)) ∨
      8*q ≤ (20-(p:ℤ))*(q-8) ∧
      176+2*q+16*(q-p)+16 ≤ exc (J G)+8*(supportSize G:ℤ) := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (link G x).card by rw [link_card];omega)
  obtain ⟨T,sub,_,eq,ind⟩ := through h4 xa hz hp lp
  have tt (U) (su : U ⊆ link G x) :
      kept G x U ∩ activeSet G = core G x ∪ U := by
    rw [kept,union_inter_distrib_right,inter_eq_left.mpr (su.trans (filter_subset ..))]
    rfl
  have len := active_size sub xa
  dsimp only
  by_cases ok : GraphColourable (restrict (markedGraph G) (kept G x T))
  · left
    rw [← eq]
    exact pivot_bound h4 cap xa sub ind ok
  have ge : 20 ≤ (kept G x T ∩ activeSet G).card :=
    le_of_not_gt (fun lt => ok (short_colour h4 lt))
  have ct : (core G x).card + p = 20 := by
    rw [tt T sub,card_union_of_disjoint (separate.mono_right sub)] at ge len
    omega
  apply or_iff_not_imp_left.mpr
  intro no
  have h : Stuck G x p := by
    intro U su e i
    have b : ¬ GraphColourable (restrict (markedGraph G) (kept G x U)) := by
      intro col
      have bb := pivot_bound h4 cap xa su i col
      rw [e] at bb
      exact no bb
    have c := full_twenty h4 (P:=kept G x U)
      (by rw [tt U su,card_union_of_disjoint (separate.mono_right su),e,ct]) b
    rwa [tt U su] at c
  refine ⟨?_,large_volume h4 xa hp lp h sub eq ind⟩
  have a := sum_le_sum (s:=link G x) (fun z hz => inside h4 xa hp lp h hz)
  have b := sum_le_sum (full_core h4 xa hp lp h high lo)
  rw [sum_const,nsmul_eq_mul,transfer,link_card] at a
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,link_card] at b
  rw [show (20-(p:ℤ)) = (core G x).card by omega]
  linarith only [a,b]

#print axioms equal_bound
end
end Erdos151.Cap21.Nested
