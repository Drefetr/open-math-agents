import GeneralActiveLoad

/-!
# Incidences inside the original active set

The tag set loses only the selected vertex at each deletion. Its
internal mass falls by at least sixteen because the erased vertex
has eight marked neighbours that are still live. This estimate and
the previous estimate on the tagged degree sum use the same walk.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand.At94

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {p a : ℤ}


def activeBare (G : SimpleGraph (Fin n)) := mass (bare G) (activeSet G)

theorem activeBare_nonneg (G : SimpleGraph (Fin n)) : 0 ≤ activeBare G :=
  sum_nonneg (s := activeSet G) fun i _ => into_nonneg (bare G) (activeSet G) i

theorem active_initial (G : SimpleGraph (Fin n)) :
    residual G (activeSet G) = 8*(supportSize G : ℤ) + exc (J G) + 2*activeBare G := by
  rw [← energy_root,energy_sum,root_live,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [show supportSize G = (activeSet G).card from rfl]
  unfold residual activeBare mass
  ring

theorem walk_internal (free : G.CliqueFree 4) (w : Walk G j P p a) :
    residual G (P ∩ activeSet G) + 16*j ≤
      8*(supportSize G : ℤ) + exc (J G) + 2*activeBare G := by
  induction w with
  | root => simp [active_initial]
  | @step j P p a x _ hx ih =>
    have here := live_in_active (show x ∈ liveSet G P from mem_filter.mpr ⟨hx.mem,hx⟩)
    have bare0 := into_nonneg (bare G) (P ∩ activeSet G) x
    have low : 8 ≤ into (markedGraph G) (liveSet G P) x := by
      rw [into_card]
      exact_mod_cast live_degree free hx
    have high := into_mono (markedGraph G) (live_in_active (G := G) (P := P)) x
    have b := mass_erase (bare G) here
    have m := mass_erase (markedGraph G) here
    rw [show P.erase x ∩ activeSet G = (P ∩ activeSet G).erase x by ext; simp]
    unfold residual at ih ⊢
    omega

theorem inside_split {c} (t : Trim G P (markedGraph G) c) (inc : S ⊆ P) :
    mass (side t false) S + mass (side t true) S = residual G S := by
  unfold residual mass
  rw [two_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hs
  have hx := inc hs
  unfold into
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y ht
  have hy := inc ht
  by_cases hd : (markedGraph G).Adj x y
  · have hb : ¬ graphBare G x y := fun h => h.2 hd.2
    cases hc : c x y <;> simp [incidence,side,restrict,bare,hx,hy,hd,hb,hc]
  · by_cases hb : graphBare G x y <;> simp [incidence,side,restrict,bare,hx,hy,hd,hb]

theorem degree_split {c} (t : Trim G P (markedGraph G) c) (inc : S ⊆ P) :
    cutMass (side t false) S P + cutMass (side t true) S P = loadOn G P S := by
  unfold cutMass
  simp_rw [supported_degree (F := side t false) (P := P) (fun {_ _} e => e.2),
    supported_degree (F := side t true) (P := P) (fun {_ _} e => e.2)]
  exact sides_active_load inc t

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand.At94
