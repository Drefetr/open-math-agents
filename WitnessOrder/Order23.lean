import WitnessOrder.LightLimit
import WitnessOrder.FourTens

/-!
# Excluding support order 23

Count incidences with tens. Every light has at least four and every
nine at least three. A ten has at most three light neighbours.
The degree sum, parity and exterior ceiling are then incompatible.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

theorem envelope_copy {t : ℕ} {R : SimpleGraph (Fin t)} (l : Relabel.Labels Q R)
    {r : ℕ} (b : Envelope Q r) : Envelope R r := by
  intro x hx
  obtain ⟨y,xy⟩ := mem_sites.mp hx
  have degrees {i j} (e : R.Adj i j) : Q.degree (l.b i) = R.degree i := by
    have a := l.degrees (l.down e)
    rwa [l.right e,DirectBand.degree_eq,DirectBand.degree_eq] at a
  have same : load Q (Q.neighborFinset (l.b x)) = load R (R.neighborFinset x) := by
    unfold load
    apply sum_bij' (fun u _ => l.f u) (fun i _ => l.b i)
    · intro u hu
      have e := l.up ((mem_neighborFinset _ _ _).mp hu)
      rwa [mem_neighborFinset,← l.right xy] -- the root has an inverse on the support
    · intro i hi
      exact (mem_neighborFinset _ _ _).mpr (l.down ((mem_neighborFinset _ _ _).mp hi))
    · intro u hu
      exact l.left ((mem_neighborFinset _ _ _).mp hu).symm
    · intro i hi
      exact l.right ((mem_neighborFinset _ _ _).mp hi).symm
    · intro u hu
      have e := l.degrees ((mem_neighborFinset _ _ _).mp hu).symm
      rw [DirectBand.degree_eq,DirectBand.degree_eq] at e
      exact congrArg (· - 8) e
  rw [← same,← degrees xy]
  have t := b _ (member (l.down xy))
  refine ⟨t.1,fun d h => t.2 d ?_⟩
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,w⟩ := mem_filter.mp hi
  have e := (mem_neighborFinset _ _ _).mp u
  exact ⟨l.b i,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (l.down e),
    (degrees e.symm).symm ▸ w⟩⟩

theorem within (Q : SimpleGraph (Fin n)) (p : Fin n → Prop) [DecidablePred p] (x) :
    degIn Q ((sites Q).filter p) x = ((Q.neighborFinset x).filter p).card := by
  rw [degIn,← site_neighbors]
  congr 1
  ext i
  simp only [mem_filter]
  tauto

theorem no_order23 {R : SimpleGraph (Fin 67)} (k : R.CliqueFree 4) (m : Minimal R)
    (q : order R = 23) (lim : Envelope R 0) : False := by
  obtain ⟨small,total⟩ := envelope_size k m lim q
  have top := small_top k m lim small
  have resp := responds67 k m (fun i hi => (top i hi).trans (by decide))
  have thin : Thin R := by unfold Thin; omega
  let S := sites R
  let L := lights R S
  let T := large R S
  have sub : T ⊆ S := filter_subset _ _
  have lit (x) (hx : x ∈ L) : 4 ≤ degIn R T x := by
    have d := (mem_filter.mp hx).2
    exact (four_tens k m d top (eight_survives k m thin d (resp x))).trans_eq
      (within R (fun y => 10 ≤ R.degree y) x).symm
  have first (x) (hx : x ∈ L) : 4 ≤ into R T x := by
    rw [valence]
    exact_mod_cast lit x hx
  have second (x) (hx : x ∈ S \ T) : 3 ≤ into R T x := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hx
    have b : ¬ 10 ≤ R.degree x := fun r => no (mem_filter.mpr ⟨h,r⟩)
    rw [valence]
    have lo := minimum k m h
    by_cases d : R.degree x = 8
    · exact_mod_cast (show 3 ≤ degIn R T x from le_trans (by decide) (lit x (mem_filter.mpr ⟨h,d⟩)))
    have v := nine_tens k m top (x := x) (by omega) small ((resp x).outcomes k m)
    change 3 ≤ (degIn R (large R (sites R)) x : ℤ)
    rw [large,within]
    exact_mod_cast v
  have pay (x) (hx : x ∈ T) : degIn R L x ≤ 3 := by
    have d : R.degree x = 10 := le_antisymm (top x (sub hx)) (mem_filter.mp hx).2
    exact (within R (fun i => R.degree i = 8) x).trans_le
      (ten_light_limit k m top lim d small ((resp x).outcomes k m))
  have full (x) (hx : x ∈ T) : degIn R (S \ T) x ≤ 10 := by
    apply (deg_mono R (show S \ T ⊆ S from sdiff_subset) x).trans
    rw [show S = sites R from rfl,deg_site]
    exact top _ (sub hx)
  have t := (sum_le_sum first).trans ((cross_comm R L T).trans_le (link_mono pay))
  have u := (sum_le_sum second).trans ((cross_comm R (S \ T) T).trans_le (link_mono full))
  rw [sum_const,nsmul_eq_mul] at t u
  have e : load R S + L.card = S.card + T.card := weight_balance (Subset.refl S) k m top
  have sz : S.card = 23 := (sites_card R).trans q
  have := card_sdiff_add_card_eq_card sub
  have b : load R S + 8*order R = 2*R.edgeFinset.card := total_load k m
  change 11*load R S + 3*T.card ≤ 299 at total
  omega

theorem excludes_23 (k : Q.CliqueFree 4) (m : Minimal Q) (q : order Q = 23)
    (lim : Envelope Q 0) : False := by
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  exact no_order23 (from_four (l.free k)) (l.minimal m) (l.order_eq.symm.trans q)
    (envelope_copy l lim)


end
end Erdos151.GeneralLower.Order27
