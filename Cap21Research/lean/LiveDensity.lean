import Intrinsic20
import LiveTrial

/-! A witness through any live vertex has its entire support in the
    live set. A low peak bounds degrees on that support without a
    degree bound on the ambient graph. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C : ℕ} {G Q : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n} {m : ℤ}

def LowPeak (C : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (m : ℤ) : Prop :=
  m + 2*((C:ℤ)-8) ≤ 6 ∧ ∀ y ∈ liveSet G T, -m ≤ adaptiveScore C G T y

theorem LowPeak.top (peak : LowPeak C G T m) {y} (hy : y ∈ liveSet G T) :
    into (markedGraph G) (liveSet G T) y ≤ 10 := by
  have lo := peak.1
  have h := peak.2 y hy
  have := into_nonneg (bare G) T y
  unfold adaptiveScore gapAt shortfall deficit extraAt at h
  omega

theorem supported (w : Witness G Q) (sub : ∀ v ∈ Q.support, v ∈ T) :
    sites Q ⊆ liveSet G T := by
  intro y hy
  have on : y ∈ Q.support := mem_sites.mp hy
  exact mem_filter.mpr ⟨sub y on,Q,w,sub,on⟩

theorem degree_le (w : Witness G Q) (sub : ∀ v ∈ Q.support, v ∈ T) (y) :
    (Q.degree y:ℤ) ≤ into (markedGraph G) (liveSet G T) y := by
  rw [valence,← deg_site]
  apply Int.ofNat_le.mpr
  refine card_le_card fun x hx => ?_
  obtain ⟨mem,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨supported w sub mem,w.1 e⟩

theorem copy_top {R : SimpleGraph (Fin 67)} (l : Relabel.Labels Q R)
    (top : ∀ y ∈ sites Q, Q.degree y ≤ 10) : ∀ i ∈ sites R, R.degree i ≤ 10 := by
  intro i hi
  obtain ⟨j,e⟩ := mem_sites.mp hi
  have he := l.degrees (l.down e)
  rw [l.right e,degree_eq,degree_eq] at he
  exact he ▸ top _ (member (l.down e))

/-- At most 18 excess gives at most 4|Q|+9 edges. For the 25th
    vertex the 107-edge theorem gives way to the 109-edge theorem. -/
theorem witness_twenty (h4 : G.CliqueFree 4) (w : Witness G Q)
    (top : ∀ y ∈ sites Q, Q.degree y ≤ 10) (small : order Q ≤ 25) : 20 ≤ exc Q := by
  have size := (intrinsic20 h4 w).1
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t:=67) Q (by omega) (by omega)
  have bound := copy_top l top
  rw [l.order_eq] at size small
  rw [l.exc_eq]
  have mass : exc R = 2 * (R.edgeFinset.card:ℤ) - 8 * (order R:ℤ) := by
    rw [exc,Relabel.mass_size]
  by_contra! low
  have thin : Thin R := by unfold Thin; omega
  by_cases sz : order R ≤ 24
  · have := ratio_thirteen (from_four (l.free free)) (l.minimal w.2)
      (fun i hi => (bound i hi).trans (by decide)) thin (by omega)
    omega
  · have := ratio_eleven (from_four (l.free free)) (l.minimal w.2)
      (fun i hi => (bound i hi).trans (by decide)) thin (by omega)
    omega

/-- Size uses the entire live set, including the last vertex. -/
theorem density (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    ((liveSet G T).card ≤ 25 → 20 ≤ energy G T) ∧
    ((liveSet G T).card ≤ 27 → 18 ≤ energy G T) ∧
    60 ≤ 2*energy G T + (liveSet G T).card := by
  obtain ⟨Q,w,sub,_⟩ := hz
  have inside : order Q ≤ (liveSet G T).card := by
    rw [← sites_card]; exact card_le_card (supported w sub)
  have top (x) (hx : x ∈ sites Q) : Q.degree x ≤ 10 := by
    have := (degree_le w sub x).trans (peak.top (supported w sub hx))
    omega
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  obtain ⟨size,en⟩ := intrinsic20 h4 w
  have lift := energy_contains h4 w sub
  have first := witness_twenty h4 w top
  have second (sm : order Q ≤ 27) : 18 ≤ exc Q := by
    by_cases b : order Q ≤ 25
    · exact le_trans (by decide) (first b)
    have := density_through_27 free w.2 (fun i hi => (top i hi).trans (by decide)) (by omega) sm
    omega
  omega

#print axioms LowPeak.top
#print axioms witness_twenty
#print axioms density
end
end Erdos151.Adaptive.Intrinsic
