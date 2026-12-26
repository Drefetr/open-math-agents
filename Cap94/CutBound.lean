import General94Contact
import WitnessOrder.Exterior94
import Cap94.Inside
import Cap94.CutPrices

/-!
# Summed exterior and incidence bounds on the host

Count all edges induced on the union of critical supports for
the exterior estimate. Bare and marked refer to the ambient graph
throughout. No edge of this induced graph is reclassified.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand.At94

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {p a : ℤ}


open Order27

theorem internal_sum (G : SimpleGraph (Fin n)) :
    ∑ x, (cutRow G x).internalBare = activeBare G := by
  simp only [CutRow.internalBare,cutRow,decide_eq_true_eq]
  rw [sum_live,activeBare,mass]
  exact sum_congr rfl fun i _ => (into_card (bare G) (activeSet G) i).symm

def inside (G : SimpleGraph (Fin n)) := restrict G (activeSet G)

theorem inside_sites (G : SimpleGraph (Fin n)) : sites (inside G) = activeSet G := by
  ext i
  rw [mem_sites]
  constructor
  · rintro ⟨y,e⟩
    exact e.2.1
  intro hi
  obtain ⟨Q,w,y,e⟩ := mem_activeSet.mp hi
  exact ⟨y,(w.1 e).1,hi,mem_activeSet.mpr ⟨Q,w,i,e.symm⟩⟩

theorem inside_degree (G : SimpleGraph (Fin n)) {i} (h : i ∈ activeSet G) :
    (inside G).degree i = (cutRow G i).a + (cutRow G i).q := by
  have eq : (activeSet G).filter (G.Adj i) =
      (activeSet G).filter ((bare G).Adj i) ∪ (activeSet G).filter ((markedGraph G).Adj i) := by
    ext y
    simp only [mem_filter,mem_union]
    change _ ↔ _ ∧ (G.Adj i y ∧ ¬ _) ∨ _ ∧ (G.Adj i y ∧ _)
    tauto
  have sep : Disjoint ((activeSet G).filter ((bare G).Adj i))
      ((activeSet G).filter ((markedGraph G).Adj i)) :=
    disjoint_left.mpr fun _ a b => (mem_filter.mp a).2.2 (mem_filter.mp b).2.2
  rw [← degree_eq,inside,restrict_degree h,eq,card_union_of_disjoint sep]
  rfl

theorem inside_eight (free : G.CliqueFree 4) (x) (hx : x ∈ sites (inside G)) :
    8 ≤ (inside G).degree x := by
  rw [inside_sites] at hx
  have t : x ∈ liveSet G univ := (root_live G).symm ▸ hx
  have le := live_degree free (mem_filter.mp t).2
  rw [root_live] at le
  rw [inside_degree G hx]
  exact le.trans (Nat.le_add_left ..)

theorem sum_exterior {G : SimpleGraph (Fin 94)}
    (free : G.CliqueFree 4) (cap : graphCap G 15)
    (lo : 24 ≤ supportSize G) (s : ℕ) :
    2*((s : ℤ)-supportSize G)*supportSize G ≤ ∑ x, (cutRow G x).localRoom s := by
  let Q := inside G
  have count : order Q = supportSize G := by
    rw [← sites_card,inside_sites]; rfl
  have env : Envelope Q (supportSize G-23) :=
    envelope94 free cap (show Q ≤ G from fun _ _ e => e.1)
      (inside_eight free) (by omega)
  have matchLimit (d) : CutRow.ceiling d = limit94 d := by
    unfold CutRow.ceiling limit94
    split <;> first | rfl | (split <;> grind)
  let L (x : Fin 94) := ((cutRow G x).a+(cutRow G x).q)
  let E (x : Fin 94) := (CutRow.ceiling (L x) : ℤ)+2*s-48-((L x : ℤ)-8)*L x
  have price (x) (hx : x ∈ sites Q) :
      2*((s : ℤ)-supportSize G) + load Q (Q.neighborFinset x) -
        (Q.degree x * wt Q x : ℕ) ≤ E x := by
    have t := (env x hx).1
    have g : 8 ≤ Q.degree x := inside_eight free x hx
    have h : L x = Q.degree x :=
      (inside_degree G ((inside_sites G) ▸ hx)).symm
    dsimp only [E]
    rw [matchLimit,h,Nat.cast_mul,wt,Nat.cast_sub g]
    push_cast
    rw [mul_comm (↑(Q.degree x) : ℤ) _]
    omega
  have h := sum_le_sum price
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sites_card,count,← Nat.cast_sum,
    ← Nat.cast_sum,reverse_load,add_sub_cancel_right,mul_comm] at h
  have same : ∑ x, (cutRow G x).localRoom s = ∑ x ∈ sites Q, E x := by
    rw [inside_sites,← sum_live]
    simp only [CutRow.localRoom,cutRow,E,L,decide_eq_true_eq]
  exact same.symm ▸ h

set_option maxHeartbeats 1200000 in
theorem price_bound {G : SimpleGraph (Fin 94)} (free : G.CliqueFree 4)
    (cap : graphCap G 15) (lo : 24 ≤ supportSize G)
    (rank : 8*(supportSize G : ℤ) + (16+8*k) ≤ 2*(insideTriangles G (activeSet G)).card)
    {u : CutPrice} (ok : u.valid = true) (low : u.lo ≤ supportSize G) :
    u.width*graphWidth G + u.reserve*reserve 15 G univ + u.internal*activeBare G +
      u.energy*exc (J G) ≤ u.boundAt (supportSize G) k := by
  obtain ⟨signs,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true signs
  have row (v) := of_decide_eq_true (checkRowAt test free cap v)
  have total := sum_le_sum (s := univ) fun v _ => row v
  simp only [sum_add_distrib,← mul_sum,markFlow_zero,bareFlow_zero,count_live,width_sum,
    reserve_root,internal_sum,excess_live,mul_zero,add_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at total
  have reverse : 0 ≤ ∑ v, (cutRow G v).inactiveAt Direct15.bill u.lo := by
    apply (inactive_reserve_sum_of Direct15.covers free cap).trans
    apply sum_le_sum
    intro v _
    unfold CutRow.inactiveAt CutRow.inactiveCharge
    split <;> omega
  have hits := hit_at_sum Direct15.covers free cap low
  have roots := active_reserve_sum_rank Direct15.covers free cap rank
  have surplus : 0 ≤ ∑ v, (cutRow G v).surplus u.lo := by
    simp only [CutRow.surplus,sum_sub_distrib]
    exact sub_nonneg.mpr (inactive_incidence Direct15.covers free cap CutRow.tripleOffset low)
  have exterior := sum_exterior free cap lo u.lo
  unfold CutPrice.boundAt
  linarith only [total,mul_nonneg b reverse,mul_nonneg c hits,mul_nonneg d surplus,
    mul_le_mul_of_nonneg_left roots a,mul_le_mul_of_nonneg_left exterior e]

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand.At94
