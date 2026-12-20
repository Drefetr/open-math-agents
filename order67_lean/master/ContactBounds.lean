import order67_lean.master.HistoricContacts
import Order67G11ThreeFloor
import Order67G11TenRootFinish
import Order67G11TwelveClip
import Order67G11ElevenRootSmall
import Order67G11ElevenRootSix

/-! Discharge the contact floors using the physical graph estimates.
Every use of the historical spare hypothesis follows from completion.
In particular, no assumption on the number of highs enters this proof. -/
namespace Erdos151.Order67.Master
open Exterior41 LowerPrices Adapters G12 G11 G11.PureAnchor
open scoped Classical

variable {G : Host} {v : V}

theorem spare_of_complete (done : Reduction.Complete G) : Spare (toSimple G) := by
  intro a b _ _ ne gap
  obtain ⟨y,p,q⟩ := done a b ne gap
  exact ⟨y,G.symm p,G.symm q⟩

theorem simple_pure (p : Reduction.degree G v = Reduction.bareDegree G v) :
    (toSimple G).degree v = bareDegree (toSimple G) v := by
  rw [simple_degree,simple_bare,p]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem floor_table : ∀ d b : Fin 14, contacts d b = strongContactFloor d b := by
  decide +kernel

theorem physical_floor (k : Reduction.K4Free G) (cap : Reduction.Cap G) (v : V) :
    (contacts (Reduction.degree G v) (Reduction.bareDegree G v) : Int) ≤ Pay.basic G v := by
  have d := Reduction.degree_le k cap v
  have := Reduction.degree_split G v
  have h := strongContactFloor_le_lambdaSum (toSimple G) v (simple_k4 k) (simple_cap cap)
  rw [simple_degree,simple_bare] at h
  rw [floor_table ⟨Reduction.degree G v,by omega⟩ ⟨Reduction.bareDegree G v,by omega⟩]
  apply Int.le_trans (Int.ofNat_le.mpr h)
  rw [contact_total,Pay.basic]
  apply Exterior41.total_le
  intro x
  rw [contactLambda2,contactB_eq,contactU_eq]
  unfold keep Pay.cost
  split <;> omega

private theorem raw_thirteen (k : Reduction.K4Free G) (cap : Reduction.Cap G)
    (p : Reduction.degree G v = Reduction.bareDegree G v) (d : Reduction.bareDegree G v = 13) :
    192 ≤ 2 * Pay.rawBare G v := by
  have h := Three.next_floor (toSimple G) v (simple_k4 k) (simple_cap cap)
    (by rw [simple_degree,p,d]) (by rw [simple_bare,d]; decide)
  apply Int.le_trans (Int.ofNat_le.mpr h)
  rw [simple_cost,Pay.rawBare_eq,← total_mul]
  apply Exterior41.total_le
  intro x
  have z : Pay.U G v x = 0 := Reduction.count_empty (by
    rintro y ⟨vy,_,w,vw,_,yw⟩
    exact (spoke (simple_pure p) (((toSimple G).mem_neighborFinset v y).mpr vy)).2
      ⟨w,G.symm vw,G.symm yw⟩)
  unfold keep Pay.cost
  rw [z]
  split <;> omega

private theorem raw_from_basic (p : Reduction.degree G v = Reduction.bareDegree G v) :
    Pay.basic G v ≤ 2 * Pay.rawBare G v := by
  apply Int.le_trans _ (historic_raw p)
  rw [← cover_outsiders_eq_outsiderSet,contact_total,Pay.basic]
  apply Exterior41.total_le
  intro x
  rw [contactLambda2,contactB_eq,contactU_eq]
  unfold keep Pay.cost
  split <;> omega

private theorem clip_from_basic (p : Reduction.degree G v = Reduction.bareDegree G v)
    (large : 9 ≤ Reduction.bareDegree G v) : Pay.basic G v ≤ privateContact G v := by
  apply Int.le_trans _ (historic_clip p large)
  rw [Nat.cast_add,← cover_outsiders_eq_outsiderSet,contact_total,Pay.basic]
  apply Int.le_trans _ (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  apply Exterior41.total_le
  intro x
  rw [contactLambda2,contactB_eq,contactU_eq]
  unfold keep Pay.cost
  split <;> omega

private theorem ten_contacts (k : Reduction.K4Free G) (cap : Reduction.Cap G)
    (done : Reduction.Complete G) (p : Reduction.degree G v = Reduction.bareDegree G v)
    (d : Reduction.bareDegree G v = 10) :
    124 ≤ 2 * Pay.rawBare G v ∧ 124 ≤ privateContact G v := by
  have h := Ten.pure_ten_gain (simple_k4 k) (simple_cap cap) (spare_of_complete done)
    (simple_pure p) (by rw [simple_degree,p,d])
  have := historic_raw p
  have := historic_clip p (by omega)
  omega

theorem pure_floors (k : Reduction.K4Free G) (cap : Reduction.Cap G)
    (done : Reduction.Complete G) : PureFloors G := by
  have h4 := simple_k4 k
  have c := simple_cap cap
  have sp := spare_of_complete done
  constructor
  · intro v p lo
    have top := Reduction.degree_le k cap v
    have raw := historic_raw p
    by_cases d : Reduction.bareDegree G v = 13
    · rw [d]
      exact raw_thirteen k cap p d
    by_cases b : Reduction.bareDegree G v = 12
    · have := twelve_floor h4 c sp (simple_pure p) (by rw [simple_degree,p,b])
      rw [b]
      change (164 : Int) ≤ _
      omega
    by_cases e : Reduction.bareDegree G v = 11
    · have := eleven_floor h4 c sp (simple_pure p) (by rw [simple_degree,p,e])
      rw [e]
      change (146 : Int) ≤ _
      omega
    by_cases t : Reduction.bareDegree G v = 10
    · have h := (ten_contacts k cap done p t).1
      rw [t]
      simp only [rawFloor,ne_eq,not_true_eq_false,if_false,show ¬(10:Nat) = 13 by decide,
        false_and]
      split <;> omega
    have h := Int.le_trans (physical_floor k cap v) (raw_from_basic p)
    rw [p,show Reduction.bareDegree G v = 9 by omega] at h
    rw [show Reduction.bareDegree G v = 9 by omega]
    exact h
  intro v p lo top _ _
  have clip := historic_clip p lo
  by_cases d : Reduction.bareDegree G v = 12
  · have := TwelveClip.twelve_clipped h4 c sp (simple_pure p) (by rw [simple_degree,p,d])
    rw [d]
    change (166 : Int) ≤ _
    omega
  by_cases b : Reduction.bareDegree G v = 11
  · have deg : (toSimple G).degree v = 11 := by rw [simple_degree,p,b]
    simp only [b,clipFloor,ne_eq,not_true_eq_false,if_false]
    split
    · next six =>
        by_cases z : noContact G v ≤ 5
        · have := Eleven.small_clipped h4 c sp (simple_pure p) deg
            (by rw [historic_highBare]; exact six) (by rw [historic_zero p]; exact z)
          omega
        have := Eleven.large_contact h4 c sp (simple_pure p) deg (by rw [historic_zero p]; omega)
        omega
    · have := eleven_floor h4 c sp (simple_pure p) deg
      omega
  by_cases t : Reduction.bareDegree G v = 10
  · have := (ten_contacts k cap done p t).2
    simp only [t,clipFloor,ne_eq,not_true_eq_false,if_false]
    split <;> omega
  have h := Int.le_trans (physical_floor k cap v) (clip_from_basic p lo)
  rw [p,show Reduction.bareDegree G v = 9 by omega] at h
  rw [show Reduction.bareDegree G v = 9 by omega]
  exact h

theorem pure_eleven (k : Reduction.K4Free G) (cap : Reduction.Cap G)
    (done : Reduction.Complete G) : PureEleven G := by
  constructor
  · intro v p d z _ _ _ eq
    have := Eleven.large_contact (simple_k4 k) (simple_cap cap) (spare_of_complete done)
      (simple_pure p) (by rw [simple_degree,p,d]) (by rw [historic_zero p]; exact z)
    have := historic_clip p (by omega)
    omega
  intro v p d z _ _ eq
  have := eleven_seven (simple_k4 k) (simple_pure p) (simple_cap cap)
    (by rw [simple_degree,p,d]) (by rw [historic_zero p]; exact z)
  have := historic_clip p (by omega)
  omega

end Erdos151.Order67.Master
