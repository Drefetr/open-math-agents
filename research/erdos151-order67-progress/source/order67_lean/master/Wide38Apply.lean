import order67_lean.master.Wide37Counts
import order67_lean.master.Wide37Busy
import order67_lean.master.Wide38Check
import order67_lean.master.PeelTuran38
import order67_lean.master.Common38

/-! With at most one inactive low, the only profiles requiring
a stronger contact bound have one or two mixed highs. -/
namespace Erdos151.Order67.Master.Wide38
open Reduction Exterior41 Lower33 LowerPrices
open Spend36.Sloped.Busy (CapDoubles)
open Wide37 (exposed_count cross_exposed cross_upper capNine)
open Wide36 (mark support_core)
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host} {m cap : Nat} {z : Int}

theorem active_limit (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 38) (q : Nat) (pos : 0 < q)
    (bound : crossing G + 2 * (((count (exposed G):Int) * (count (exposed G):Int))/3) <
      5 * (count (exposed G):Int) + q - 5) :
    ∀ v, q ≤ degree (marked G) v → active G v := by
  intro v hv
  apply Classical.byContradiction
  intro off
  have hv' : exposed G v := by
    refine ⟨off,WitnessCore.support_iff_degree_pos.mpr ?_⟩
    omega
  have pay : (count (exposed G):Int)*5 + (count (fun i => i = v):Int)*((q:Int)-5) ≤
      sumV (fun i => keep (exposed G i) (degree (marked G) i : Int)) := by
    rw [← total_keep,← total_keep,← total_add]
    apply Exterior41.total_le
    intro i
    by_cases e : i = v
    · subst i
      simp only [keep,if_pos hv',if_true]
      omega
    by_cases h : exposed G i
    · have := mark f.free stop i ((support_core G i).mpr h.2)
      simp only [keep,if_pos h,if_neg e]
      omega
    simp [keep,e,h]
  rw [count_singleton] at pay
  have ext := (exposedTuran38 f.free f.cap stop done eq).2
  rw [cross_exposed] at bound
  have bal : sumV (fun v => keep (exposed G v) ((Selection.a G v:Int) - degree (marked G) v)) =
      sumV (fun v => keep (exposed G v) (Selection.a G v:Int)) -
      sumV (fun v => keep (exposed G v) (degree (marked G) v : Int)) := by
    rw [← total_sub]
    apply total_congr
    intro i
    by_cases h : exposed G i <;> simp [keep,h]
  rw [bal] at ext
  omega

def Cover (m : Nat) (z : Int) (cap : Nat) : Prop :=
  ∀ w : Int, 0 ≤ w → w ≤ 1480 → w % 2 = 0 →
    ∃ l u, l ≤ w ∧ w ≤ u ∧ Band m z cap l u

structure Table : Prop where
  cD3 : Cover 3 37 9
  cD4 : Cover 4 39 9
  cD5 : Cover 5 41 9
  cE1 : Cover 1 34 7
  cE2 : Cover 2 34 7
  cF1 : Cover 1 37 9
  cF2 : Cover 2 38 9

structure Input (G : Host) where
  localData : Local
  lower : Lower
  facts : Facts G
  stop : NoSigning G
  done : Complete G
  highCount : Reduction.highCount G = 38
  fl : WitnessCore.OrderFloor G 28
  top : exc (J G) ≤ 32

theorem Cover.exclude (book : Cover m z cap) (I : Input G)
    (countM : count (Initial34.mixed G) = m)
    (debit : z ≤ debt G) (lowZ : 30 ≤ z) (bound : CapDoubles G cap) : False := by
  have f := I.facts
  have inact := Across.inactive_count f.free f.cap
  have := I.highCount
  have p : Data G m z := geometry f I.stop I.done I.highCount
    (common38 I.localData f I.fl (by omega) I.top) (able38 f I.fl I.highCount) countM debit
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap I.stop I.done (L := L) ⟨ret,sat⟩
  have := p.top
  obtain ⟨_,_,lb,ub,cert⟩ := book _ p.bottom (by omega) (Selection.width_even G).2
  exact contradiction I.lower f I.stop I.done p pr.pure bound lb ub cert

theorem many (tbl : Table) (I : Input G) (many : 8 ≤ crossing G)
    (lo : 26 ≤ exc (J G)) (n : count (exposed G) ≤ 5)
    (mixed : 1 ≤ count (Initial34.mixed G)) : False := by
  have f := I.facts
  have eq := I.highCount
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have := WitnessCore.order_le_supportSize w
  have : 28 ≤ WitnessCore.order Q := I.fl Q w
  have rel := Across.inactive_count f.free f.cap
  have ex := exposed_count f I.done
  have tur := (exposedTuran38 f.free f.cap I.stop I.done eq).1
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have nine : CapDoubles G 9 := capNine f I.done I.stop
  have activeAll (inactive : count (Selection.inactive G) = 0) (v) (hv : 8 ≤ degree (marked G) v) : active G v := by
    apply Classical.byContradiction
    intro off
    have := degree_le f.free f.cap v
    have := degree_split G v
    have e : Selection.inactive G v := ⟨off,by unfold high; omega⟩
    have : count (fun i => i = v) ≤ count (Selection.inactive G) := count_mono (fun _ t => t.symm ▸ e)
    rw [count_singleton] at this
    omega
  rcases (show count (Initial34.mixed G) = 1 ∨ count (Initial34.mixed G) = 2 ∨
      count (Initial34.mixed G) = 3 ∨ count (Initial34.mixed G) = 4 ∨
      count (Initial34.mixed G) = 5 by omega) with hm|hm|hm|hm|hm
  · by_cases large : 11 ≤ crossing G
    · exact tbl.cF1.exclude I hm (by omega) (by decide) nine
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      by_cases h : count (Selection.inactive G) = 0
      · exact activeAll h
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [show count (exposed G) = 2 by omega]
      omega
    exact tbl.cE1.exclude I hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · by_cases large : 12 ≤ crossing G
    · exact tbl.cF2.exclude I hm (by omega) (by decide) nine
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      by_cases h : count (Selection.inactive G) = 0
      · exact activeAll h
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [show count (exposed G) = 3 by omega]
      omega
    exact tbl.cE2.exclude I hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · apply tbl.cD3.exclude I hm _ (by decide) nine
    rcases (show count (exposed G) = 3 ∨ count (exposed G) = 4 by omega) with h|h <;>
      rw [h] at tur <;> omega
  · apply tbl.cD4.exclude I hm _ (by decide) nine
    rcases (show count (exposed G) = 4 ∨ count (exposed G) = 5 by omega) with h|h <;>
      rw [h] at tur <;> omega
  · apply tbl.cD5.exclude I hm _ (by decide) nine
    rw [show count (exposed G) = 5 by omega] at tur
    omega

end Erdos151.Order67.Master.Wide38
