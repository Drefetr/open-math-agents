import order67_lean.master.Wide37Counts
import order67_lean.master.Wide37Check
import order67_lean.master.FewWeak37

/-! Apply the interval prices. A second price at a root meeting
two inactive lows is charged at most five times. -/
namespace Erdos151.Order67.Master.Wide37
open Reduction Exterior41 Lower33 LowerPrices
open Spend36.Sloped.Busy (CapDoubles)
variable {G : Host} {ia m cap : Nat} {z : Int}

def Cover (ia m : Nat) (z : Int) (cap : Nat) : Prop :=
  ∀ w : Int, 0 ≤ w → w ≤ 1474 → w % 2 = 0 →
    ∃ l u, l ≤ w ∧ w ≤ u ∧ Book ia m z cap l u

structure Table : Prop where
  cJ0 : Cover 1 0 30 7
  cJ1 : Cover 1 1 29 7
  cK2 : Cover 1 2 30 7
  cL0 : Cover 1 0 33 9
  cL1 : Cover 1 1 33 9
  cL2 : Cover 1 2 33 9
  cL3 : Cover 1 3 33 9
  cM4 : Cover 1 4 35 9
  cM5 : Cover 1 5 37 9
  cM6 : Cover 1 6 37 9
  cN0 : Cover 2 0 30 7
  cP0 : Cover 2 0 33 9
  cP1 : Cover 2 1 34 9
  cP2 : Cover 2 2 35 9
  cR1 : Cover 2 1 32 7
  cR2 : Cover 2 2 34 7
  cS3 : Cover 2 3 36 9
  cS4 : Cover 2 4 36 9

structure Input (G : Host) where
  localData : Local
  lower : Lower
  facts : Facts G
  stop : NoSigning G
  done : Complete G
  highCount : Reduction.highCount G = 37
  fl : WitnessCore.OrderFloor G 28
  top : exc (J G) ≤ 28

theorem Cover.exclude (book : Cover ia m z cap) (I : Input G)
    (size : (ia = 1 ∧ 29 ≤ supportSize G) ∨ (ia = 2 ∧ supportSize G = 28))
    (countM : count (Initial34.mixed G) = m)
    (debit : z ≤ debt G) (lowZ : 28 ≤ z) (bound : CapDoubles G cap) : False := by
  have f := I.facts
  have inact := Across.inactive_count f.free f.cap
  have := I.highCount
  have span (Q) (w : Witness G Q) := spans I.localData f I.fl (by omega) I.top w
  have cnt : count (exposed G) = count (Selection.inactive G) + m := by
    rw [exposed_count f I.done,countM]
  have g : Data G (count (Selection.inactive G)) m z :=
    geometry f I.stop I.done I.highCount (by omega) cnt span debit
  have p : Data G ia m z := ⟨g.hi,g.span,by omega,g.countM,g.countC,g.paid,g.light,g.bottom,g.top⟩
  have few : (count (weak G):Int) ≤ quota ia := by
    rcases size with ⟨rfl,_⟩|⟨rfl,sz⟩
    · have none : count (weak G) = 0 := by
        apply count_empty
        intro x hx
        have := hx.1
        exact hx.2 (admissible f p (by omega))
      simp [none,quota]
    have maxFive : count (weak G) ≤ 5 :=
      fewWeak37 f I.localData I.fl sz I.highCount I.top
    unfold quota
    omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap I.stop I.done (L := L) ⟨ret,sat⟩
  have := p.top
  obtain ⟨_,_,lb,ub,cert⟩ := book _ p.bottom (by omega) (Selection.width_even G).2
  exact contradiction I.lower f I.stop I.done p pr.pure bound few (by omega) lb ub cert

theorem singleCut (c : Cover 1 1 29 7) (I : Input G)
    (sz : supportSize G = 30) (mx : count (Initial34.mixed G) = 1)
    (debit : 29 ≤ debt G) : False := by
  have f := I.facts
  have := I.highCount
  have := Across.inactive_count f.free f.cap
  have inactive : count (Selection.inactive G) = 0 := by omega
  have act (v) (hv : 8 ≤ degree (marked G) v) : active G v := by
    apply Classical.byContradiction
    intro off
    have := degree_le f.free f.cap v
    have := degree_split G v
    have e : Selection.inactive G v := ⟨off,by unfold high; omega⟩
    have : count (fun i => i = v) ≤ count (Selection.inactive G) := count_mono (fun _ t => t.symm ▸ e)
    rw [count_singleton] at this
    omega
  exact c.exclude I (.inl ⟨rfl,by omega⟩) mx debit (by decide)
    (H37.capSeven f I.stop act (by omega))

private theorem highSupport (tbl : Table) (I : Input G) (sz : 29 ≤ supportSize G)
    (many : 8 ≤ crossing G) (lo : 22 ≤ exc (J G)) (n : count (exposed G) ≤ 6) : False := by
  have f := I.facts
  have eq := I.highCount
  have rel := Across.inactive_count f.free f.cap
  have ex := exposed_count f I.done
  have up := cross_upper f
  have tur := (exposedTuran37 f.free f.cap I.stop I.done eq).1
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have nine : CapDoubles G 9 := capNine f I.done I.stop
  have size : (1 = 1 ∧ 29 ≤ supportSize G) ∨ (1 = 2 ∧ supportSize G = 28) := .inl ⟨rfl,sz⟩
  have m : count (Initial34.mixed G) ≤ 6 := by omega
  rcases (show count (Initial34.mixed G) = 0 ∨ count (Initial34.mixed G) = 1 ∨ count (Initial34.mixed G) = 2 ∨ count (Initial34.mixed G) = 3 ∨ count (Initial34.mixed G) = 4 ∨ count (Initial34.mixed G) = 5 ∨ count (Initial34.mixed G) = 6 by omega) with hm|hm|hm|hm|hm|hm|hm
  · by_cases large : 11 ≤ crossing G
    · exact tbl.cL0.exclude I size hm (by omega) (by decide) nine
    have pos : count (Selection.inactive G) = 0 → crossing G ≤ (count (exposed G):Int)*7 := up
    have act : ∀ v, 11 ≤ degree (marked G) v → active G v := by
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [show count (exposed G) = 1 by omega]
      omega
    exact tbl.cJ0.exclude I size hm (by omega) (by decide)
      (H37.capSevenLow f act (allPure hm) (by omega))
  · by_cases large : 11 ≤ crossing G
    · exact tbl.cL1.exclude I size hm (by omega) (by decide) nine
    have pos : count (Selection.inactive G) = 0 → crossing G ≤ (count (exposed G):Int)*7 := up
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [show count (exposed G) = 2 by omega]
      omega
    exact tbl.cJ1.exclude I size hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · by_cases large : 11 ≤ crossing G
    · exact tbl.cL2.exclude I size hm (by omega) (by decide) nine
    have pos : count (Selection.inactive G) = 0 → crossing G ≤ (count (exposed G):Int)*7 := up
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      apply active_limit f I.stop I.done eq _ (by decide)
      rcases (show count (exposed G) = 2 ∨ count (exposed G) = 3 by omega) with h|h <;>
        rw [h] <;> omega
    exact tbl.cK2.exclude I size hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · apply tbl.cL3.exclude I size hm _ (by decide) nine
    rcases (show count (exposed G) = 3 ∨ count (exposed G) = 4 by omega) with h|h <;>
      rw [h] at tur <;> omega
  · apply tbl.cM4.exclude I size hm _ (by decide) nine
    rcases (show count (exposed G) = 4 ∨ count (exposed G) = 5 by omega) with h|h <;>
      rw [h] at tur <;> omega
  · apply tbl.cM5.exclude I size hm _ (by decide) nine
    rcases (show count (exposed G) = 5 ∨ count (exposed G) = 6 by omega) with h|h <;>
      rw [h] at tur <;> omega
  · apply tbl.cM6.exclude I size hm _ (by decide) nine
    rw [show count (exposed G) = 6 by omega] at tur
    omega

private theorem lowSupport (tbl : Table) (I : Input G) (sz : supportSize G = 28)
    (many : 8 ≤ crossing G) (lo : 22 ≤ exc (J G)) (n : count (exposed G) ≤ 6) : False := by
  have f := I.facts
  have eq := I.highCount
  have rel := Across.inactive_count f.free f.cap
  have ex := exposed_count f I.done
  have tur := (exposedTuran37 f.free f.cap I.stop I.done eq).1
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have nine : CapDoubles G 9 := capNine f I.done I.stop
  have size : (2 = 1 ∧ 29 ≤ supportSize G) ∨ (2 = 2 ∧ supportSize G = 28) := .inr ⟨rfl,sz⟩
  rcases (show count (Initial34.mixed G) = 0 ∨ count (Initial34.mixed G) = 1 ∨ count (Initial34.mixed G) = 2 ∨ count (Initial34.mixed G) = 3 ∨ count (Initial34.mixed G) = 4 by omega) with hm|hm|hm|hm|hm
  · have nEq : count (exposed G) = 2 := by omega
    rw [nEq] at tur
    by_cases large : 11 ≤ crossing G
    · exact tbl.cP0.exclude I size hm (by omega) (by decide) nine
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [nEq]
      omega
    exact tbl.cN0.exclude I size hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · have nEq : count (exposed G) = 3 := by omega
    rw [nEq] at tur
    by_cases large : 12 ≤ crossing G
    · exact tbl.cP1.exclude I size hm (by omega) (by decide) nine
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [nEq]
      omega
    exact tbl.cR1.exclude I size hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · have nEq : count (exposed G) = 4 := by omega
    rw [nEq] at tur
    by_cases large : 13 ≤ crossing G
    · exact tbl.cP2.exclude I size hm (by omega) (by decide) nine
    have act : ∀ v, 8 ≤ degree (marked G) v → active G v := by
      apply active_limit f I.stop I.done eq _ (by decide)
      rw [nEq]
      omega
    exact tbl.cR2.exclude I size hm (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  · have nEq : count (exposed G) = 5 := by omega
    rw [nEq] at tur
    exact tbl.cS3.exclude I size hm (by omega) (by decide) nine
  · have nEq : count (exposed G) = 6 := by omega
    rw [nEq] at tur
    exact tbl.cS4.exclude I size hm (by omega) (by decide) nine

theorem many (tbl : Table) (I : Input G) (many : 8 ≤ crossing G)
    (lo : 22 ≤ exc (J G)) (n : count (exposed G) ≤ 6) : False := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp I.facts.bad
  have := WitnessCore.order_le_supportSize w
  have : 28 ≤ WitnessCore.order Q := I.fl Q w
  by_cases h : 29 ≤ supportSize G
  · exact highSupport tbl I h many lo n
  exact lowSupport tbl I (by omega) many lo n
end Erdos151.Order67.Master.Wide37
