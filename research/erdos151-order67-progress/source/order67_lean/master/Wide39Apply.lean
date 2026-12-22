import order67_lean.master.Wide39Trim
import order67_lean.master.Wide37Counts
import order67_lean.master.Wide37Busy
import order67_lean.master.Wide39Check
import order67_lean.master.Span39
import order67_lean.master.Ceiling39
import order67_lean.master.PeelTuran35

/-! Every exposed vertex is a mixed high. The peel inequality and
the maximum marked degree of seven force at least two crossing marks
per exposed vertex on average. For three through seven such vertices
the Turán estimate gives the stronger debit used by the tables. -/
namespace Erdos151.Order67.Master.Wide39
open Reduction Exterior41 Lower33 LowerPrices
open Spend36.Sloped.Busy (CapDoubles)
open Wide37 (cross_exposed cross_upper capNine)
open private exposed_mass from order67_lean.master.PeelTuran35
open Five36 (Prices Row At)
open Five36.Sloped (Cell)
open Wide37 (term pairOk)
open Wide36 (tilt)
open PurePrices (antisymm_total)
open private Wide39.priced from order67_lean.master.Wide39Check
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host} {m cap : Nat} {z : Int}

structure Input (G : Host) where
  lower : Lower
  facts : Facts G
  stop : NoSigning G
  done : Complete G
  highCount : Reduction.highCount G = 39
  fl : WitnessCore.OrderFloor G 28

private theorem cross (I : Input G) (hm : count (Initial34.mixed G) = m) :
    2*(m:Int) ≤ crossing G ∧
    9*(m:Int) ≤ 2*(crossing G + ((m:Int)*m)/3) := by
  have f := I.facts
  have off : exposed G = Initial34.mixed G := outside39 f I.highCount I.fl
  have cnt : count (exposed G) = m := by rw [off,hm]
  have high_ex (v) (h : exposed G v) : high G v := by
    rw [off] at h
    exact h.1
  have pay : 9*(m:Int) ≤ crossing G +
      sumV (fun v => keep (exposed G v) (degree (marked G) v : Int)) := by
    have a := peel35 f.free f.cap I.stop
    have b : sumV (fun v => keep (exposed G v)
        ((degree (marked G) v : Int) + Selection.a G v - (if high G v then 9 else 8))) +
        (count (exposed G):Int)*9 = crossing G +
        sumV (fun v => keep (exposed G v) (degree (marked G) v : Int)) := by
      rw [cross_exposed,← total_keep,← total_add,← total_add]
      apply total_congr
      intro v
      by_cases h : exposed G v
      · simp only [keep,if_pos h,if_pos (high_ex v h)]
        omega
      simp [keep,h]
    omega
  have seven : sumV (fun v => keep (exposed G v) (degree (marked G) v : Int)) ≤
      (count (exposed G) : Int)*7 := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro v
    by_cases h : exposed G v
    · have hh : 6 ≤ Reduction.bareDegree G v := high_ex v h
      have := degree_split G v
      have := degree_le f.free f.cap v
      simp only [keep,if_pos h]
      omega
    simp [keep,h]
  have tur := peelTuran (f.free.mono (marked_sub G)) (exposed G)
  rw [cnt] at tur
  have ext := exposed_mass G
  have bal : sumV (fun v => keep (exposed G v)
        ((Selection.a G v : Int) - degree (marked G) v)) =
      crossing G - sumV (fun v => keep (exposed G v) (degree (marked G) v : Int)) := by
    rw [cross_exposed,← total_sub]
    apply total_congr
    intro v
    by_cases h : exposed G v <;> simp [keep,h]
  rw [bal] at ext
  constructor <;> omega

private theorem common (I : Input G) : ∃ v, ∀ Q, Witness G Q → support Q v := by
  obtain ⟨R,r⟩ := noncolourable_iff_witness.mp I.facts.bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty r.2
  refine ⟨v,fun Q w => ?_⟩
  apply Classical.byContradiction
  intro off
  have lt : order Q < supportSize G := count_lt
    (fun _ s => WitnessCore.support_sub_active w s) (WitnessCore.support_sub_active r hv) off
  exact Nat.ne_of_lt lt (span39 I.facts I.highCount I.fl Q w)

private theorem active_covers (I : Input G) (p : Data G m z)
    {rows : List Row} (dom : rows.map Row.tag = activeTags) (x : V) :
    ∃ s ∈ rows, At G x s := by
  let row := fun t : Nat × Nat × Nat => (⟨t.1,t.2.1,t.2.2,0,0,0,0,0,[]⟩ : Row)
  have r : (Wide36.tags.map row).map Row.tag = Wide36.tags := by
    rw [List.map_map]
    exact List.map_id _
  obtain ⟨s,mem,h⟩ := covers I.facts I.stop I.done p r x
  have tag : s.tag ∈ Wide36.tags := by rw [← r]; exact List.mem_map_of_mem mem
  have active : 6 ≤ s.b ∨ s.b + 8 ≤ s.d := by
    rw [h.bare,h.deg]
    by_cases big : high G x
    · exact .inl big
    obtain ⟨Q,w,t⟩ := WitnessCore.active_iff.mp ((low39 I.facts I.highCount I.fl x).mpr big)
    have := WitnessCore.witness_degree I.facts.free w t
    have := degree_mono w.1 x
    have := degree_split G x
    omega
  have hit : s.tag ∈ rows.map Row.tag := by
    rw [dom]
    exact List.mem_filter.mpr ⟨tag,decide_eq_true active⟩
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
  simp only [Row.tag,Prod.mk.injEq] at eq
  exact ⟨a,ha,eq.1.trans h.bare,eq.2.1.trans h.high,eq.2.2.trans h.deg⟩

private theorem active_contradiction (I : Input G) (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G m z) (pr : PureRows G) (bound : CapDoubles G cap)
    {lo hi : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (ok : ActiveBand m z cap lo hi) : False := by
  obtain ⟨P₀,b,k,reg,vc,hp⟩ := ok
  simp only [activeOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at vc
  obtain ⟨⟨⟨⟨lp,up⟩,dom⟩,left⟩,right⟩ := vc
  let P := tilt P₀ k (Selection.width G)
  have positive := pos_check (P := P₀) (k := k) lb ub lp up
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at hp
  have existsCell (x : V) : ∃ s ∈ reg, At G x s.base := by
    have list : (reg.map Cell.base).map Row.tag = activeTags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := active_covers I p list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let c := fun x => (s x).base
  have mem (x) : s x ∈ reg := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (c x) := (Classical.choose_spec (existsCell x)).2
  have pay (x : V) : term P (c x) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (Wide37.cost b (s x) (s y))) := by
    have one := line_check (P := P₀) (s := s x) (k := k) lb ub (left _ (mem x)) (right _ (mem x))
    exact Wide39.priced l f stop done p pr bound s a x (fun _ h => p.able x h) one
  have total := Exterior41.total_le pay
  have := term_total p P c a
  have bad := antisymm_total (G := G) (fun x y => Wide37.cost b (s x) (s y))
    (fun x y => hp _ (mem x) _ (mem y))
  have pos : 0 < 28*P.a + (39-(m:Int))*P.h + (m:Int)*P.mx +
      (P.m:Int)*z + (P.w:Int)*Selection.width G := positive
  omega

def Cover (m : Nat) (z : Int) (cap : Nat) : Prop :=
  ∀ w : Int, 0 ≤ w → w ≤ 1484 → w % 2 = 0 →
    ∃ l u, l ≤ w ∧ w ≤ u ∧ ActiveBand m z cap l u

structure Table : Prop where
  two : Cover 2 34 7
  three : Cover 3 37 8
  four : Cover 4 39 8
  five : Cover 5 41 8
  six : Cover 6 41 9
  seven : Cover 7 42 9
  large : ∀ m, 8 ≤ m → m ≤ 31 → Cover m (26+2*(m:Int)) 9

theorem Cover.exclude (book : Cover m z cap) (I : Input G)
    (countM : count (Initial34.mixed G) = m)
    (debit : z ≤ debt G) (lowZ : 34 ≤ z) (bound : CapDoubles G cap) : False := by
  have f := I.facts
  have p : Data G m z := geometry f I.stop I.done I.highCount
    (common I) (able39 f I.highCount I.fl) countM debit
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap I.stop I.done (L := L) ⟨ret,sat⟩
  have := p.top
  obtain ⟨_,_,lb,ub,cert⟩ := book _ p.bottom (by omega) (Selection.width_even G).2
  exact active_contradiction I I.lower f I.stop I.done p pr.pure bound lb ub cert

theorem many (tbl : Table) (I : Input G) (many : 8 ≤ crossing G)
    (lo : 26 ≤ exc (J G)) : False := by
  have f := I.facts
  have hi := I.highCount
  have size := size39 f hi I.fl
  have rel := Across.inactive_count f.free f.cap
  have ct := cross_upper f (by omega)
  rw [outside39 f hi I.fl] at ct
  have gap := crossing_identity f.free
  have debit := full_le_debt f.free f.cap
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap I.stop I.done (L := L) ⟨ret,sat⟩
  have top := (ceiling39 f.free f.cap hi L (fromInputs h I.stop)).1
  have act (v) (hv : 8 ≤ degree (marked G) v) : active G v := by
    apply (low39 f hi I.fl v).mpr
    have := degree_le f.free f.cap v
    have := degree_split G v
    unfold high
    omega
  let m := count (Initial34.mixed G)
  have hm : count (Initial34.mixed G) = m := rfl
  obtain ⟨two,tur⟩ := cross I hm
  by_cases eq : m = 2
  · exact tbl.two.exclude I (hm.trans eq) (by omega) (by decide)
      (H37.capSeven f I.stop act (by omega))
  have nine := capNine f I.done I.stop
  by_cases large : 8 ≤ m
  · exact (tbl.large m large (by omega)).exclude I hm (by omega) (by omega) nine
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with t|t|t|t|t <;>
    rw [t] at tur
  · exact tbl.three.exclude I (hm.trans t) (by omega) (by decide)
      (H37.capEight f I.stop act (by omega))
  · exact tbl.four.exclude I (hm.trans t) (by omega) (by decide)
      (H37.capEight f I.stop act (by omega))
  · exact tbl.five.exclude I (hm.trans t) (by omega) (by decide)
      (H37.capEight f I.stop act (by omega))
  · exact tbl.six.exclude I (hm.trans t) (by omega) (by decide) nine
  exact tbl.seven.exclude I (hm.trans t) (by omega) (by decide) nine

end Erdos151.Order67.Master.Wide39
