import order67_lean.master.CutBounds
import order67_lean.master.Initial34
import order67_lean.master.FourLow
import order67_lean.master.OmitLoss
import order67_lean.master.Last33
import order67_lean.master.Lower
import order67_lean.master.History
import order67_lean.prices34.Full
import order67_lean.partition.Accounting
import order67_lean.partition.Advance
import order67_lean.partition.H35
import order67_lean.partition.H36
import order67_lean.partition.H38
import order67_lean.partition.H39

/-! Terminal inputs refer to the reduced host F on the original labels.
The incoming pair retains the original host G, including its own high count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G F : Host}

structure Reduced (G F : Host) : Prop where
  original : Bad G
  originalLow : 33 ≤ Reduction.highCount G
  output : Threshold.Output G F
  facts : Facts F
  low : 33 ≤ Reduction.highCount F
  high : Reduction.highCount F ≤ 39
  order28 : WitnessCore.OrderFloor F 28

theorem Reduced.anchor (r : Reduced G F) (v : V)
    (p : degree F v = Reduction.bareDegree F v) (b : Reduction.bareDegree F v = 13) :
    Reduction.bareDegree F v - highBare F v ≤ 4 := by
  obtain ⟨k,c,_,_,_,_,_,_,_,_,stop,_⟩ := r.output
  exact fourLow k c stop v p b

/-- In the low-excess case there is no latitude to add a single extra
internal mark. In particular the assertion concerns every individual Q. -/
theorem exhaust (f : Facts F) (e : exc (J F) = 18) {Q : Host} (w : Witness F Q) :
    Q = J F := by
  have le := inside w
  have size := f.span (by omega) Q w
  have bound := f.individual Q w
  have eq := orderJ f.free
  unfold exc twice at bound e
  refine Graph.ext le ?_
  intro x y xy
  apply Classical.byContradiction
  intro no
  have := pairs_lt (P := Q.adj) (R := (J F).adj) (fun _ _ h => le h) xy no
  omega

structure Shape33 (F : Host) : Prop where
  size : supportSize F = 34
  tight : exc (J F) = 18
  noCross : crossing F = 0
  debtLo : 18 ≤ debt F
  debtHi : debt F ≤ 22
  pureFloor : 69 + debt F ≤ (pureX F : Int)
  widths : Selection.width F = 1362 ∨ Selection.width F = 1366 ∨ Selection.width F = 1370

def Gains33 (F : Host) : Prop :=
  ∀ x, high F x → 0 < Selection.r F x →
    4 * (ComparisonFloors.val Selection32.reduced12 (66-degree F x) : Int) +
      2 * omitGain (2 * (Selection.r F x : Int) - 5) +
      2 * neighbours F (fun v => (degree F v : Int) + Reduction.bareDegree F v) x
      ≤ Selection.width F

structure At33 : Prop where
  thin : ∀ G F, Reduced G F → Reduction.highCount F = 33 →
    remaining33 (supportSize F) (exc (J F)) (debt F - exc (J F)) →
    8 ≤ crossing F → crossing F ≤ debt F - exc (J F) → False
  transport : ∀ G F, Reduced G F → Reduction.highCount F = 33 → Pure33 F →
    exc (J F) = 18 ∧ 413 ≤ edges F ∧ edges F ≤ 415
  omission : ∀ G F, Reduced G F → Reduction.highCount F = 33 → Shape33 F → Pure33 F →
    (∀ Q, Witness F Q → Q = J F) → Gains33 F → False

noncomputable def bareInside (F : Host) : Int :=
  edges (cut (Trim.bare F) (support (marked F)))

structure At34 : Prop where
  trim : ∀ G F, Reduced G F → Reduction.highCount F = 34 → cell F ∈ Prices34.points
  mixed : ∀ G F, Reduced G F → Reduction.highCount F = 34 →
    cell F ∈ Prices34.points → crossing F = 5 → supportSize F = 32 →
    ∀ x, Selection.inactive F x → degree (marked F) x = 5 →
      (∀ v, ¬ active F v → v ≠ x → degree F v = Reduction.bareDegree F v) → False
  lift : ∀ G F, Reduced G F → Reduction.highCount F = 34 → supportSize F = 33 →
    cell F ∈ Prices34.points → Selection.width F ≤ (cell F).width →
    bareInside F ≤ 25 → (∀ Q, Witness F Q → order Q = supportSize F) →
    ∀ s ∈ Prices34.route (cell F), bareInside F ≤ s.card.cap →
      Prices34.Realizes s.card (cell F) (bareInside F) (Prices34.enumerated s)

theorem initial34 (l : Lower) (f : Facts F) (stop : NoSigning F) (done : Complete F)
    (h : Reduction.highCount F = 34) (size : supportSize F = 33) (hp : cell F ∈ Prices34.points) :
    bareInside F ≤ 25 := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  exact Initial34.initial f done stop h size hp src.pure L
    (Selection32.validReduced12 l.nine l.ten)

theorem exclude34 (l : Lower) (m : At34) (r : Reduced G F)
    (stop : NoSigning F) (done : Complete F) (h : Reduction.highCount F = 34) : False := by
  have hp := m.trim G F r h
  have opts : Prices34.points.all (fun p => decide (p.c = 0 ∨ p.c = 5)) = true := by decide +kernel
  have cases : crossing F = 0 ∨ crossing F = 5 := of_decide_eq_true (List.all_eq_true.mp opts _ hp)
  have f := r.facts
  have size : supportSize F = 33 := by
    have top := f.top
    have cut := small_cut_bounds f.free f.cap stop done (show crossing F ≤ 7 by omega)
    apply Classical.byContradiction
    intro no
    have five : crossing F = 5 := by omega
    obtain ⟨v,hv,deg,others⟩ := mixed34 f.free stop five
    have low : ¬ high F v := by
      intro high
      have z : count (Selection.inactive F) = 0 := by
        apply count_empty
        intro w l
        have ne : w ≠ v := fun e => l.2 (e.symm ▸ high)
        apply l.2
        change 6 ≤ Reduction.bareDegree F w
        rw [← others w l.1 ne]
        exact degree_ge f.free f.cap done w
      have := Across.inactive_count f.free f.cap
      omega
    exact m.mixed G F r h hp five (by omega) v ⟨hv,low⟩ deg others
  have all : Prices34.points.all (fun p => decide (p.e ≤ 22)) = true := by decide +kernel
  have e : exc (J F) ≤ 22 := of_decide_eq_true (List.all_eq_true.mp all _ hp)
  have width := cell_width r.facts.free r.facts.cap stop size hp
  have bare := initial34 l r.facts stop done h size hp
  have cap : bareInside F ≤ (cell F).initial := by
    unfold Prices34.Point.initial
    split <;> omega
  exact Prices34.table_exclusion hp (b := bareInside F)
    ⟨Int.natCast_nonneg _,cap,
      m.lift G F r h size hp width bare (r.facts.span (by omega))⟩

open Partition

/-- Exact key of the graph and the length of this particular legal run. -/
noncomputable def keyOf (F : Host) (xs : List V) : Partition.Key :=
  ⟨Reduction.highCount F,supportSize F,(criticalExcess F).toNat,(debt F).toNat,
    (exc (J F)).toNat,xs.length⟩

structure Run (F : Host) (xs : List V) : Prop where
  legal : History F (fun _ => True) xs
  positive : 1 ≤ xs.length
  short : xs.length + 27 ≤ supportSize F
  paid : 18 + 8 * ((xs.length : Int) - 1) ≤ criticalExcess F

/-- Retain the same original host, completion and sequence at every label.
No arbitrary choice of a realization predicate is needed. -/
structure Placement where
  original : Host
  reduced : Host
  steps : List V

def Eligible (p : Placement) : Prop :=
  Reduced p.original p.reduced ∧ 35 ≤ Reduction.highCount p.reduced ∧ Run p.reduced p.steps

/-- Every signed quantity must agree exactly with its natural table coordinate. -/
structure Realizes (p : Placement) (key : Partition.Key) (x : Nat) : Prop where
  eligible : Eligible p
  highs : key.h = Reduction.highCount p.reduced
  activeCount : key.a = supportSize p.reduced
  unionExcess : (key.E : Int) = criticalExcess p.reduced
  deficit : (key.D : Int) = debt p.reduced
  induced : (key.e : Int) = exc (J p.reduced)
  length : key.j = p.steps.length
  pure : x = pureX p.reduced
  nested : 18 ≤ key.E ∧ key.E ≤ key.e ∧ key.e ≤ key.D
  cut : crossing p.reduced ≤ 7 →
    (crossing p.reduced = 0 ∧ key.a + key.h = 67) ∨
    (5 ≤ crossing p.reduced ∧ count (exposed p.reduced) = 1 ∧ 66 ≤ key.a + key.h)
  balance : (key.D : Int) = (key.e : Int) + crossing p.reduced +
    shortfall p.reduced (active p.reduced)

theorem realize {p : Placement} (hp : Eligible p) :
    Realizes p (keyOf p.reduced p.steps) (pureX p.reduced) := by
  have f := hp.1.facts
  have paid := hp.2.2.paid
  have pos := hp.2.2.positive
  have sub : Sub (critical p.reduced) (J p.reduced) :=
    fun _ _ ⟨_,w,e⟩ => inside w e
  have le : criticalExcess p.reduced ≤ exc (J p.reduced) := by
    unfold exc
    rw [orderJ f.free]
    exact Int.sub_le_sub_right (twice_mono sub) _
  have debtBound := internal_le_debt f.free f.cap
  have bal := debt_identity p.reduced
  rw [crossing_identity f.free] at bal
  obtain ⟨_,_,_,_,_,_,_,_,_,_,stop,done,_⟩ := hp.1.output
  have cut := small_cut_bounds f.free f.cap stop done
  refine ⟨hp,rfl,rfl,?_,?_,?_,rfl,rfl,?_,cut,?_⟩ <;> simp only [keyOf] <;> omega

noncomputable def ledger : Table :=
  ((H35.table ++ H36.table) ++ H37.table) ++ (H38.table ++ H39.table)

theorem verified : Block ledger 38482906972160 43980465111040 9734 88877 :=
  ((H35.verified.append H36.verified).append H37.verified).append
    (H38.verified.append H39.verified)

structure Terminal : Prop where
  coverage : ∀ p key x, Realizes p key x → Contains (inputs ledger) key x
  at35 : Sound H35.table Realizes
  at36 : Sound H36.table Realizes
  at37 : Sound H37.table Realizes
  at38 : Sound H38.table Realizes
  at39 : Sound H39.table Realizes

theorem excludeLater (t : Terminal) (r : Reduced G F) (lo : 35 ≤ Reduction.highCount F) : False := by
  have f := r.facts
  have top := f.top
  obtain ⟨xs,legal,pos,n,e⟩ := run f.free f.cap r.order28 f.individual f.bad (by omega)
  have entry : Bridge ledger Eligible Realizes :=
    fun p hp => ⟨_,_,t.coverage p _ _ (realize hp),realize hp⟩
  have certified : Sound ledger Realizes :=
    ((t.at35.append t.at36).append t.at37).append (t.at38.append t.at39)
  exact verified.toClosed.exclude entry certified ⟨G,F,xs⟩ ⟨r,lo,legal,pos,n,e⟩

end Erdos151.Order67.Master
