import order67_lean.master.TrialBound34
import order67_lean.master.CaseData

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G F : Host}

noncomputable def bareInside (F : Host) : Int :=
  edges (cut (Trim.bare F) (support (marked F)))

/-- After the comparison prices the only trial rows needed have zero
crossing and a certified width on the actual host. -/
structure At34 : Prop where
  positive : ∀ G F, Reduced G F → Reduction.highCount F = 34 →
    exc (J F) ≤ 24 → debt F ≤ 37 → 0 < crossing F → False
  lift : ∀ G F, Reduced G F → Reduction.highCount F = 34 → Trial34 F →
    Selection.width F ≤ (cell F).width →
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

theorem exclude34 (a : Local) (l : Lower) (m : At34) (r : Reduced G F)
    (stop : NoSigning F) (done : Complete F) (h : Reduction.highCount F = 34) : False := by
  obtain ⟨e,db⟩ := bounded34 a l r.facts stop done h r.order28
  have z : crossing F = 0 := Int.le_antisymm
    (Int.le_of_not_gt (m.positive G F r h e db)) (crossing_nonneg F)
  have t := trial34 a l r.facts stop done h e db z
  have hp := t.point
  have size := t.size
  have width := cell_width r.facts.free r.facts.cap stop size hp
  have bare := initial34 l r.facts stop done h size hp
  have cap : bareInside F ≤ (cell F).initial := by
    unfold Prices34.Point.initial
    split <;> omega
  exact Prices34.table_exclusion hp (b := bareInside F)
    ⟨Int.natCast_nonneg _,cap,
      m.lift G F r h t width bare (r.facts.span e)⟩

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
