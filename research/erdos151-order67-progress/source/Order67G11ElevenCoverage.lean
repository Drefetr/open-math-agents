import Order67G11ElevenPhysical
import Order67G11ElevenReserve
import Order67G11ElevenColourPhysical

/-! One certificate schedule is applied to the same physical graph and
retained sets, including the cold transfer and the hit-rich payment. -/
namespace Erdos151.Order67.G11.Eleven
open Finset SimpleGraph G12 G11Core Generalisation12.Luna RootedColoring
open Extended (zTotal raw_funds)
open Frontier.Transfer (psi)
open Erdos151.Order67.G11.Pure
open Erdos151.Order67.G11.Triple
open Erdos151.Order67.G11.Frontier.Transfer.Third (rich)
open scoped Classical

def Allowed (Z a c j : Nat) : Prop :=
  Eight.Ready Z a c false ∧
  (j = 0 ∨ (j = 1 ∧ a = 6 ∧ (c = 5 ∨ c = 6) ∧ Z < 23) ∨
    (j = 2 ∧ a = 6 ∧ c = 4 ∧ Z < 29))

def Fits (x z : Nat) (small : Bool) (a c j : Nat) (r : TwentyFive.Requirement) : Prop :=
  ∃ T rho zRate l h k lim, Valid 26 T rho zRate r small a c j l h k lim ∧
    population 26 T zRate r z x < 0

def ColourFits (x z a c j : Nat) (early : Bool) : Prop :=
  ∃ T rho zRate l h k, Colour.Valid 26 T rho zRate a c j l h k early ∧
    T.square = 0 ∧ T.width = Colour.factor early * Colour.unit T early ∧
    Colour.population 26 T zRate z early x < 0

def Covered (x Z : Nat) (s : Bool) (r : TwentyFive.Requirement) : Prop :=
  ∃ z a c j, Fits x z s a c j r ∧ z ≤ Z ∧ Allowed Z a c j

def ColourCovered (x Z : Nat) (early : Bool) : Prop :=
  ∃ z a c j, ColourFits x z a c j early ∧ z ≤ Z ∧ Allowed Z a c j

variable {x z Z a c j : Nat} {s early : Bool} {r : TwentyFive.Requirement}

theorem Fits.use (ok : Fits x z s a c j r) (h : z ≤ Z) (ready : Allowed Z a c j) :
    Covered x Z s r := ⟨_,_,_,_,ok,h,ready⟩

theorem ColourFits.use (ok : ColourFits x z a c j early) (h : z ≤ Z) (ready : Allowed Z a c j) :
    ColourCovered x Z early := ⟨_,_,_,_,ok,h,ready⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)

include h4 limit hc



theorem bound_zero (k : Nat) {r : TwentyFive.Requirement}
    (h : TwentyFive.Satisfied G X r) : Bound G X r 0 k := by
  refine ⟨?_,h.triangle,h.odd,h.miss⟩
  have hh := h.amount
  unfold TwentyThree.Satisfied at hh
  simpa [TwentyFive.Requirement.row] using hh

omit X h4 limit hc in
theorem transfer_sum_eq (T : TwentyFive.Offer) (P : Schedule)
    (r : TwentyFive.Requirement) (s : Bool) :
    (∑ v, (plan T.scale P r s).transfer (flag (live G univ) v) (G.degree v)
      (bareDegree G v) (highBareContacts G v)) =
    Int.ofNat (T.scale * (coldCoeff r * coldSet G)) := by
  simp only [plan]
  rw [← Finset.sum_filter]
  rw [show univ.filter (fun v => flag (live G univ) v = true) = live G univ by
    ext v; simp [flag]]
  have hcast : (∑ v ∈ live G univ, Int.ofNat (T.scale * coldCoeff r *
      coldWeight (G.degree v) (bareDegree G v))) =
      Int.ofNat (∑ v ∈ live G univ, T.scale * coldCoeff r *
        coldWeight (G.degree v) (bareDegree G v)) := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_sum]
  rw [hcast]
  apply congrArg Int.ofNat
  rw [coldSet]
  rw [← Finset.mul_sum]
  ring

theorem Covered.stop (he : (Band.heavySet G).card = x)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m)
    (ok : Covered x (zTotal G) s r) (ne : (live G univ).Nonempty)
    (req : Bound G X {Seven.unrestricted r with target :=
      (Seven.unrestricted r).target + Eight.assess G (Nine.tax s)}
      (coldCoeff (Seven.unrestricted r)) (coldSet G))
    (enough : r.target = reqHit11.target → ∀ v, flag (live G univ) v = true →
      G.degree v = 13 → bareDegree G v = 5 → highBareContacts G v = 3 →
      3 ≤ (univ.filter (rich G v)).card) : False := by
  subst x
  obtain ⟨z,a,c,j,⟨T,rho,zRate,l,h,k,lim,valid,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.1.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (Eight.clipped G h4 limit first more)
  let P : Schedule := ⟨a,c,j,l,h,k,lim⟩
  let U := plan T.scale P r s
  have pairsOk : Eleven.checkPairs T.base.L T.rebate rho P.stage P.lam4 P.lam5 P.lam6 P.limitRate = true := by
    simpa [P, plan] using valid.pairsOk
  have allRich : P.limitRate ≠ 0 → ∀ v, flag (live G univ) v = true →
      G.degree v = 13 → bareDegree G v = 5 → highBareContacts G v = 3 →
      3 ≤ (univ.filter (rich G v)).card := by
    intro hlim v hv hd13 hb5 ht3
    have hoff := valid.off
    simp only [U, plan] at hoff
    rcases hoff with h0 | ht
    · exact (hlim h0).elim
    · exact enough (by simpa [Seven.unrestricted] using ht) v hv hd13 hb5 ht3
  have low : ∀ v, let A := live G univ
      let f := flag A v
      let d := G.degree v
      let b := bareDegree G v
      let t := highBareContacts G v
      U.bonus T.base.L rho f d b t ≤
        P.bonus T.base.L f d b t + Triple.lowReserve G X (paidRate G A T.base.L v) rho v := by
    intro v A f d b t
    have hsub : active T.base.L rho f d b t ≤
        Triple.lowReserve G X (paidRate G (live G univ) T.base.L v) rho v := by
      unfold active
      split
      · next hv =>
        exact rate_paid G X h4 limit hc (base pairsOk) (live G univ) v hv.1 (by omega)
      · exact Nat.zero_le _
    change P.bonus T.base.L f d b t + active T.base.L rho f d b t ≤ _
    exact Nat.add_le_add_left hsub _
  have paid : Eight.Settled G X T.base.L T.rebate U rho := by
    apply settle (P:=P) G X _ _ h4 limit hc pairsOk ready.2 allRich rfl low
  have hcold : coldCoeff (Seven.unrestricted r) = coldCoeff r := rfl
  have transferEq : (∑ v, U.transfer (flag (live G univ) v) (G.degree v)
      (bareDegree G v) (highBareContacts G v)) =
      Int.ofNat (T.scale * (coldCoeff (Seven.unrestricted r) * coldSet G)) := by
    dsimp only [U]
    rw [transfer_sum_eq G T P r s, hcold]
  refine exclude_extra (r:=Seven.unrestricted r) (T:=T) (P:=U)
    G X h4 limit hc F (coldCoeff (Seven.unrestricted r)) (coldSet G)
    ne valid paid req le neg transferEq

theorem ColourCovered.stop (he : (Band.heavySet G).card = x)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m)
    (ok : ColourCovered x (zTotal G) early)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c)
    (bound : 3*(Colour.lower early + ∑ v, psi (G.degree v) (bareDegree G v)) ≤
      Colour.factor early * Flow.afterLeaves X) : False := by
  subst x
  obtain ⟨z,a,c,j,⟨T,rho,zRate,l,h,k,valid,free,width,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.1.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (Eight.clipped G h4 limit first more)
  exact Colour.exclude (P:=⟨a,c,j,l,h,k,0⟩) G X h4 limit hc F valid free width bound
    ready.2 le neg good

end Erdos151.Order67.G11.Eleven
