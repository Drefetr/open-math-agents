import SixthFee

/-! A certified decision tree splits the integral preliminary counts.
    Each leaf uses an affine bound on either side of a cut in H+A.
    A signed cap can restrict H on a subbranch. -/
namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap21.Replay
open MaxScreen Maximum LiveCell Second

structure Quote where
  base : Affine
  charge : Charge

def reduceQuote (p : Plan) (s : Charge) : Quote :=
  ⟨{ Maximum.reduce p with constant := (Maximum.reduce p).constant+35*s.rebate },s⟩

def Quote.valid (r : Quote) : Prop :=
  ∃ (c : Caps) (s : Charge), Certified c ∧ c.p.ready ∧
    (checkPre c.p s inputs = true ∨ s = ⟨0,0,0,0,0,0,0⟩) ∧ reduceQuote c.p s = r

theorem reuse {r : Affine} (ok : r.proved) : Quote.valid ⟨r,⟨0,0,0,0,0,0,0⟩⟩ := by
  obtain ⟨c,cert,ready,rfl⟩ := ok
  exact ⟨c,_,cert,ready,Or.inr rfl,by simp [reduceQuote]⟩

def Quote.fits (r : Quote) (v : Point) (top : Counts) (cap : ℤ) (band : ℕ) :=
  r.base.low ≤ (if band = 6 then -20 else (band:ℤ)) ∧ (band:ℤ) ≤ r.base.high ∧
  (r.base.needsHigh = false ∨ v.flags.high = true) ∧
  (0 ≤ r.base.fringe ∨ v.flags.fringe = false ∨ cap < 0) ∧ r.charge.valid top

instance (r : Quote) (v : Point) (top : Counts) (cap : ℤ) (band : ℕ) :
    Decidable (r.fits v top cap band) := by unfold Quote.fits Charge.valid; infer_instance

def edge (v : Point) (cap r : ℤ) : ℤ :=
  if 0 ≤ r then max cap (Fringe.floor v.pair v.flags)
  else if cap < 0 then -cap else Fringe.floor v.pair v.flags

def onSide (h : ℕ) (cap : ℤ) : Prop := if cap < 0 then h ≤ -cap else cap ≤ h

def Quote.gap (r : Quote) (v : Point) (bot top : Counts) (cap : ℤ) (size : ℕ) : ℤ :=
  let a := r.base
  a.constant + a.light*v.pair.light + a.broad*v.pair.broad +
    a.fringe*edge v cap a.fringe + a.rate*size + (a.bare:ℤ)*v.bound + r.charge.gain bot top

variable {v : Point} {h a X : ℕ} {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}
  {z : CutRow} {band : ℕ} {bot top i : Counts} {cap : ℤ}

private theorem edge_le (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (branch : onSide h cap) (r : ℤ) (sign : 0 ≤ r ∨ v.flags.fringe = false ∨ cap < 0) :
    r*edge v cap r ≤ r*h := by
  unfold edge onSide at *
  have floor := profile.1.1.lower
  split
  · exact mul_le_mul_of_nonneg_left (by split at branch <;> omega) (by assumption)
  split
  · exact mul_le_mul_of_nonpos_left (by split at branch <;> omega) (by omega)
  · exact minimumRate profile r (by tauto)

set_option maxHeartbeats 1800000
theorem Quote.upper {r : Quote} (ok : r.valid)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (hx : v.bound ≤ X) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (box : Between i bot top) (branch : onSide h cap) (ht : Band D L i) (use : r.fits v top cap band) : r.gap v bot top cap (h+a) ≤ 0 := by
  obtain ⟨c,s,cert,ready,paid,rfl⟩ := ok
  obtain ⟨left,right,flag,sign,charge⟩ := use
  simp only [reduceQuote,Maximum.reduce,decide_eq_false_iff_not,not_not] at left right flag sign charge
  have usable : c.p.usable z := by
    unfold bandOf at hb
    split at left <;> exact ⟨by omega,Or.inr (by omega)⟩
  have fringe := edge_le (v:=v) profile branch c.p.fringe sign
  have bare := mul_le_mul_of_nonneg_left (show (v.bound:ℤ) ≤ X by omega) (Int.natCast_nonneg c.p.bare)
  simp only [gap,reduceQuote,Maximum.reduce,Nat.cast_add]
  rcases paid with paid|rfl
  · have bound := pricedBound paid charge ht box cert ready flag usable unit profile
    linarith only [bound,fringe,bare]
  · have bound := cert.bound ready flag usable unit profile
    simp [Charge.gain,pay]
    linarith only [bound,fringe,bare]

def test (s : Step) (rs : List Quote) (v : Point) (bot top : Counts) (cap : ℤ) (band : ℕ) :=
  match rs[s.lower]?, rs[s.upper]? with
  | some l, some u =>
    decide (l.fits v top cap band ∧ u.fits v top cap band ∧
      0 < l.gap v bot top cap (if l.base.rate < 0 then s.cut else 0) ∧
      0 ≤ u.base.rate ∧ 0 < u.gap v bot top cap (s.cut+1))
  | _, _ => false

variable {rs : List Quote}

theorem test_sound (valid : ∀ r ∈ rs, r.valid) (s : Step) (check : test s rs v bot top cap band)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (hx : v.bound ≤ X) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (box : Between i bot top) (branch : onSide h cap) (ht : Band D L i) : False := by
  unfold test at check
  split at check
  · rename_i l u hl hu
    obtain ⟨left,right,gl,sign,gu⟩ := of_decide_eq_true check
    by_cases size : h+a ≤ s.cut
    · have gap := Quote.upper (valid l (List.mem_of_getElem? hl)) profile unit hx lo hb box branch ht left
      have le : l.base.rate * ((if l.base.rate < 0 then s.cut else 0 : ℕ):ℤ) ≤
          l.base.rate * (↑(h+a:ℕ):ℤ) := by
        split
        · exact mul_le_mul_of_nonpos_left (by exact_mod_cast size) (by omega)
        · exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      dsimp only [Quote.gap] at gl gap
      omega
    · have gap := Quote.upper (valid u (List.mem_of_getElem? hu)) profile unit hx lo hb box branch ht right
      have le := mul_le_mul_of_nonneg_left (show ((s.cut+1:ℕ):ℤ) ≤ ↑(h+a:ℕ) by omega) sign
      dsimp only [Quote.gap] at gu gap
      omega
  · contradiction


inductive Axis where
  | one | two | three | four | five | six

def Axis.value (ax : Axis) (c : Counts) :=
  match ax with
  | .one => c.c1
  | .two => c.c2
  | .three => c.c3
  | .four => c.c4
  | .five => c.c5
  | .six => c.c6

def Axis.below (ax : Axis) (c : Counts) (j : ℕ) :=
  match ax with
  | .one => (⟨min c.c1 j,min c.c2 j,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j⟩ : Counts)
  | .two => (⟨c.c1,min c.c2 j,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j⟩ : Counts)
  | .three => (⟨c.c1,c.c2,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j⟩ : Counts)
  | .four => (⟨c.c1,c.c2,c.c3,min c.c4 j,min c.c5 j,min c.c6 j⟩ : Counts)
  | .five => (⟨c.c1,c.c2,c.c3,c.c4,min c.c5 j,min c.c6 j⟩ : Counts)
  | .six => (⟨c.c1,c.c2,c.c3,c.c4,c.c5,min c.c6 j⟩ : Counts)

def Axis.above (ax : Axis) (c : Counts) (j : ℕ) :=
  match ax with
  | .one => (⟨max c.c1 (j+1),c.c2,c.c3,c.c4,c.c5,c.c6⟩ : Counts)
  | .two => (⟨max c.c1 (j+1),max c.c2 (j+1),c.c3,c.c4,c.c5,c.c6⟩ : Counts)
  | .three => (⟨max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),c.c4,c.c5,c.c6⟩ : Counts)
  | .four => (⟨max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),c.c5,c.c6⟩ : Counts)
  | .five => (⟨max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),c.c6⟩ : Counts)
  | .six => (⟨max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1)⟩ : Counts)

theorem partition (box : Between i bot top) (h : i.ordered) (ax : Axis) (j : ℕ) :
    Between i bot (ax.below top j) ∨ Between i (ax.above bot j) top := by
  unfold Between at *
  unfold Counts.ordered at h
  by_cases le : ax.value i ≤ j
  · left
    cases ax <;> simp only [Axis.value,Axis.below] at le ⊢ <;> omega
  · right
    cases ax <;> simp only [Axis.value,Axis.above] at le ⊢ <;> omega

inductive Tree where
  | leaf (step : Step)
  | fringe (j : ℕ) (a b : Step)
  | fork (ax : Axis) (j : ℕ) (left right : Tree)

def Tree.check (rs : List Quote) (v : Point) (band : ℕ) (bot top : Counts) : Tree → Bool
  | .leaf s => test s rs v bot top 0 band
  | .fringe j a b => decide (0 < j) && test a rs v bot top (-j) band &&
      test b rs v bot top (j+1) band
  | .fork ax j left right => left.check rs v band bot (ax.below top j) &&
      right.check rs v band (ax.above bot j) top

theorem Tree.sound (tr : Tree) (valid : ∀ r ∈ rs, r.valid)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (hx : v.bound ≤ X) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (ht : Band D L i) (box : Between i bot top) (paid : tr.check rs v band bot top) : False := by
  induction tr generalizing bot top with
  | leaf s =>
    exact test_sound valid s paid profile unit hx lo hb box (by simp [onSide]) ht
  | fringe j a b =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at paid
    by_cases hj : h ≤ j
    · exact test_sound valid a paid.1.2 profile unit hx lo hb box (by unfold onSide; split <;> omega) ht
    · exact test_sound valid b paid.2 profile unit hx lo hb box (by unfold onSide; split <;> omega) ht
  | fork ax j left right il ir =>
    rw [check,Bool.and_eq_true] at paid
    rcases partition box ht.ord ax j with le|gt
    · exact il le paid.1
    · exact ir gt paid.2

def bottom : Counts := ⟨0,0,0,0,0,0⟩
def ceiling : Counts := ⟨6,6,6,6,6,6⟩

def screen (rs : List Quote) (v : Point) (ts : List Tree) :=
  (interval 6 (if v.flags.high then 13 else 11)).all fun band =>
    match ts[band-6]? with
    | some tr => tr.check rs v band bottom ceiling
    | none => false

theorem screen_sound {ts : List Tree} (valid : ∀ r ∈ rs, r.valid)
    (ok : screen rs v ts) (hx : v.bound ≤ X)
    (prior : jointBare v.pair v.flags h a X 177 D L U sharp)
    (ht : Band D L i) : False := by
  obtain ⟨z,unit,lo,hi⟩ := firstScore prior
  have mem : bandOf z ∈ interval 6 (if v.flags.high then 13 else 11) := by
    unfold bandOf
    apply in_interval (by omega)
    split <;> split at hi <;> first | contradiction | omega
  have all := List.all_eq_true.mp ok _ mem
  split at all
  · rename_i tr _
    have box : Between i bottom ceiling := by
      have ord := ht.ord
      unfold Counts.ordered at ord
      simp only [Between,bottom,ceiling]
      omega
    exact tr.sound valid prior unit hx lo rfl ht box all
  · contradiction

#print axioms reuse
#print axioms Quote.upper
#print axioms test_sound
#print axioms partition
#print axioms Tree.sound
#print axioms screen_sound
end Erdos151.Cap21.Limit.StepSix
