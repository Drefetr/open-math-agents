import SortedFee

/-! A certified decision tree splits the integral preliminary counts.
    Each leaf uses an affine bound on either side of a cut in H+A.
    A signed cap can restrict H on a subbranch. -/
namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap21.Replay
open MaxScreen Maximum LiveCell Second
set_option maxRecDepth 65536

structure Quote where
  base : Affine
  charge : Charge
  charged : Bool

def reduceQuote (p : Plan) (r : Terms) (s : Charge) : Quote :=
  ⟨⟨p.low,p.ceiling,decide (p.high ≠ 0),r.target p+p.credit-P.total p.l 94 35-s.refund r p,
    r.light p,r.broad p,p.fringe,p.rate,p.bare⟩,s,decide (r.reserve ≠ 0)⟩

def zero : Charge := ⟨0,0,0,0,0,0,0,0,0,0,0,0,10⟩

def Quote.valid (q : Quote) : Prop :=
  (∃ (c : Caps) (r : Terms) (s : Charge), PricedRows r c ∧ r.ready c.p ∧
    checked c.p r s = true ∧ reduceQuote c.p r s = q) ∨
  (∃ a : Affine, a.proved ∧ q = ⟨a,zero,false⟩)

theorem reuse {r : Affine} (ok : r.proved) : Quote.valid ⟨r,zero,false⟩ :=
  Or.inr ⟨r,ok,rfl⟩

structure Credit (D : ℤ) (L : Profile) (U : Entries) (z : CutRow) (i : Counts)
    : Prop extends Band D L i where
  bill : ∀ sec, i.atMostOne sec → Debit D L U z sec

set_option maxHeartbeats 7000000

def Quote.fits (r : Quote) (v : Point) (top : Counts) (cap : ℤ) (band : ℕ) :=
  r.base.low ≤ (if band = 6 then -20 else (band:ℤ)) ∧ (band:ℤ) ≤ r.base.high ∧
  (r.base.needsHigh = false ∨ v.flags.high = true) ∧
  (0 ≤ r.base.fringe ∨ v.flags.fringe = false ∨ cap < 0) ∧ r.charge.valid top ∧
    (r.charged = false ∨ r.charge.second = 10 ∨ top.atMostOne r.charge.second)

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


private theorem mono_one {sec : ℕ} (box : Between i bot top) (ok : top.atMostOne sec) :
    i.atMostOne sec := by
  obtain ⟨l0,h0,l1,h1,l2,h2,l3,h3,l4,h4,l5,h5,l6,h6,l7,h7,l8,h8,l9,h9,l10,h10,l11,h11⟩ := box
  unfold Counts.atMostOne at ok ⊢
  rcases ok with ⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩
  · left; exact ⟨e,h2.trans h⟩
  · right; left; exact ⟨e,h3.trans h⟩
  · right; right; left; exact ⟨e,h4.trans h⟩
  · right; right; right; left; exact ⟨e,h5.trans h⟩
  · right; right; right; right; left; exact ⟨e,h6.trans h⟩
  · right; right; right; right; right; left; exact ⟨e,h7.trans h⟩
  · right; right; right; right; right; right; left; exact ⟨e,h8.trans h⟩
  · right; right; right; right; right; right; right; left; exact ⟨e,h9.trans h⟩
  · right; right; right; right; right; right; right; right; left; exact ⟨e,h10.trans h⟩
  · right; right; right; right; right; right; right; right; right; exact ⟨e,h11.trans h⟩

/-- No host can need two losses against height 36. Even in the high
branch the greatest allowed initial score is 39. -/
private theorem automatic (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) : Debit D L U z 10 := by
  obtain ⟨x,hx,_,hi⟩ := firstScore profile
  have le := firstUnit.le profile.1.live.1.1.1.2.1.1 unit hx
  have cap : initial z ≤ 39 := by split at hi <;> omega
  have free : ws L (ImmediateFee.due (10+26) 1 0) ≤ ws L (fun _ => 0) := by
    apply Seven.ws_mono
    intro i hi
    unfold ImmediateFee.due
    split
    · rename_i gone
      have le := of_decide_eq_true (List.all_eq_true.mp unit.2 i hi) (Or.inr gone)
      unfold ImmediateFee.charge Erdos151.Adaptive.Immediate.need
      omega
    · exact le_rfl
  have eq : ws L (fun _ => 0) = 0 := by
    clear * - L
    induction L <;> simp_all [ws]
  have paid : 0 ≤ (jointSeven L (tags U)).slack2 :=
    sub_nonneg.mpr profile.1.live.1.1.2
  unfold Debit
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg ?_ (le_max_left _ _))
  · change 2*ws L (ImmediateFee.due (10+26) 1 0) ≤ _
    omega
  · have := profile.1.live.1.1.1.2.1.1
    omega

theorem Quote.upper {r : Quote} (ok : r.valid)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (hx : v.bound ≤ X) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (box : Between i bot top) (branch : onSide h cap) (ht : Credit D L U z i) (use : r.fits v top cap band) : r.gap v bot top cap (h+a) ≤ 0 := by
  obtain ⟨left,right,flag,sign,charge,allowed⟩ := use
  rcases ok with ⟨c,r,s,cert,ready,paid,rfl⟩|⟨aa,⟨c,cert,ready,rfl⟩,rfl⟩
  · simp only [reduceQuote,decide_eq_false_iff_not,not_not] at left right flag sign charge allowed
    have usable : c.p.usable z := by
      unfold bandOf at hb
      split at left <;> exact ⟨by omega,Or.inr (by omega)⟩
    have fringe := edge_le (v:=v) profile branch c.p.fringe sign
    have bare := mul_le_mul_of_nonneg_left (show (v.bound:ℤ) ≤ X by omega) (Int.natCast_nonneg c.p.bare)
    have debt : r.reserve = 0 ∨ Debit D L U z s.second := by
      rcases allowed with free|hi|ok
      · exact Or.inl free
      · right; rw [hi]; exact automatic profile unit
      · exact Or.inr (ht.bill s.second (mono_one box ok))
    have bound := pricedBound paid charge ht.toBand box cert ready debt flag usable unit profile
    simp only [gap,reduceQuote,Nat.cast_add]
    linarith only [bound,fringe,bare]
  · simp only [Maximum.reduce,decide_eq_false_iff_not,not_not] at left right flag sign
    have usable : c.p.usable z := by
      unfold bandOf at hb
      split at left <;> exact ⟨by omega,Or.inr (by omega)⟩
    have fringe := edge_le (v:=v) profile branch c.p.fringe sign
    have bare := mul_le_mul_of_nonneg_left (show (v.bound:ℤ) ≤ X by omega) (Int.natCast_nonneg c.p.bare)
    have bound := cert.bound ready flag usable unit profile
    simp [gap,Maximum.reduce,zero,Charge.gain,pay]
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
    (box : Between i bot top) (branch : onSide h cap) (ht : Credit D L U z i) : False := by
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
  | neg | zero | one | two | three | four | five | six | seven | eight | nine | ten

def Axis.value (ax : Axis) (c : Counts) :=
  match ax with
  | .neg => c.c0
  | .zero => c.c1
  | .one => c.c2
  | .two => c.c3
  | .three => c.c4
  | .four => c.c5
  | .five => c.c6
  | .six => c.c7
  | .seven => c.c8
  | .eight => c.c9
  | .nine => c.c10
  | .ten => c.c11

def Axis.below (ax : Axis) (c : Counts) (j : ℕ) :=
  match ax with
  | .neg => (⟨min c.c0 j,min c.c1 j,min c.c2 j,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .zero => (⟨c.c0,min c.c1 j,min c.c2 j,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .one => (⟨c.c0,c.c1,min c.c2 j,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .two => (⟨c.c0,c.c1,c.c2,min c.c3 j,min c.c4 j,min c.c5 j,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .three => (⟨c.c0,c.c1,c.c2,c.c3,min c.c4 j,min c.c5 j,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .four => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,min c.c5 j,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .five => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,c.c5,min c.c6 j,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .six => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,c.c5,c.c6,min c.c7 j,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .seven => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,c.c5,c.c6,c.c7,min c.c8 j,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .eight => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,c.c5,c.c6,c.c7,c.c8,min c.c9 j,min c.c10 j,min c.c11 j⟩ : Counts)
  | .nine => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,c.c5,c.c6,c.c7,c.c8,c.c9,min c.c10 j,min c.c11 j⟩ : Counts)
  | .ten => (⟨c.c0,c.c1,c.c2,c.c3,c.c4,c.c5,c.c6,c.c7,c.c8,c.c9,c.c10,min c.c11 j⟩ : Counts)

def Axis.above (ax : Axis) (c : Counts) (j : ℕ) :=
  match ax with
  | .neg => (⟨max c.c0 (j+1),c.c1,c.c2,c.c3,c.c4,c.c5,c.c6,c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .zero => (⟨max c.c0 (j+1),max c.c1 (j+1),c.c2,c.c3,c.c4,c.c5,c.c6,c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .one => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),c.c3,c.c4,c.c5,c.c6,c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .two => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),c.c4,c.c5,c.c6,c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .three => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),c.c5,c.c6,c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .four => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),c.c6,c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .five => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1),c.c7,c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .six => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1),max c.c7 (j+1),c.c8,c.c9,c.c10,c.c11⟩ : Counts)
  | .seven => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1),max c.c7 (j+1),max c.c8 (j+1),c.c9,c.c10,c.c11⟩ : Counts)
  | .eight => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1),max c.c7 (j+1),max c.c8 (j+1),max c.c9 (j+1),c.c10,c.c11⟩ : Counts)
  | .nine => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1),max c.c7 (j+1),max c.c8 (j+1),max c.c9 (j+1),max c.c10 (j+1),c.c11⟩ : Counts)
  | .ten => (⟨max c.c0 (j+1),max c.c1 (j+1),max c.c2 (j+1),max c.c3 (j+1),max c.c4 (j+1),max c.c5 (j+1),max c.c6 (j+1),max c.c7 (j+1),max c.c8 (j+1),max c.c9 (j+1),max c.c10 (j+1),max c.c11 (j+1)⟩ : Counts)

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
    (ht : Credit D L U z i) (box : Between i bot top) (paid : tr.check rs v band bot top) : False := by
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

def bottom : Counts := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
def ceiling : Counts := ⟨6,6,6,6,6,6,6,6,6,6,6,6⟩

def screen (rs : List Quote) (v : Point) (ts : List Tree) :=
  (interval 6 (if v.flags.high then 13 else 11)).all fun band =>
    match ts[band-6]? with
    | some tr => tr.check rs v band bottom ceiling
    | none => false

theorem screen_sound {ts : List Tree} (valid : ∀ r ∈ rs, r.valid)
    (ok : screen rs v ts) (hx : v.bound ≤ X)
    (unit : firstUnit D L z)
    (prior : jointBare v.pair v.flags h a X 177 D L U sharp)
    (ht : Credit D L U z i) : False := by
  obtain ⟨x,hx',a,b⟩ := firstScore prior
  have pos := prior.1.live.1.1.1.2.1.1
  have l := firstUnit.le pos unit hx'
  have h := firstUnit.le pos hx' unit
  have lo : -20 ≤ initial z - 26 := by omega
  have hi : initial z - 26 ≤ (if v.flags.high then 13 else 11) := by omega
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
end Erdos151.Cap21.Limit.Sorted
