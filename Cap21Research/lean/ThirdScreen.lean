import ThirdFee

/-! A point records the first excluded X. Split on the first score,
    the second score at four, and the third at two, three and four.
    An optional additional split at cap separates integral H values.
    Each pair of affine inequalities then handles every integer H+A. -/
namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap21.Replay
open MaxScreen Maximum LiveCell Second

structure Quote where
  base : Affine
  charge : Charge

def reduceQuote (p : Plan) (s : Charge) : Quote :=
  ⟨{ Maximum.reduce p with constant := (Maximum.reduce p).constant+s.bonus },s⟩

def Quote.valid (r : Quote) : Prop :=
  ∃ (c : Caps) (s : Charge), Certified c ∧ c.p.ready ∧
    (checkPre c.p s inputs = true ∨ s = ⟨0,0,0,0,0,0⟩) ∧ reduceQuote c.p s = r

theorem reuse {r : Affine} (ok : r.proved) : Quote.valid ⟨r,⟨0,0,0,0,0,0⟩⟩ := by
  obtain ⟨c,cert,ready,rfl⟩ := ok
  exact ⟨c,_,cert,ready,Or.inr rfl,by simp [reduceQuote,Charge.bonus]⟩

def Quote.fits (r : Quote) (v : Point) (t : ℕ) (large : Bool) (cap : ℤ) (band : ℕ) :=
  r.base.low ≤ (if band = 6 then -20 else (band:ℤ)) ∧ (band:ℤ) ≤ r.base.high ∧
  (r.base.needsHigh = false ∨ v.flags.high = true) ∧
  (0 ≤ r.base.fringe ∨ v.flags.fringe = false ∨ cap < 0) ∧ r.charge.valid t large

instance (r : Quote) (v : Point) (t : ℕ) (large : Bool) (cap : ℤ) (band : ℕ) :
    Decidable (r.fits v t large cap band) := by unfold Quote.fits Charge.valid; infer_instance

def edge (v : Point) (cap r : ℤ) : ℤ :=
  if 0 ≤ r then max cap (Fringe.floor v.pair v.flags)
  else if cap < 0 then -cap else Fringe.floor v.pair v.flags

def onSide (h : ℕ) (cap : ℤ) : Prop := if cap < 0 then h ≤ -cap else cap ≤ h

def Quote.gap (r : Quote) (v : Point) (cap : ℤ) (size : ℕ) : ℤ :=
  let a := r.base
  a.constant + a.light*v.pair.light + a.broad*v.pair.broad +
    a.fringe*edge v cap a.fringe + a.rate*size + (a.bare:ℤ)*v.bound

variable {v : Point} {h a X : ℕ} {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}
  {z : CutRow} {band : ℕ} {t : ℕ} {large : Bool} {cap : ℤ}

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
    (regime : side L D 4 large) (branch : onSide h cap) (ht : Band D L t) (use : r.fits v t large cap band) : r.gap v cap (h+a) ≤ 0 := by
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
  · have bound := pricedBound paid charge ht regime cert ready flag usable unit profile
    linarith only [bound,fringe,bare]
  · have bound := cert.bound ready flag usable unit profile
    simp [Charge.bonus]
    linarith only [bound,fringe,bare]

def test (s : Step) (rs : List Quote) (v : Point) (t : ℕ) (large : Bool) (cap : ℤ) (band : ℕ) :=
  match rs[s.lower]?, rs[s.upper]? with
  | some l, some u =>
    decide (l.fits v t large cap band ∧ u.fits v t large cap band ∧
      0 < l.gap v cap (if l.base.rate < 0 then s.cut else 0) ∧
      0 ≤ u.base.rate ∧ 0 < u.gap v cap (s.cut+1))
  | _, _ => false

variable {rs : List Quote}

theorem test_sound (valid : ∀ r ∈ rs, r.valid) (s : Step) (check : test s rs v t large cap band)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (hx : v.bound ≤ X) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (regime : side L D 4 large) (branch : onSide h cap) (ht : Band D L t) : False := by
  unfold test at check
  split at check
  · rename_i l u hl hu
    obtain ⟨left,right,gl,sign,gu⟩ := of_decide_eq_true check
    by_cases size : h+a ≤ s.cut
    · have gap := Quote.upper (valid l (List.mem_of_getElem? hl)) profile unit hx lo hb regime branch ht left
      have le : l.base.rate * ((if l.base.rate < 0 then s.cut else 0 : ℕ):ℤ) ≤
          l.base.rate * (↑(h+a:ℕ):ℤ) := by
        split
        · exact mul_le_mul_of_nonpos_left (by exact_mod_cast size) (by omega)
        · exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      dsimp only [Quote.gap] at gl gap
      omega
    · have gap := Quote.upper (valid u (List.mem_of_getElem? hu)) profile unit hx lo hb regime branch ht right
      have le := mul_le_mul_of_nonneg_left (show ((s.cut+1:ℕ):ℤ) ≤ ↑(h+a:ℕ) by omega) sign
      dsimp only [Quote.gap] at gu gap
      omega
  · contradiction

def branches (k : ℕ) : List ℤ := if k = 0 then [0] else [-(k:ℤ),k+1]

def screen (rs : List Quote) (v : Point) (k : ℕ) (steps : List Step) :=
  (interval 6 (if v.flags.high then 13 else 11)).all fun band =>
    [false,true].all fun large => (interval 1 4).all fun t =>
      (branches k).all fun cap => steps.any fun s => test s rs v t large cap band

theorem screen_sound {steps : List Step} {k : ℕ} (valid : ∀ r ∈ rs, r.valid)
    (ok : screen rs v k steps) (hx : v.bound ≤ X)
    (prior : jointBare v.pair v.flags h a X 177 D L U sharp)
    (regime : side L D 4 large) (ht : Band D L t) : False := by
  obtain ⟨z,unit,lo,hi⟩ := firstScore prior
  have mem : bandOf z ∈ interval 6 (if v.flags.high then 13 else 11) := by
    unfold bandOf
    apply in_interval (by omega)
    split <;> split at hi <;> first | contradiction | omega
  have tmem : t ∈ interval 1 4 := in_interval ht.1 ht.2.1
  have ex : ∃ c ∈ branches k, onSide h c := by
    by_cases eq : k = 0
    · exact ⟨0,by simp [branches,eq],by simp [onSide]⟩
    by_cases b : h ≤ k
    · exact ⟨-k,by simp [branches,eq],by unfold onSide; split <;> omega⟩
    exact ⟨(k:ℤ)+1,by simp [branches,eq],by unfold onSide; split <;> omega⟩
  obtain ⟨cap,hc,branch⟩ := ex
  have both := List.all_eq_true.mp ok _ mem
  have all := List.all_eq_true.mp both large (by cases large <;> simp)
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ tmem) _ hc)
  exact test_sound valid s hs prior unit hx lo rfl regime branch ht

#print axioms reuse
#print axioms Quote.upper
#print axioms test_sound
#print axioms screen_sound
end Erdos151.Cap21.Limit.StepThree
