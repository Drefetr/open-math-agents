import SecondFee

/-! Each excluded point is checked on both sides of a score threshold,
    on every first score and on the whole integer range of H+A. -/
namespace Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap21.Replay
open MaxScreen Maximum LiveCell

structure Quote where
  base : Affine
  charge : Charge

def reduceQuote (p : Plan) (s : Charge) : Quote :=
  ⟨{ Maximum.reduce p with constant := (Maximum.reduce p).constant+s.bonus },s⟩

def Quote.valid (r : Quote) : Prop :=
  ∃ (c : Caps) (s : Charge), Certified c ∧ c.p.ready ∧
    (checkPre c.p s inputs = true ∨ s = ⟨0,0,0⟩) ∧ reduceQuote c.p s = r

theorem reuse {r : Affine} (ok : r.proved) : Quote.valid ⟨r,⟨0,0,0⟩⟩ := by
  obtain ⟨c,cert,ready,rfl⟩ := ok
  exact ⟨c,_,cert,ready,Or.inr rfl,by simp [reduceQuote,Charge.bonus]⟩

def Quote.fits (r : Quote) (v : Point) (t : ℤ) (large : Bool) (band : ℕ) :=
  r.base.applies v band ∧ r.charge.valid t large

instance (r : Quote) (v : Point) (t : ℤ) (large : Bool) (band : ℕ) :
    Decidable (r.fits v t large band) := by unfold Quote.fits Charge.valid; infer_instance

def Quote.gap (r : Quote) (v : Point) (size : ℕ) : ℤ :=
  let a := r.base
  a.constant + a.light*v.pair.light + a.broad*v.pair.broad +
    a.fringe*Fringe.floor v.pair v.flags + a.rate*size + (a.bare:ℤ)*v.bound

variable {v : Point} {h a : ℕ} {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}
  {z : CutRow} {band : ℕ} {t : ℤ} {large : Bool}

set_option maxHeartbeats 1800000
theorem Quote.upper {r : Quote} (ok : r.valid)
    (profile : jointBare v.pair v.flags h a v.bound 177 D L U sharp)
    (unit : firstUnit D L z) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (regime : side L D t large) (use : r.fits v t large band) : r.gap v (h+a) ≤ 0 := by
  obtain ⟨c,s,cert,ready,paid,rfl⟩ := ok
  obtain ⟨⟨left,right,flag,sign⟩,charge⟩ := use
  simp only [reduceQuote,Maximum.reduce,decide_eq_false_iff_not,not_not] at left right flag sign charge
  have usable : c.p.usable z := by
    unfold bandOf at hb
    split at left <;> exact ⟨by omega,Or.inr (by omega)⟩
  have fringe := minimumRate profile c.p.fringe sign
  simp only [gap,reduceQuote,Maximum.reduce,Nat.cast_add]
  rcases paid with paid|rfl
  · have bound := pricedBound paid charge regime cert ready flag usable unit profile
    linarith only [bound,fringe]
  · have bound := cert.bound ready flag usable unit profile
    simp [Charge.bonus]
    linarith only [bound,fringe]

def test (s : Step) (rs : List Quote) (v : Point) (t : ℤ) (large : Bool) (band : ℕ) :=
  match rs[s.lower]?, rs[s.upper]? with
  | some l, some u =>
    decide (l.fits v t large band ∧ u.fits v t large band ∧
      0 < l.gap v (if l.base.rate < 0 then s.cut else 0) ∧
      0 ≤ u.base.rate ∧ 0 < u.gap v (s.cut+1))
  | _, _ => false

variable {rs : List Quote}

theorem test_sound (valid : ∀ r ∈ rs, r.valid) (s : Step) (check : test s rs v t large band)
    (profile : jointBare v.pair v.flags h a v.bound 177 D L U sharp)
    (unit : firstUnit D L z) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (regime : side L D t large) : False := by
  unfold test at check
  split at check
  · rename_i l u hl hu
    obtain ⟨left,right,gl,sign,gu⟩ := of_decide_eq_true check
    by_cases size : h+a ≤ s.cut
    · have gap := Quote.upper (valid l (List.mem_of_getElem? hl)) profile unit lo hb regime left
      have le : l.base.rate * ((if l.base.rate < 0 then s.cut else 0 : ℕ):ℤ) ≤
          l.base.rate * (↑(h+a:ℕ):ℤ) := by
        split
        · exact mul_le_mul_of_nonpos_left (by exact_mod_cast size) (by omega)
        · exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      dsimp only [Quote.gap] at gl gap
      omega
    · have gap := Quote.upper (valid u (List.mem_of_getElem? hu)) profile unit lo hb regime right
      have le := mul_le_mul_of_nonneg_left (show ((s.cut+1:ℕ):ℤ) ≤ ↑(h+a:ℕ) by omega) sign
      dsimp only [Quote.gap] at gu gap
      omega
  · contradiction

def screen (rs : List Quote) (v : Point) (t : ℤ) (steps : List Step) :=
  (interval 6 (if v.flags.high then 13 else 11)).all fun band =>
    [false,true].all fun large => steps.any fun s => test s rs v t large band

theorem screen_sound {steps : List Step} {Z : ℕ} (valid : ∀ r ∈ rs, r.valid)
    (ok : screen rs v t steps)
    (profile : jointSecond v.pair v.flags h a v.bound Z 177 D L U sharp) : False := by
  obtain ⟨⟨prior,_⟩,z,w,unit⟩ := profile
  have pos := prior.1.live.1.1.1.2.1.1
  obtain ⟨x,first,lo,hi⟩ := firstScore prior
  have eq := le_antisymm (unit.1.le pos first) (first.le pos unit.1)
  rw [← eq] at lo hi
  have mem : bandOf z ∈ interval 6 (if v.flags.high then 13 else 11) := by
    unfold bandOf
    apply in_interval (by omega)
    split <;> split at hi <;> first | contradiction | omega
  obtain ⟨large,regime⟩ := unit.split pos t
  have both := List.all_eq_true.mp ok _ mem
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp both large (by cases large <;> simp))
  exact test_sound valid s hs prior unit.1 lo rfl regime

#print axioms reuse
#print axioms Quote.upper
#print axioms test_sound
#print axioms screen_sound
end Erdos151.Cap21.Limit.StepTwo
