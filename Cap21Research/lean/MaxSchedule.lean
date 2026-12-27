import MaxScreen
import MaxProfile

/-! For each first-score band a pair of certified affine inequalities
    covers the two sides of an integer cut on H+A. The same plan can be
    used twice. No upper bound on H+A is needed. -/
namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell

structure Affine where
  low : ℤ
  high : ℤ
  needsHigh : Bool
  constant : ℤ
  light : ℤ
  broad : ℤ
  fringe : ℤ
  rate : ℤ
  bare : ℕ
  deriving DecidableEq

def reduce (p : Plan) : Affine :=
  ⟨p.low,p.ceiling,decide (p.high ≠ 0),p.target+p.credit-P.total p.l 94 35,
   p.light,p.broad,p.fringe,p.rate,p.bare⟩

def Affine.proved (r : Affine) :=
  ∃ c : Caps, Certified c ∧ c.p.ready ∧ reduce c.p = r

def Affine.gap (r : Affine) (v : Point) (s : ℕ) : ℤ :=
  r.constant + r.light*v.pair.light + r.broad*v.pair.broad +
    r.fringe*Fringe.floor v.pair v.flags + r.rate*s + (r.bare:ℤ)*(v.bound+1)

def Affine.applies (r : Affine) (v : Point) (band : ℕ) : Prop :=
  r.low ≤ (if band = 6 then -20 else (band:ℤ)) ∧ (band:ℤ) ≤ r.high ∧
    (r.needsHigh = false ∨ v.flags.high = true) ∧ (0 ≤ r.fringe ∨ v.flags.fringe = false)

instance (r : Affine) (v : Point) (band : ℕ) : Decidable (r.applies v band) := by
  unfold Affine.applies
  infer_instance

variable {v : Point} {h a X : ℕ} {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}
  {z : CutRow} {band : ℕ}

def bandOf (z : CutRow) := max 6 (initial z - 26).toNat

theorem Affine.upper {r : Affine} (valid : r.proved)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band)
    (use : r.applies v band) (exceed : v.bound < X) : r.gap v (h+a) ≤ 0 := by
  obtain ⟨c,cert,ready,rfl⟩ := valid
  obtain ⟨left,right,flag,sign⟩ := use
  simp only [reduce,decide_eq_false_iff_not,not_not] at left right flag sign
  have usable : c.p.usable z := by
    unfold bandOf at hb
    split at left <;> exact ⟨by omega,Or.inr (by omega)⟩
  have upper := cert.bound ready flag usable unit profile
  have fringe := minimumRate profile c.p.fringe sign
  have bare := mul_le_mul_of_nonneg_left (show (v.bound:ℤ)+1 ≤ X by omega)
    (Int.natCast_nonneg c.p.bare)
  simp only [gap,reduce,Nat.cast_add]
  linarith only [upper,fringe,bare]

/-- Indices of the lower and upper plans, and the last size assigned
    to the lower plan. -/
structure Step where
  lower : ℕ
  upper : ℕ
  cut : ℕ

def Step.test (s : Step) (rs : List Affine) (v : Point) (band : ℕ) : Bool :=
  match rs[s.lower]?, rs[s.upper]? with
  | some l, some u =>
    decide (l.applies v band ∧ u.applies v band ∧
      0 < l.gap v (if l.rate < 0 then s.cut else 0) ∧
      0 ≤ u.rate ∧ 0 < u.gap v (s.cut+1))
  | _, _ => false

variable {rs : List Affine}

theorem Step.sound (valid : ∀ r ∈ rs, r.proved) (s : Step) (check : s.test rs v band)
    (profile : jointBare v.pair v.flags h a X 177 D L U sharp)
    (unit : firstUnit D L z) (lo : -20 ≤ initial z - 26) (hb : bandOf z = band) :
    X ≤ v.bound := by
  by_contra! exceed
  unfold test at check
  split at check
  · rename_i l u hl hu
    obtain ⟨left,right,gl,sign,gu⟩ := of_decide_eq_true check
    by_cases size : h+a ≤ s.cut
    · have gap := Affine.upper (valid l (List.mem_of_getElem? hl)) profile unit lo hb left exceed
      have le : l.rate * ((if l.rate < 0 then s.cut else 0 : ℕ):ℤ) ≤ l.rate * (↑(h+a:ℕ):ℤ) := by
        split
        · exact mul_le_mul_of_nonpos_left (by exact_mod_cast size) (by omega)
        · exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      unfold Affine.gap at gl gap
      omega
    · have gap := Affine.upper (valid u (List.mem_of_getElem? hu)) profile unit lo hb right exceed
      have le := mul_le_mul_of_nonneg_left (show ((s.cut+1:ℕ):ℤ) ≤ ↑(h+a:ℕ) by omega) sign
      unfold Affine.gap at gu gap
      omega
  · contradiction

def screen (rs : List Affine) (v : Point) (steps : List Step) :=
  (interval 6 (if v.flags.high then 13 else 11)).all fun band =>
    steps.any fun s => s.test rs v band

theorem screen_sound {steps : List Step} (valid : ∀ r ∈ rs, r.proved)
    (ok : screen rs v steps) (profile : jointBare v.pair v.flags h a X 177 D L U sharp) :
    X ≤ v.bound := by
  obtain ⟨z,unit,lo,hi⟩ := firstScore profile
  have mem : bandOf z ∈ interval 6 (if v.flags.high then 13 else 11) := by
    unfold bandOf
    apply in_interval (by omega)
    split <;> split at hi <;> first | contradiction | omega
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ mem)
  exact s.sound valid hs profile unit lo rfl

#print axioms Affine.upper
#print axioms Step.sound
#print axioms screen_sound
end Erdos151.Cap21.Limit.Maximum
