import SevenTrial
import MarkedPayment

/-! Check the seven-neighbour inequalities on the original tagged
    degrees. Round at each vertex before multiplying by its weight. -/
open Erdos151.Adaptive Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace Erdos151.Adaptive.Trial

def SevenTotals.scale (a : SevenTotals) (d : ℤ) : SevenTotals :=
  ⟨d*a.slack2,d*a.crossing,d*a.outside,d*a.bare,d*a.rounded⟩

theorem SevenTotals.fits_scale {d : ℤ} (a : SevenTotals) (hd : 0 < d) :
    (a.scale d).Fits ↔ a.Fits := by
  simp only [Fits,scale]
  rw [mul_left_comm 2 d,mul_left_comm 2 d,mul_left_comm 2 d,
    mul_left_comm 4 d,mul_left_comm 2 d,← mul_add,← mul_add]
  simp only [mul_le_mul_iff_right₀ hd]

/-- Proportionality of just five sums suffices to transfer the cut. -/
def SevenTotals.Matches (a b : SevenTotals) : Prop :=
  ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ a.scale d = b.scale e

theorem SevenTotals.Matches.fits {a b : SevenTotals} (h : a.Matches b) (ok : b.Fits) : a.Fits := by
  obtain ⟨d,e,hd,he,eq⟩ := h
  rw [← a.fits_scale hd,eq,b.fits_scale he]
  exact ok

def tagCost (rows : List (ℕ × CutRow)) (f : CutRow → ℤ → ℤ) (a : Tag) : ℤ :=
  match rows[a.index]? with
  | none => 0
  | some (_,x) => (a.count : ℤ) * f x ((a.left : ℤ) + a.right)

def tagTotals (rows : List (ℕ × CutRow)) (tags : List Tag) (f : CutRow → ℤ → ℤ) : ℤ :=
  (tags.map (tagCost rows f)).sum

/-- Out-of-range indices are excluded by the original attachment test. -/
theorem attached_floor {rows : List (ℕ × CutRow)} {tags : List Tag}
    (ok : attached rows tags) (tight : tagTotals rows tags outsideGap ≤ 0)
    {a : Tag} (ha : a ∈ tags) {c : ℕ} {x : CutRow} (row : rows[a.index]? = some (c,x)) :
    7 + (x.r : ℤ) + 2*x.h ≤ (a.left : ℤ) + a.right := by
  have nn (i : Tag) : 0 ≤ tagCost rows outsideGap i := by
    unfold tagCost
    split
    · exact le_rfl
    · exact mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _)
  have le (l : List Tag) : a ∈ l → tagCost rows outsideGap a ≤ tagTotals rows l outsideGap := by
    induction l with
    | nil => simp
    | cons b l ih =>
      have nonneg : 0 ≤ tagTotals rows l outsideGap := by
        exact List.sum_nonneg fun y hy => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
          exact nn i
      intro mem
      rw [tagTotals,List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|mem
      · exact le_add_of_nonneg_right nonneg
      · exact (ih mem).trans (le_add_of_nonneg_left (nn b))
  have h := (le tags ha).trans tight
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a ha
  rw [row] at valid
  have pos : 0 < (a.count : ℤ) := by exact_mod_cast (of_decide_eq_true valid).1
  rw [tagCost,row] at h
  by_contra! lt
  exact (not_lt_of_ge h) (mul_pos pos (lt_max_of_lt_right (by omega)))

#print axioms SevenTotals.fits_scale
#print axioms SevenTotals.Matches.fits
#print axioms attached_floor
end Erdos151.Adaptive.Trial

namespace Erdos151.Cap21.Limit

def stayRows (L : Profile) :=
  (L.filter fun a => decide (a.2.role = Role.stay)).map fun a => (a.1,a.2.x)

def jointSeven (L : Profile) (tags : List Tag) : SevenTotals :=
  sevenTotals (jointEdges L tags) (tagTotals (stayRows L) tags)

def jointWithSeven (n : ℕ) (d : ℤ) (L : Profile) (tags : List Tag) : Prop :=
  jointWithEdges n d L tags ∧ (jointSeven L tags).Fits

instance (n : ℕ) (d : ℤ) (L : Profile) (tags : List Tag) : Decidable (jointWithSeven n d L tags) := by
  unfold jointWithSeven
  infer_instance

variable {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag}

/-- In the equality case all three tests have a direct form using X
    and the tagged degrees only. -/
theorem sevenEquality (h : joint n D L tags)
    (pay : ws (withTags L tags) Sample.paid = 0) (off : exteriorMarked L = 0) :
    (jointSeven L tags).Fits ↔
      (jointSeven L tags).outside ≤ 0 ∧
      (jointSeven L tags).bare ≤ 2*(jointEdges L tags).bareCross ∧
      (jointSeven L tags).rounded ≤ (jointEdges L tags).bareCross := by
  have slack : (jointSeven L tags).slack2 = 0 := by
    change (jointEdges L tags).availableTwice - 2*(jointEdges L tags).required = 0
    rw [paid_slack21 h,pay,off]
    decide
  rw [SevenTotals.Fits,slack]
  change 2 * _ ≤ 0 ∧ 2 * _ ≤ 0 + 4*(jointEdges L tags).bareCross ∧
    2 * _ ≤ 0 + 2*(jointEdges L tags).bareCross ↔ _
  omega

theorem sevenPair (h : jointWithSeven n D L tags)
    (pay : ws (withTags L tags) Sample.paid = 0) (off : exteriorMarked L = 0)
    {a : Tag} (ha : a ∈ tags) {c : ℕ} {x : CutRow} (row : (stayRows L)[a.index]? = some (c,x)) :
    7 + (x.r : ℤ) + 2*x.h ≤ (a.left : ℤ) + a.right :=
  attached_floor h.1.1.2.2.1 ((sevenEquality h.1.1 pay off).mp h.2).1 ha row

#print axioms sevenEquality
#print axioms sevenPair
end Erdos151.Cap21.Limit
