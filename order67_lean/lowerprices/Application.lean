import order67_lean.lowerprices.Anchors
import order67_lean.lowerprices.Balance
import order67_lean.lowerprices.Cut
import order67_lean.lowerprices.LinkCompletion

namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
variable {G : Host} {k : V → Nat} {c : Book}

/-- Precisely the surviving local graph lemmas. M is determined by L. -/
structure Contacts {G : Host} {k : V → Nat} (L : Links G k) : Prop where
  noPure : ∀ x, degree G x = 12 → bareDegree G x = 12 → highBare G x = 6 → False
  five : ∀ x, active G x → bareDegree G x = 5 → 3 ≤ highBare G x
  floors : Pay.Floors G (income L)
  fuel : Pay.FuelSplit G (income L)
  lifts : Pure.Lifts G

theorem Contacts.inputs {L : Links G k} (h : Contacts L) (h4 : K4Free G)
    (cap : Cap G) (r : ∀ v, Retains G v (k v)) : Inputs L := by
  refine ⟨r,fun x => Anchors.eleven h4 cap (r x),?_,h.five,h.floors,h.fuel,
    Pure.of_lifts h4 cap L h.floors h.lifts⟩
  exact fun x => Anchors.twelve h4 cap L (r x) (h.noPure x)

def FullPrice (c : Book) : Prop :=
  c.slice = false ∧ c.live = 0 ∧ c.e = 0 ∧ c.debt = 0 ∧ c.one = 0

theorem full_bound (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) (b : Checked c) (ok : PrivOK c)
    (mode : FullPrice c) : scale * (full G - 103) ≤ c.upper := by
  obtain ⟨s,l,e,d,o⟩ := mode
  have eq : value c G k = full G := by
    apply total_congr
    intro v
    have mk : degree G v - bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    by_cases a : active G v <;> simp [points,s,key,mk,keep,a]
  have pay := price_bound h4 cap H L h b ok
  simp only [livePrice,l,e,d,o,eq,Int.zero_mul] at pay
  unfold Book.upper Book.gap Book.target
  rw [if_neg (by simp [s])]
  unfold scale at *
  omega

/-- This accepts any loss at the *actual* three live moments. It can be
the archived upper envelope or a sharper direct terminal estimate. -/
def CutRow (c : Book) (G : Host) (loss : Int) : Prop :=
  scale * (39 * loss + (if c.weighted then 3 * bonus (Lower33.exc (Lower33.J G)) else 0))
    - livePrice c G + c.one ≤ c.f.cut

theorem slice_bound (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) (b : Checked c) (ok : PrivOK c)
    (mode : c.slice = true) {loss : Int} (cut : CutRow c G loss) :
    scale * (score G k c.weighted loss - 39 * 1336) ≤ c.upper := by
  have eq : value c G k = 13 * width3 G k - (if c.weighted then 3 * psi G else 0) := by
    unfold value width3 psi
    cases w : c.weighted <;> simp [points,mode,key,w,total_sub,total_mul]
  have pay := price_bound h4 cap H L h b ok
  rw [eq] at pay
  unfold CutRow at cut
  unfold Book.upper Book.gap Book.target score
  rw [if_pos mode]
  unfold scale at *
  omega

theorem no_slice (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) (b : Checked c) (ok : PrivOK c)
    (mode : c.slice = true) (neg : c.upper < 0) {loss : Int}
    (cut : CutRow c G loss) (row : DeletionRow G k c.weighted loss) : False :=
  exclude (slice_bound h4 cap H L h b ok mode cut) neg (pays row)

end Erdos151.Order67.LowerPrices
