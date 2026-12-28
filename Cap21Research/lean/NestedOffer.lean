import NestedState
import ReachFit176

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27
open scoped Classical


open Contact (Axis)

abbrev Terms := List (ℕ × Axis)

def credit (s : ℕ) : Terms → ℤ
  | [] => 0
  | (v,t)::l => -(v:ℤ)*(346*((s-t.band:ℕ):ℤ))+credit s l

def gain (x : CutRow) : Terms → ℤ
  | [] => 0
  | (v,t)::l => (v:ℤ)*Contact.gain t x+gain x l

structure Offer where
  dir : Reach.Direction
  terms : Terms
  one : ℕ
  n21 : ℕ
  lower : ℕ
  upper : ℕ
  fine : Bool
  window : Region

def flag21 (x : CutRow) : ℤ := if x.live = false ∧ x.b = 21 then 1 else 0

def bonus (a : Offer) (x : CutRow) :=
  gain x a.terms + ((a.lower:ℤ)-a.upper)*x.excess - ((a.one:ℤ)+a.n21)*flag21 x

def endGain (a : Offer) (x : CutRow) := (a.one:ℤ)*space x

def extra (a : Offer) (s : ℕ) : ℤ :=
  credit s a.terms + (a.lower:ℤ)*a.window.lo - (a.upper:ℤ)*a.window.hi - (a.n21:ℤ)*a.window.top

def total (l : Erdos151.Cap19.Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((173-s:ℕ):ℤ)*l.idle +
    2*((173-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

def target (a : Offer) (s k : ℕ) (m : ℤ) : ℤ :=
  Reach.budget a.dir.b s k m - 24*(s:ℤ)*a.dir.b.f + (a.dir.rate:ℤ)*(40*(173-s:ℕ)) -
    (a.dir.counter:ℤ)*((s-20-k)/11:ℕ) + extra a s

noncomputable section
variable {G : SimpleGraph (Fin 173)}

theorem credit_le (h4 : G.CliqueFree 4) (cap : graphCap G 21) (ts : Terms) :
    credit (supportSize G) ts ≤ ∑ y, gain (cutRow G y) ts := by
  induction ts with
  | nil => simp [credit,gain]
  | cons t ts ih =>
    obtain ⟨v,t⟩ := t
    simp only [credit,gain,sum_add_distrib,← mul_sum]
    have := mul_le_mul_of_nonneg_left (Contact.deficit_bound t h4 cap) (Int.natCast_nonneg v)
    linarith only [this,ih]

theorem full_sum : (∑ y, flag21 (cutRow G y)) = (full G).card := by
  simp only [flag21,sum_boole]
  congr 2
  ext y
  simp only [full,mem_filter,mem_compl,mem_univ,true_and]
  rw [← Bool.not_eq_true, row_live179, root_live]

theorem extra_le {k : ℕ} {x z : Fin 173} {a : Offer}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (hz : z ∈ activeSet G) (matchR : a.window.matches (supportSize G) k (atRoot G x)) :
    extra a (supportSize G) ≤ (∑ y, bonus a (cutRow G y)) + endGain a (cutRow G z) := by
  obtain ⟨_,_,_,_,hu,hl,hr⟩ := matchR
  dsimp only [atRoot] at hu hl hr
  have l := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg a.lower)
  have r := mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg a.upper)
  have n := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hu) (Int.natCast_nonneg a.n21)
  have last := mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (show (full G).card ≤ space (cutRow G z) from room h4 cap hz)) (Int.natCast_nonneg a.one)
  simp only [extra,bonus,endGain,sum_sub_distrib,sum_add_distrib,← mul_sum,excess_live,full_sum]
  linarith only [last,l,r,n,credit_le h4 cap a.terms]

#print axioms extra_le
end
end Erdos151.Cap21.Nested
