import order67_lean.master.CnfCatalogue37
import order67_lean.master.WidePrice38

/-! The two rounded charges preserve the ordering of incidence
triples. The occupancy charges vanish at bare degree eleven. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Conflict37 Hull
open private catalogue from order67_lean.master.CnfCatalogue37

private def slope (n t : Nat) (a e w : Int) : Int :=
  let p := 11-(t:Int)
  let k := (n:Int)-p
  let V := 14*(n:Int)-e-22*p+2*a
  let U := max 900 (max (projection 55 k V 47 41 382 334) (projection 55 k V 47 37 382 298))
  if t = 11 then 0 else (U-w+48*11-12*p+1)/2

private theorem slope_desc (n t : Nat) {a a' e w : Int} (le : a ≤ a') :
    slope n t a' e w ≤ slope n t a e w := by
  by_cases ht : t = 11
  · simp [slope,ht]
  simp only [slope,if_neg ht,projection]
  omega

private def bill (n t : Nat) (r : Rate) (a j d e w lim : Int) : Int :=
  (r.pin:Int)*a - (r.port:Int)*j + (r.conflict:Int)*(lim-d) -
    (r.g:Int)*slope n t a e w -
    (r.q:Int)*(-((lim-d+12*(11-(t:Int)))/4))

private theorem mono (n t : Nat) (r : Rate) {a a' j j' d d' e w lim : Int}
    (l : a ≤ a') (u : j' ≤ j) (v : d' ≤ d) :
    bill n t r a j d e w lim ≤ bill n t r a' j' d' e w lim := by
  have := Int.mul_le_mul_of_nonneg_left l (Int.natCast_nonneg r.pin)
  have := Int.mul_le_mul_of_nonneg_left u (Int.natCast_nonneg r.port)
  have := Int.mul_le_mul_of_nonneg_left (show lim-d ≤ lim-d' by omega) (Int.natCast_nonneg r.conflict)
  have := Int.mul_le_mul_of_nonneg_left
    (slope_desc n t (e := e) (w := w) l) (Int.natCast_nonneg r.g)
  have := Int.mul_le_mul_of_nonneg_left
    (show -((lim-d'+12*(11-(t:Int)))/4) ≤ -((lim-d+12*(11-(t:Int)))/4) by omega)
    (Int.natCast_nonneg r.q)
  unfold bill
  omega

private def pass (n t : Nat) (r : Rate) (e w lim : Int) : Bool :=
  catalogue.any fun c =>
    decide (c.b = 11 ∧ c.h = t ∧ n ≤ c.n) &&
    (List.range c.t.len).all fun k => decide (bill n t r (atByte c.t.sum k) (atByte c.t.port k)
      (atByte c.t.cost k) e w lim ≤ r.fill)

private theorem best {n t z i j : Nat} {r : Rate} {e w lim : Int}
    (cert : pass n t r e w lim = true) (row : Spend38.Units n 11 t z i j) :
    bill n t r (2*(z:Int)+i+j) j (demand 11 t z i j) e w lim ≤ r.fill := by
  unfold pass at cert
  obtain ⟨c,_,ok⟩ := List.any_eq_true.mp cert
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨b,h,sub⟩,fits⟩ := ok
  have all := c.ok
  rw [b,h] at all
  unfold Hull.valid at all
  have big : Hull.Row c.n 11 t z i j :=
    ⟨row.1,row.2.1,row.2.2.1,Nat.le_trans row.2.2.2.1 (Nat.sub_le_sub_right sub _),row.2.2.2.2⟩
  have : z ≤ 8 := row.1
  have := row.2.1
  have := row.2.2.1
  have found := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all z
    (List.mem_range.mpr (by change z < 9; omega))) i (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega))) big
  have paid := of_decide_eq_true (fits _ (List.mem_range.mpr found.1))
  exact Int.le_trans (mono n t r (by omega) (by omega) (by omega)) paid

def compactOptions (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int) : Bool :=
  if b = 11 ∧ ¬ (r.pin = 0 ∧ r.g = 0 ∧ r.q = 0 ∧ (r.conflict:Int)*lim ≤ r.fill) then
    pass n t r e w lim
  else options n u v o r b t e w lim

theorem expandOptions {n u v o b t : Nat} {r : Rate} {e w lim : Int}
    (ok : compactOptions n u v o r b t e w lim = true) :
    options n u v o r b t e w lim = true := by
  unfold compactOptions at ok
  split at ok
  · next yes =>
    rw [yes.1]
    rw [options,Bool.or_eq_true]
    right
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro z _ i _ j _ row _
    have bound := best ok row
    simpa [localPrice,bill,slope,PureSide.Wide.need,cutG,cutQ] using bound
  exact ok

end Erdos151.Order67.Master.Spend38.Sloped.Wide
