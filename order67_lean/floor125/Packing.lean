import order67_lean.floor125.Matching

/-! Both rounds keep R13's radix-16 common-degree label and two decimal
digits. The joint convention changes the counts, not their positions. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {x y : V}

/-- Five counts for the positions labelled 8 through 12. -/
private theorem five_digits (Q : Host) (L : List V)
    (hi : ∀ t ∈ L, degree Q t ≤ 12) :
    ∃ a b c d e : Nat, L.length = a+b+c+d+e ∧
      (L.map fun t => 16 ^ (degree Q t - 8)).sum =
        a + 16*b + 256*c + 4096*d + 65536*e := by
  induction L with
  | nil => exact ⟨0,0,0,0,0,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨a,b,c,d,e,sz,code⟩ := ih (fun t h => hi t (List.mem_cons_of_mem _ h))
    have := hi z (List.mem_cons_self ..)
    simp only [List.length_cons,List.map_cons,List.sum_cons,sz,code]
    have cases : degree Q z - 8 = 0 ∨ degree Q z - 8 = 1 ∨ degree Q z - 8 = 2 ∨
        degree Q z - 8 = 3 ∨ degree Q z - 8 = 4 := by omega
    rcases cases with h|h|h|h|h <;> rw [h]
    · exact ⟨a+1,b,c,d,e,by omega,by rw [show 16^0 = 1 by decide]; omega⟩
    · exact ⟨a,b+1,c,d,e,by omega,by rw [show 16^1 = 16 by decide]; omega⟩
    · exact ⟨a,b,c+1,d,e,by omega,by rw [show 16^2 = 256 by decide]; omega⟩
    · exact ⟨a,b,c,d+1,e,by omega,by rw [show 16^3 = 4096 by decide]; omega⟩
    · exact ⟨a,b,c,d,e+1,by omega,by rw [show 16^4 = 65536 by decide]; omega⟩

private theorem no_carry {a b c d e : Nat} (n : a+b+c+d+e ≤ 8) :
    digitSum (a + 16*b + 256*c + 4096*d + 65536*e) = a+b+c+d+e := by
  let z := a + 16*b + 256*c + 4096*d + 65536*e
  have b1 : z / 16 = b + 16*c + 256*d + 4096*e := by unfold z; omega
  have c1 : z / 256 = c + 16*d + 256*e := by unfold z; omega
  have d1 : z / 4096 = d + 16*e := by unfold z; omega
  have e1 : z / 65536 = e := by unfold z; omega
  have a2 : z % 16 = a := by unfold z; omega
  have b2 : (b + 16*c + 256*d + 4096*e) % 16 = b := by omega
  have c2 : (c + 16*d + 256*e) % 16 = c := by omega
  have d2 : (d + 16*e) % 16 = d := by omega
  change digitSum z = _
  rw [digitSum,b1,c1,d1,e1,a2,b2,c2,d2,Nat.mod_eq_of_lt (show e < 16 by omega)]

theorem label_digits (k : K4Free Q) (m : Minimal Q)
    (hi : ∀ z, support Q z → degree Q z ≤ 12) (xy : Q.adj x y) :
    label Q x y < 1048576 ∧
    digitSum (label Q x y) = count (fun t => Q.adj x t ∧ Q.adj y t) := by
  have len : (commons Q x y).length + 4 ≤ degree Q x := codegree k m x y xy
  have := hi x ⟨y,xy⟩
  have max : ∀ t ∈ commons Q x y, degree Q t ≤ 12 := by
    intro t ht
    have adj : Q.adj x t ∧ Q.adj y t := by simpa [commons] using ht
    exact hi t ⟨x,Q.symm adj.1⟩
  obtain ⟨a,b,c,d,e,sz,eq⟩ := five_digits Q (commons Q x y) max
  change label Q x y < 1048576 ∧ digitSum (label Q x y) = (commons Q x y).length
  rw [label,eq,sz]
  exact ⟨by omega,no_carry (by omega)⟩

/-- Small-root offers use only nineteen bits for the common label.
The small endpoint allows at most five entries in the sum. -/
theorem small_label (k : K4Free Q) (m : Minimal Q)
    (hi : ∀ z, support Q z → degree Q z ≤ 12) (xy : Q.adj x y)
    (small : degree Q y ≤ 9) : label Q x y < 524288 := by
  rw [label_swap]
  have len : (commons Q y x).length + 4 ≤ degree Q y := codegree k m y x (Q.symm xy)
  have max : ∀ t ∈ commons Q y x, degree Q t ≤ 12 := by
    intro t ht
    have adj : Q.adj y t ∧ Q.adj x t := by simpa [commons] using ht
    exact hi t ⟨x,Q.symm adj.2⟩
  obtain ⟨a,b,c,d,e,sz,eq⟩ := five_digits Q (commons Q y x) max
  rw [label,eq]
  omega

def pack (t : Ticket) : Nat := (t.b * 1048576 + t.h)*100 + t.give * 10 + t.need

private theorem unpack_pack {t : Ticket} (range : t.h < 1048576)
    (common : digitSum t.h = t.common) (give : t.give ≤ 9) (need : t.need ≤ 9) :
    unpack (pack t) = t := by
  have bb : pack t / 104857600 = t.b := by unfold pack; omega
  have hh : pack t / 100 = t.b * 1048576 + t.h := by unfold pack; omega
  have cc : pack t / 100 % 1048576 = t.h := by rw [hh]; omega
  have gg : pack t / 10 % 10 = t.give := by unfold pack; omega
  have nn : pack t % 10 = t.need := by unfold pack; omega
  unfold unpack
  rw [bb,cc,gg,nn]
  dsimp only
  rw [common]

theorem ticket_roundtrip (joint : Bool) (k : K4Free Q) (m : Minimal Q)
    (hi : ∀ z, support Q z → degree Q z ≤ 12) (xy : Q.adj x y) :
    unpack (pack (ticket joint Q x y)) = ticket joint Q x y := by
  obtain ⟨range,eq⟩ := label_digits k m hi xy
  obtain ⟨d,s⟩ := ticket_digits joint k m xy (hi x ⟨y,xy⟩)
  exact unpack_pack range eq s d

theorem row_roundtrip (joint : Bool) (k : K4Free Q) (m : Minimal Q)
    (hi : ∀ z, support Q z → degree Q z ≤ 12) (x : V) :
    ((tickets joint Q x).map pack).map unpack = tickets joint Q x := by
  rw [List.map_map]
  exact List.map_congr_left (fun t h => by
    obtain ⟨y,e,rfl⟩ := in_tickets.mp h
    exact ticket_roundtrip joint k m hi e) |>.trans (List.map_id ..)

end Erdos151.Order67.Floor125
