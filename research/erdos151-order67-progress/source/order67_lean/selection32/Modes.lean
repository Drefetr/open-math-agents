import order67_lean.selection32.Bridge
import order67_lean.selection32.Pairing
import order67_lean.selection32.Outer
import order67_lean.selection32.EightEdges

namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33

variable {G : Host} {row : PriceCase} {c : Triple}

theorem slack_extension (fees : Charges12)
    (m : row.mode = .slack) : CrossingExtension G row c := by
  apply crossing_of_roots fees
  intro k cap del ad need seven x hx a ha
  obtain ⟨s,budget,res⟩ := plain_pairs (mode := row.mode) k cap hx seven ha ad need (by simp [m])
  refine ⟨s,budget,fun _ => ⟨?_,s.active_roots fees k cap hx m⟩⟩
  intro i y hy no
  have eq : secondColour row.mode a = fun j l => !a j l := by simp [secondColour,m]
  have aux (p : Paint) (e : Joined G x p (c i)) (b : p = fun j l => !a j l)
      (rs : RestorePair G (c i) (s.first i).bits e.bits) :
      fee (degree G y) (bareDegree G y) + spokeLoad G x y ≤
        localL (s.first i).graph (remaining x) y + localL e.graph (remaining x) y := by
    subst p
    exact Outer.pair_slack fees k cap del hx hy no (s.first i) e rs
  exact aux _ (s.second i) eq (res i)

theorem mode_extension (fees : Charges12) :
    CrossingExtension G row c := by
  cases h : row.mode with
  | plain => exact plain h
  | parity => exact Conflict.parity h
  | slack => exact slack_extension fees h

theorem matched_price (k : K4Free G) (cap : Cap G) (h32 : highCount G = 32)
    (lo : 27 ≤ supportSize G) (fees : Charges12)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (bound : deficit G - exc (J G) ≤ 7) (hit : Matches G row) :
    PriceInequality G row (rowSaving G row) := by
  obtain ⟨_,_,sel⟩ := select_row k cap h32 lo hit
  exact selected_price k cap fees span bound hit sel (mode_extension fees)

def case33 : PriceCase := ⟨33,18,24,28,1,9,.parity,-1⟩

/-- The signed row in Check33, with no price or crossing premise. -/
theorem price33 (k : K4Free G) (cap : Cap G) (h32 : highCount G = 32)
    (lo : 27 ≤ supportSize G) (hi : supportSize G ≤ 28)
    (fees : Charges12) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (e : exc (J G) = 18) (five : 1 ≤ count (fives G)) (top : count (fives G) ≤ 9)
    (bound : deficit G - exc (J G) ≤ 7) :
    87*1336 + bareCost G + 174*(if deficit G - 18 < 5 then 1 else 0) ≤
      87*W G - 58*M G + 14*MHH G + 3*546 + profile G (j G) - uniformSaving G 11 := by
  have hit : Matches G case33 := by
    refine ⟨List.mem_cons_self ..,e,?_⟩
    simp only [case33,PriceCase.Fits,e]
    omega
  have p := matched_price k cap h32 lo fees span bound hit
  have ne : supportSize G ≠ 24 := by omega
  simp only [PriceInequality,case33,reduceCtorEq,if_false,margin,
    rowSaving,parityUnit,e,ne,Nat.reduceSub,true_and] at p
  omega

end Erdos151.Order67.Selection32
