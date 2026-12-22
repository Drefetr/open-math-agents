import Order67G11PrivatePath

namespace Erdos151.Order67.G11.PrivatePath.Fuel

def aa (w : Row) (l : Nat) := if w.marked then 2*(w.b+l)+w.U else 2*(w.b+l-1)
def xx (w : Row) (l : Nat) :=
  if w.marked ∧ w.b+l+w.U ≤ 10 then (w.d+1-w.b)*(w.d+1-w.b)/4 else 0
def yy (w : Row) (l : Nat) :=
  if w.marked then (10-w.d-l)*(10-w.d-l)/4 else 3*(13-(w.b+l))

private def price (d : Nat) : Nat :=
  ([0,4,12,24,40,60,80,98,116,136,160,264,312][d]?).getD 0

private theorem price_lower (w : Row) (ok : w.Valid) :
    price w.d + 4*w.C ≤ 4*(w.d*(w.d+1)/2+w.r)+2*w.v+6*w.r := by
  have test : ∀ i j k : Fin 13,
      let d := i.val; let r := j.val; let v := k.val
      d+r ≤ 12 → v ≤ d → price d + 4*(Row.C ⟨false,0,d,r,v,0⟩) ≤
        4*(d*(d+1)/2+r)+2*v+6*r := by
    decide +kernel
  obtain ⟨dr,v,_⟩ := ok
  exact test ⟨w.d,by omega⟩ ⟨w.r,by omega⟩ ⟨w.v,by omega⟩ dr v


theorem scalar (w : Row) (l : Nat) (ok : w.Valid)
    (hm : w.marked → w.b+l+w.U ≤ 11) (hl : w.b+l ≤ 13) :
    18*w.d+3*aa w l+2*xx w l+2*yy w l + 4*w.C ≤
      4*(w.d*(w.d+1)/2+w.r)+2*w.v+6*w.r+99+(if w.marked then 0 else 5) := by
  have lo := price_lower w ok
  obtain ⟨dr,v,h⟩ := ok
  by_cases e : w.marked = true
  · rw [if_pos e] at h
    specialize hm e
    have lh : w.d+l ≤ 10 := by omega
    have test : ∀ i j k : Fin 11, let d := i.val; let b := j.val+1; let a := k.val
        b ≤ d+1 → d+a ≤ 10 →
        (18*d + 3*(b+a+11)+2*((10-d-a)*(10-d-a)/4) ≤ price d + 99) ∧
        (d+a ≤ 9 → 18*d + 3*(b+a+10)+2*((d+1-b)*(d+1-b)/4)+
           2*((10-d-a)*(10-d-a)/4) ≤ price d+99) := by
      decide +kernel
    have bound := test ⟨w.d,by omega⟩ ⟨w.b-1,by omega⟩ ⟨l,by omega⟩
    dsimp only at bound
    rw [Nat.sub_add_cancel h.1] at bound
    specialize bound h.2.1 lh
    simp only [aa,xx,yy,e,if_true,true_and]
    split <;> omega
  · rw [if_neg e] at h
    simp only [aa,xx,yy,e,Bool.false_eq_true,false_and,if_false]
    have test : ∀ i : Fin 13, let d := i.val
        18*d+72 ≤ price d + 104 := by decide +kernel
    have b := test ⟨w.d,by omega⟩
    dsimp only at b
    omega

#print axioms scalar
end Erdos151.Order67.G11.PrivatePath.Fuel
