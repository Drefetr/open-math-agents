import order67_lean.host38.Incidence
import order67_lean.certificates.H38

/-! Local insertion at the mixed point, independently of the generated
column modules. The remaining entries are stated before pricing. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates Certificates.H38 Sparse
noncomputable section

variable {G : Net} {y : V} {q : Int} {xs : List Nat}

def insertRoot (G : Net) (y : V) (q : Int) (xs : List Nat) :=
  List.replicate q.toNat (code G y) ++ xs

theorem entry_replicate (c i n : Nat) (xs : List Nat) :
    entry (List.replicate n c ++ xs) i = bill (unit i) 13 c * (n : Int) + entry xs i := by
  unfold entry Sparse.total
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,sumBy,ih,Int.natCast_add,Int.natCast_one,
      Int.mul_add,Int.mul_one]
    omega

theorem insertion_entry (r : MixedRoot G y) (hq : 0 < q) (xs : List Nat)
    {i : Nat} (hi : i ≤ mixed22.n) :
    entry (insertRoot G y q xs) i = row (projected G y) i * q + entry xs i := by
  rw [insertRoot,entry_replicate,Int.toNat_of_nonneg (by omega),coordinates r hi]

/-- Residual balances *except* the root inequality. No bill or price occurs
in these premises. The right side omits exactly q copies of the Y vertex. -/
def OtherRows (G : Net) (y : V) (q : Int) (xs : List Nat) : Prop :=
  ∀ i < mixed22.n, i ≠ 557 →
    let target := (mixedPoint.rhs i - row (projected G y) i) * q
    if i < mixed22.eqs then entry xs i = target else target ≤ entry xs i

/-- Equality of row 557 on the remaining list with the graph incidence
sum. Its lower bound follows from the comparisons for all other roots. -/
def IncidentRest (G : Net) (y : V) (q : Int) (xs : List Nat) : Prop :=
  entry xs 557 = remaining557 G y * q

theorem insert_matches (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G)
    (hq : 0 < q) (other : OtherRows G y q xs) (rest : IncidentRest G y q xs) :
    Matches mixed22.n mixed22.eqs mixedPoint.rhs q (insertRoot G y q xs) := by
  intro i hi
  by_cases h : i = 557
  · subst i
    rw [if_neg (show ¬557 < mixed22.eqs by decide), insertRoot, entry_replicate,
        Int.toNat_of_nonneg (by omega), show mixedPoint.rhs 557 = 0 by rfl, Int.zero_mul]
    have a := Int.mul_le_mul_of_nonneg_right (covers_bill ram r pl) (Int.le_of_lt hq)
    have b := Int.mul_le_mul_of_nonneg_right (remaining_bound ram r pl) (Int.le_of_lt hq)
    rw [Int.neg_mul] at b
    unfold IncidentRest at rest
    omega
  · have e := other i hi h
    dsimp only at e
    rw [insertion_entry r hq xs (Nat.le_of_lt hi)]
    rw [Int.sub_mul] at e
    split <;> split at e <;> omega

/-- Remaining data for this one placement. The objective is the actual
internal bare count. Neither q nor the list is fixed by the certificate. -/
structure Rest (allowed : Nat → Prop) (G : Net) (y : V) (q : Int) (xs : List Nat) : Prop where
  pos : 0 < q
  listed : ∀ k ∈ xs, allowed k
  other : OtherRows G y q xs
  incident : IncidentRest G y q xs
  obj : entry xs mixed22.n = -2 * (actualB G * q)
  size : (xs.length : Int) + q ≤ mass * q

theorem realize {allowed : Nat → Prop} (ram : Ramsey11) (r : MixedRoot G y)
    (pl : Placement G) (listed : allowed mixed22.witness) (rest : Rest allowed G y q xs) :
    Realizes mixed22 mixedPoint (actualB G) allowed := by
  refine ⟨q,insertRoot G y q xs,rest.pos,?_,
    insert_matches ram r pl rest.pos rest.other rest.incident,?_,?_⟩
  · intro k h
    rcases List.mem_append.mp h with a|a
    · rw [(List.mem_replicate.mp a).2, column_eq r]
      exact listed
    · exact rest.listed k a
  · rw [insertRoot, entry_replicate, objective r, Int.zero_mul, Int.zero_add, rest.obj]
  · rw [insertRoot,List.length_append,List.length_replicate,Int.natCast_add,
      Int.toNat_of_nonneg (Int.le_of_lt rest.pos),Int.add_comm]
    exact rest.size

/-- Specialise listed to H38.witness_listed .mixed on importing Full.
Only the mixed placement has this one-step route and these RHS values. -/
theorem mixed_support {allowed : Step → Nat → Prop}
    (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G)
    (hall : bareIn G (active G) ≤ 14) (listed : allowed .mixed mixed22.witness)
    (rest : Rest (allowed .mixed) G y q xs) :
    mixedPoint ∈ points ∧ Supports allowed mixedPoint (actualB G) := by
  obtain ⟨a,b⟩ := bare_cap r pl hall
  refine ⟨placement_key.2.1,a,?_,?_⟩
  · rw [show 14 + 8 * mixedPoint.m = 22 by decide]
    exact b
  · intro s hs _
    rw [show route mixedPoint = [.mixed] by rfl,List.mem_singleton] at hs
    subst s
    exact realize ram r pl listed rest

end
end Erdos151.Order67.Host38
