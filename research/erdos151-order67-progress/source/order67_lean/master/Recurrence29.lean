import Init

/-! Check an ordinary LiveDeletion bound at each even energy and debt.
The row specifies a choice of averaging inequality at the upper debt
of an interval. Every allowed vertex must pay even at its lower debt.
The table charges 20 units per continuation, the largest increment
needed by the comparison floors. -/
namespace Erdos151.Order67.Master

abbrev Grid29 := Int → Int → Int

def candidates29 (r t e d q l : Int) : Prop :=
  if r < 0 then 27 * (2*l + q) ≤ 2*d - e
  else r < q ∧ (e - t*r)*l ≤ (d-e)*(q-r)

instance (r t e d q l : Int) : Decidable (candidates29 r t e d q l) := by
  unfold candidates29
  split <;> infer_instance

def step29 (F : Grid29) (r t e d L : Int) : Bool :=
  decide (0 < e - t*r) &&
    (List.range 6).all fun a => (List.range (6-a)).all fun b =>
      let q : Int := a
      let l : Int := b
      let u := e-8-2*q
      let v := min 190 (d+5-2*(q+l))
      if candidates29 r t e d q l then
        decide (4 + 2*q + 4*l ≤ L) &&
          (decide (u < 18) || decide (20 + F u v + 2*q + 4*l ≤ L))
      else true

def bands29 (F : Grid29) (e lo : Int) : List (Int × Int) → Bool
  | [] => decide (190 < lo)
  | (hi,r)::rest =>
    decide (lo ≤ hi) && step29 F r 38 e hi (F e lo) && bands29 F e (hi+1) rest

def test29 (F : Grid29) (bands : Int → List (Int × Int)) (e : Int) : Bool :=
  ((List.range 191).all fun j =>
    let d : Int := j
    decide (F e (d-1) ≤ F e d ∧ F (e-2) d ≤ F e d)) &&
      bands29 F e e (bands e)

theorem bands29_sound {F : Grid29} {e d lo : Int} {rows : List (Int × Int)}
    (ok : bands29 F e lo rows = true) (lower : lo ≤ d) (upper : d ≤ 190) :
    ∃ a b r, lo ≤ a ∧ a ≤ d ∧ d ≤ b ∧ step29 F r 38 e b (F e a) = true := by
  induction rows generalizing lo with
  | nil => simp [bands29] at ok; omega
  | cons y rest ih =>
    obtain ⟨z,r⟩ := y
    simp only [bands29,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : d ≤ z
    · exact ⟨lo,z,r,Int.le_refl _,lower,h,ok.1.2⟩
    obtain ⟨a,b,s,l,p,q,v⟩ := ih ok.2 (by omega)
    exact ⟨a,b,s,by omega,p,q,v⟩

end Erdos151.Order67.Master
