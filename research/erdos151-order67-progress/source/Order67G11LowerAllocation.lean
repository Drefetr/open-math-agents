import Order67G11LowerReverse

/-!
The repair allocation works for arbitrary high counts. The contact part
uses abstract marked counts U and raw/clipped supplies. The final theorem
turns the graph inequalities into integral column multiplicities.
-/
namespace Erdos151.Order67.G11.LowerLinks.Reverse
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private theorem sum_mono (S : Finset (Fin n)) {a b : Fin n → ℕ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

variable (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (U : Fin n → Fin n → ℕ)

noncomputable def lowExcess (x : Fin n) :=
  ∑ v ∈ outside G x \ H, (2 * contacts G x v + U x v - 4)

noncomputable def highExcess (x : Fin n) :=
  ∑ v ∈ outside G x ∩ H, (contacts G x v - 2)

noncomputable def excess (x : Fin n) :=
  ∑ v ∈ outside G x, (contacts G x v - 2)

/-- The bare terms in the LP are exact. Taking H empty recovers the
unclipped count. For nonempty H, subtract the high contacts at y and
subtract the incidence back to x only when x is low and xy is bare. -/
theorem bare_count (x : Fin n) :
    (∑ v ∈ outside G x \ H, contacts G x v) =
    ∑ y ∈ G.neighborFinset x, (bareDegree G y - (H.filter (Bare G y)).card -
      (if x ∉ H ∧ Bare G x y then 1 else 0)) := by
  have flip (y v : Fin n) : Bare G v y ↔ Bare G y v := by
    unfold Bare
    exact ⟨fun ⟨a,b⟩ => ⟨a.symm,fun ⟨z,p,q⟩ => b ⟨z,q,p⟩⟩,
      fun ⟨a,b⟩ => ⟨a.symm,fun ⟨z,p,q⟩ => b ⟨z,q,p⟩⟩⟩
  simp only [contacts,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have adj := (G.mem_neighborFinset _ _).mp hy
  let B := univ.filter (Bare G y)
  let T := H.filter (Bare G y)
  have sub : T ⊆ B := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have eq : (outside G x \ H).filter (fun v => Bare G v y) = (B \ T).erase x := by
    ext v
    simp only [outside,mem_erase,mem_filter,mem_sdiff,B,T,mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨ne,_⟩,out⟩,bare⟩
      exact ⟨ne,(flip y v).mp bare,fun h => out h.1⟩
    rintro ⟨ne,bare,no⟩
    exact ⟨⟨⟨ne,fun a => bare.2 ⟨x,adj,a⟩⟩,fun h => no ⟨h,bare⟩⟩,(flip y v).mpr bare⟩
  have m : x ∈ B \ T ↔ x ∉ H ∧ Bare G x y := by
    simp only [B,T,mem_sdiff,mem_filter,mem_univ,true_and,flip y x]
    tauto
  rw [← card_filter, ← card_filter, eq]
  change ((B \ T).erase x).card = B.card - T.card - _
  rw [← card_sdiff_of_subset sub]
  by_cases h : x ∈ B \ T
  · rw [card_erase_of_mem h, if_pos (m.mp h)]
  rw [erase_eq_of_notMem h, if_neg (mt m.mpr h), Nat.sub_zero]

/-- Equality of the raw and clipped accounts. The parameter M contains
the entire marked allowance at the root. -/
theorem transfer (x : Fin n) (M : ℕ) :
    let R := M + ∑ v ∈ outside G x, 2 * contacts G x v
    let C := M + (∑ v ∈ outside G x \ H, 2 * contacts G x v) +
      4 * (outside G x ∩ H).card
    R + reserve G H x = C + 2 * highExcess G H x := by
  intro R C
  let A := outside G x ∩ H
  let w (v) := 2 * contacts G x v
  have split : (∑ v ∈ outside G x \ H, w v) + (∑ v ∈ A, w v) =
      ∑ v ∈ outside G x, w v := by
    have eq : outside G x \ A = outside G x \ H := by ext; simp [A]
    rw [← eq, sum_sdiff (show A ⊆ outside G x from inter_subset_left)]
  have money : (∑ v ∈ A, w v) + reserve G H x =
      4 * A.card + 2 * highExcess G H x := by
    have four : (∑ _v ∈ A, 4 : ℕ) = 4*A.card := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]
    rw [← four]
    simp only [A,reserve,highExcess,two_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold w
    omega
  change M + (∑ v ∈ outside G x, w v) + _ =
    M + (∑ v ∈ outside G x \ H, w v) + 4*A.card + _
  omega

theorem raw_floor (x : Fin n) {floor R : ℕ}
    (basic : floor ≤ ∑ v ∈ outside G x, min 4 (2 * contacts G x v + U x v))
    (price : (∑ v ∈ outside G x, (2 * contacts G x v + U x v)) ≤ R) :
    floor + 2 * excess G x ≤ R := by
  apply le_trans _ price
  refine (Nat.add_le_add_right basic _).trans ?_
  unfold excess
  rw [two_mul (∑ v ∈ outside G x, (contacts G x v - 2)),← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_mono _ fun _ _ => by omega

noncomputable def incoming (x : Fin n) :=
  if 5 ≤ G.degree x - bareDegree G x then lowExcess G H U x else 0

noncomputable def outgoing (v : Fin n) :=
  if v ∈ H then 0 else ∑ x ∈ outside G v,
    if 5 ≤ G.degree x - bareDegree G x then 2*contacts G x v + U x v - 4 else 0

theorem incoming_support (x : Fin n) (degree : G.degree x ≤ 13)
    (pos : 0 < incoming G H U x) : bareDegree G x ≤ 8 := by
  unfold incoming at pos
  split at pos <;> omega

theorem balance : (∑ v, outgoing G H U v) = ∑ x, incoming G H U x := by
  let w (v x : Fin n) :=
    if v ∉ H ∧ x ≠ v ∧ ¬G.Adj v x ∧ 5 ≤ G.degree x - bareDegree G x
    then 2 * contacts G x v + U x v - 4 else 0
  have a (v) : outgoing G H U v = ∑ x, w v x := by
    by_cases hv : v ∈ H
    · simp [outgoing,hv,w]
    simp only [outgoing,hv,if_false,outside,sum_filter,w,not_false_eq_true,true_and]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all
  have b (x) : incoming G H U x = ∑ v, w v x := by
    have eq : outside G x \ H = univ.filter (fun v => v ∉ H ∧ x ≠ v ∧ ¬G.Adj v x) := by
      ext v
      simp [outside,ne_comm,adj_comm,and_comm,and_left_comm]
    by_cases hx : 5 ≤ G.degree x - bareDegree G x
    · simp [incoming,hx,w,lowExcess,eq,sum_filter]
    simp [incoming,hx,w]
  simp_rw [a,b]
  exact sum_comm

/-- At any vertex with basic floors the bare rebate can be withheld
before allocating low outsider excess to both residuals. -/
theorem remaining (x : Fin n) {floor R C : ℕ}
    (basic : floor ≤ ∑ v ∈ outside G x, min 4 (2 * contacts G x v + U x v))
    (price : (∑ v ∈ outside G x, (2 * contacts G x v + U x v)) ≤ R)
    (transfer : R + reserve G H x ≤ C + 2 * highExcess G H x) :
    floor + lowExcess G H U x ≤ R ∧
    floor + lowExcess G H U x + reserve G H x ≤ C := by
  let A := outside G x ∩ H
  let B := outside G x \ H
  let w (v) := 2 * contacts G x v + U x v
  have split (f : Fin n → ℕ) :
      (∑ v ∈ B, f v) + (∑ v ∈ A, f v) = ∑ v ∈ outside G x, f v := by
    have eq : outside G x \ A = B := by ext; simp [A,B]
    rw [← eq, sum_sdiff (show A ⊆ outside G x from inter_subset_left)]
  have h₁ : (∑ v ∈ B, min 4 (w v)) + lowExcess G H U x ≤ ∑ v ∈ B, w v := by
    unfold lowExcess
    rw [← sum_add_distrib]
    apply sum_mono
    intro v _
    unfold w
    omega
  have h₂ : (∑ v ∈ A, min 4 (w v)) + 2 * highExcess G H x ≤ ∑ v ∈ A, w v := by
    simp only [A,highExcess,two_mul, ← sum_add_distrib]
    apply sum_mono
    intro v _
    unfold w
    omega
  have s₁ := split w
  have s₂ := split (fun v => min 4 (w v))
  change floor ≤ ∑ v ∈ outside G x, min 4 (w v) at basic
  change (∑ v ∈ outside G x, w v) ≤ R at price
  omega

/-- The numerical step of the private assignment exclusion. -/
theorem impossible_small {e b : ℕ} (few : e ≤ 2) (low : b ≤ 5)
    (fuel : 18*(80-2*e) + 3*(186+2*e) ≤ 624 + 13*99 + 5*b) : False := by
  omega

/-- The baseline repair split and the summed fuel inequality imply the
three alternatives at a low root of degree thirteen. -/
theorem choice (v : Fin n) {R C out b : ℕ} (low : b ≤ 5)
    (transfer : R + reserve G H v ≤ C + 2 * highExcess G H v)
    (charge : 186 + 2 * excess G v ≤ R)
    (split : R ≤ 186 + 2 * excess G v →
      (18 * (80-2*excess G v) + 3*(186+2*excess G v) ≤ 624+13*99+5*b) ∨ 6 ≤ out) :
    (1 ≤ R - 186 ∧ 1 ≤ C - (186 + reserve G H v)) ∨
    6 ≤ R - 186 ∨ 6 ≤ out := by
  have le : highExcess G H v ≤ excess G v := by
    let A := outside G v ∩ H
    let f (x) := contacts G v x - 2
    change (∑ x ∈ A, f x) ≤ ∑ x ∈ outside G v, f x
    have eq := sum_sdiff (f := f) (show A ⊆ outside G v from inter_subset_left)
    omega
  by_cases a : 186+2 * excess G v < R
  · omega
  rcases split (by omega) with h|h
  · have : 2 < excess G v := Nat.lt_of_not_ge fun k => impossible_small k low h
    omega
  omega

structure Use where
  both : ℕ
  raw : ℕ
  pool : ℕ
  receive : ℕ

/-- An explicit integral choice of columns at a single vertex. -/
def assign (need raw clip incoming : ℕ) : Use :=
  if 0 < incoming then ⟨0,0,0,incoming⟩
  else if need = 0 then ⟨0,0,0,0⟩
  else if 1 ≤ raw ∧ 1 ≤ clip then ⟨1,0,0,0⟩
  else if 6 ≤ raw then ⟨0,1,0,0⟩
  else ⟨0,0,1,0⟩

theorem assign_ok {need raw clip incoming outgoing : ℕ}
    (one : need ≤ 1) (fundR : incoming ≤ raw) (fundC : incoming ≤ clip)
    (pick : need = 1 → (1 ≤ raw ∧ 1 ≤ clip) ∨ 6 ≤ raw ∨ 6 ≤ outgoing) :
    let a := assign need raw clip incoming
    a.receive = incoming ∧ 6*a.pool ≤ outgoing ∧
    a.both + 6*a.raw + a.receive ≤ raw ∧ a.both + a.receive ≤ clip ∧
    need ≤ a.both + a.raw + a.pool + a.receive ∧ a.both + a.raw + a.pool ≤ need := by
  unfold assign
  split_ifs <;> dsimp <;> omega

/-- No reverse unit is used twice. The limited pool also covers vertices
with positive incoming and their own demand. -/
theorem allocation (need raw clip incoming outgoing : Fin n → ℕ)
    (one : ∀ v, need v ≤ 1) (fundR : ∀ v, incoming v ≤ raw v)
    (fundC : ∀ v, incoming v ≤ clip v)
    (pick : ∀ v, need v = 1 →
      (1 ≤ raw v ∧ 1 ≤ clip v) ∨ 6 ≤ raw v ∨ 6 ≤ outgoing v)
    (balance : (∑ v, outgoing v) = ∑ v, incoming v) :
    let a (v) := assign (need v) (raw v) (clip v) (incoming v)
    (∑ v, 6*(a v).pool) ≤ (∑ v, (a v).receive) ∧
    ∀ v, (a v).both + 6*(a v).raw + (a v).receive ≤ raw v ∧
      (a v).both + (a v).receive ≤ clip v ∧
      need v ≤ (a v).both + (a v).raw + (a v).pool + (a v).receive ∧
      (a v).both + (a v).raw + (a v).pool ≤ need v := by
  intro a
  have ok (v) := assign_ok (one v) (fundR v) (fundC v) (pick v)
  refine ⟨?_,fun v => (ok v).2.2⟩
  have eq : (∑ v, (a v).receive) = ∑ v, incoming v :=
    sum_congr rfl fun v _ => (ok v).1
  rw [eq,← balance]
  exact sum_mono univ fun v _ => (ok v).2.1

#print axioms bare_count
#print axioms transfer
#print axioms raw_floor
#print axioms balance
#print axioms remaining
#print axioms choice
#print axioms allocation
end Erdos151.Order67.G11.LowerLinks.Reverse
