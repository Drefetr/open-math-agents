import order67_lean.lowerprices.Terminal

/-! Reconstructed deletion recursion. All restrictions use the original marked
relation. The local payment, loss table and terminal trimming still need proofs. -/
namespace Erdos151.Order67.LiveDeletion
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {P : Set67} {x : V}

def erase (P : Set67) (x : V) : Set67 := fun y => P y ∧ y ≠ x
noncomputable def energy (G : Host) (P : Set67) := exc (inherited G (WitnessCore.live G P))

theorem size_step (hx : P x) : count (erase P x) + 1 = count P := by
  have lt : count (erase P x) < count P :=
    count_lt (fun _ h => h.1) hx (fun h => h.2 rfl)
  have le : count P ≤ count (erase P x) + count (fun y => y = x) := by
    apply count_cover_le
    intro y hy
    by_cases e : y = x
    · exact .inr e
    · exact .inl ⟨hy,e⟩
  rw [count_singleton] at le
  omega

theorem shrink (hx : WitnessCore.live G P x) :
    count (WitnessCore.live G (erase P x)) < count (WitnessCore.live G P) :=
  count_lt (fun _ h => WitnessCore.live_mono (fun _ e => e.1) h) hx
    (fun h => (WitnessCore.live_subset h).2 rfl)

theorem drop (k : K4Free G) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (small : count (WitnessCore.live G P) ≤ 41)
    (hx : WitnessCore.live G P x) (bad : ¬ Colourable (inherited G (erase P x))) :
    energy G (erase P x) + 8 ≤ energy G P := by
  have lt := shrink hx
  have lo := (live_density k floor den bad (by omega)).1
  have a := live_drop (P := P) (P' := erase P x) k floor
    (fun _ e => e.1) lt (by omega)
  have b := lost_nonneg (Q := inherited G (WitnessCore.live G P))
    (fun _ h => WitnessCore.live_degree k (by obtain ⟨_,e⟩ := h; exact e.2.1))
    (WitnessCore.live G (erase P x))
  unfold energy
  omega

structure State (G : Host) (j : Nat) (P : Set67) : Prop where
  size : count P + j = 67
  limit : j ≤ 12
  small : count (WitnessCore.live G P) ≤ 41
  budget : ¬ Colourable (inherited G P) → energy G P + 8 * (j : Int) ≤ 102

variable {j : Nat}

theorem room (k : K4Free G) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (s : State G j P) (bad : ¬ Colourable (inherited G P)) :
    j < 12 := by
  have lo := (live_density k floor den bad s.small).2.1
  have hi := s.budget bad
  unfold energy at hi
  omega

theorem advance (k : K4Free G) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (s : State G j P) (bad : ¬ Colourable (inherited G P))
    (hx : WitnessCore.live G P x) : State G (j+1) (erase P x) := by
  have a := size_step (WitnessCore.live_subset hx)
  have b := s.size
  have c := shrink hx
  have d := s.small
  refine ⟨by omega, room k floor den s bad, by omega, ?_⟩
  intro child
  have := drop k floor den d hx child
  have := s.budget bad
  omega

/-- The first colourable restriction can occur sooner than the depth cap. -/
theorem last (k : K4Free G) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (s : State G j P) (hx : WitnessCore.live G P x)
    (low : energy G P < 16) : Colourable (inherited G (erase P x)) := by
  apply Classical.byContradiction
  intro bad
  have a := drop k floor den s.small hx bad
  have b := (live_density k floor den bad (Nat.le_trans (Nat.le_of_lt (shrink hx)) s.small)).2.1
  unfold energy at a low
  omega

/-- Potential is in thirds. Payments and losses use whole units.
The same vertex must satisfy both inequalities. -/
structure Plan (G : Host) (profile : List Nat) where
  admissible : Nat → Set67 → Prop
  root : admissible 0 (fun _ => True)
  potential : Set67 → Int
  loss : Nat → Set67 → Int
  choose : ∀ j P, State G j P → admissible j P → ¬ Colourable (inherited G P) →
    ∃ x pay, WitnessCore.live G P x ∧ admissible (j+1) (erase P x) ∧
      potential (erase P x) + 3 * pay ≤ potential P ∧
      loss (j+1) (erase P x) ≤ loss j P + pay
  finish : ∀ j P, State G j P → admissible j P → Colourable (inherited G P) →
    1336 - loss j P ≤ 4 * (ComparisonFloors.val profile j : Int) ∧
    ∃ D c, Trim.Valid G P D c ∧
      3 * (mass (Trim.bare G) P P + mass (Trim.bare G) P P + mass D P P) ≤ potential P

variable {profile : List Nat}

theorem run (k : K4Free G) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (p : Plan G profile) (fuel : Nat)
    (s : State G j P) (ok : p.admissible j P) (enough : 12 ≤ fuel + j) :
    ∃ (i : Nat) (S : Set67) (R B : Host) (pay : Int),
      i ≤ 12 ∧ count S = 67-i ∧ ComparisonOK G S R ∧ ComparisonOK G S B ∧
      1336 - p.loss j P ≤ 4 * (ComparisonFloors.val profile i : Int) + pay ∧
      3 * (mass R S S + mass B S S + pay) ≤ p.potential P := by
  induction fuel generalizing j P with
  | zero | succ _ _ =>
    by_cases good : Colourable (inherited G P)
    · obtain ⟨lo,D,c,v,hi⟩ := p.finish j P s ok good
      have size := s.size
      refine ⟨j,P,_,_,0,s.limit,by omega,Trim.ok v true,Trim.ok v false,by omega,?_⟩
      rw [Trim.side_mass v, Int.add_zero]
      exact hi
    · have h := room k floor den s good
      first
      | omega
      | rename_i n ih
        obtain ⟨x,pay,hx,nextOk,a,b⟩ := p.choose j P s ok good
        obtain ⟨i,S,R,B,r,u,t,v,w,l,m⟩ := ih (advance k floor den s good hx) nextOk (by omega)
        exact ⟨i,S,R,B,r+pay,u,t,v,w,by omega,by omega⟩

theorem live26 (k : K4Free G) (cap : Cap G)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (nine : ComparisonFloors.Nine) (elem : ComparisonFloors.Elementary)
    {r : V → Nat} (p : Plan G floors56)
    (start : p.potential (fun _ => True) ≤ width3 G r)
    (table : p.loss 0 (fun _ => True) ≤ loss26 G) : Live26 G r := by
  apply live_of_paid nine elem cap
  intro _ small _ hi _ _ _ _
  have s : State G 0 (fun _ => True) := by
    refine ⟨count_all 67,by decide,?_,?_⟩
    · rw [WitnessCore.live_all]
      change supportSize G ≤ 41
      exact small
    · intro _
      unfold energy
      rw [WitnessCore.live_all]
      simpa [J] using hi
  obtain ⟨i,S,R,B,pay,u,t,v,w,l,m⟩ := run k floor den p 12 s p.root (by decide)
  exact ⟨i,S,R,B,pay,u,t,v,w,by omega,by omega⟩

theorem exclude26 (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (hh : highCount G = 26) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (nine : ComparisonFloors.Nine) (elem : ComparisonFloors.Elementary)
    (rows : ∀ r (L : Links G r), (∀ x, Retains G x (r x)) →
      (∀ x, ∃ I, count I = r x ∧ Saturated (L.F x) ((marked G).adj x) I) →
      Contacts L ∧ ∃ p : Plan G floors56,
        p.potential (fun _ => True) ≤ width3 G r ∧ p.loss 0 (fun _ => True) ≤ loss26 G) :
    False := by
  apply exclude_original26 k cap bad hh floor den
  intro r L ret sat
  obtain ⟨contacts,p,start,table⟩ := rows r L ret sat
  exact ⟨contacts,live26 k cap floor den nine elem p start table⟩

#print axioms exclude26
#print axioms drop
#print axioms advance
#print axioms last
#print axioms run
#print axioms live26
end Erdos151.Order67.LiveDeletion
