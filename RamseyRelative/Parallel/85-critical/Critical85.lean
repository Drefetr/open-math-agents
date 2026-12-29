import Std

/-! Two avoiding ranks of a fixed contact problem. Graph inputs are
specified in README. No exchange axiom on the ranks is needed. -/
namespace Erdos151.RamseyRelative.Critical85

abbrev Labels (ι : Type) := ι → Prop
def Sub {ι : Type} (U Y : Labels ι) : Prop := ∀ i, U i → Y i
def drop {ι : Type} (Y : Labels ι) (x : ι) : Labels ι := fun i => Y i ∧ i ≠ x

structure Profile (ι : Type) where
  p : Nat
  q : Nat
  n : Labels ι → Nat
  left : Labels ι → Nat
  right : Labels ι → Nat
  cap : ∀ U, n U + left U + right U ≤ p + q
  anti : ∀ {U Y}, Sub U Y → right Y ≤ right U
  erase : ∀ {Y : Labels ι} {x}, Y x → n (drop Y x) + 1 = n Y

variable {ι : Type} {s : Profile ι} {x : ι} {Y U : Labels ι} {t : Nat}

/-- t counts the contacted-shore selection including the private contact.
The last two fields record availability after dropping that one point,
and availability of the entire selection when x is absent. -/
structure Lift (s : Profile ι) (x : ι) (Y : Labels ι) (t : Nat) : Prop where
  mem : Y x
  total : s.n Y + t + s.right Y = s.p + s.q + 1
  minus : ∀ V, Sub V Y → t ≤ s.left V + 1
  whole : ∀ V, Sub V Y → ¬ V x → t ≤ s.left V

theorem exact_step (w : Lift s x Y t) :
    s.n Y + s.left Y + s.right Y = s.p + s.q ∧
    s.n (drop Y x) + s.left (drop Y x) + s.right (drop Y x) = s.p + s.q ∧
    s.left Y + 1 = t ∧ s.left (drop Y x) = t ∧
    s.right (drop Y x) = s.right Y := by
  have sub : Sub (drop Y x) Y := fun _ h => h.1
  have a := s.cap Y
  have b := s.cap (drop Y x)
  have c := s.erase w.mem
  have d := w.minus Y (fun _ h => h)
  have e := w.whole _ sub (fun h => h.2 rfl)
  have f := s.anti sub
  have g := w.total
  omega

/-- At the same opposite demand one can retain the selection of size t. -/
theorem descend (w : Lift s x Y t) (sub : Sub U Y)
    (high : s.n Y + s.right Y ≤ s.n U + s.right U) : Lift s x U t := by
  have a := s.cap U
  have b := w.minus U sub
  have c := w.total
  refine ⟨?_, by omega, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    have := w.whole U sub hn
    omega
  · exact fun V h => w.minus V (fun i z => sub i (h i z))
  · exact fun V h => w.whole V (fun i z => sub i (h i z))

def Minimal (s : Profile ι) (x : ι) (Y : Labels ι) (t : Nat) : Prop :=
  ∀ V, Sub V Y → Lift s x V t → Sub Y V

theorem minimal_demand (w : Lift s x Y t) (m : Minimal s x Y t)
    (sub : Sub U Y) (proper : ¬ Sub Y U) :
    s.n U + s.right U < s.n Y + s.right Y := by
  exact Nat.lt_of_not_ge fun h => proper (m U sub (descend w sub h))

theorem all_deletions (w : Lift s x Y t) (m : Minimal s x Y t)
    {y : ι} (hy : Y y) : s.right (drop Y y) = s.right Y := by
  have sub : Sub (drop Y y) Y := fun _ h => h.1
  have a := minimal_demand w m sub (fun h => (h y hy).2 rfl)
  have b := s.anti sub
  have c := s.erase hy
  omega

theorem singleton (w : Lift s x Y t) (full : t = s.p)
    (one : s.n (fun i => i = x) = 1) (miss : s.right (fun i => i = x) = s.q) :
    Lift s x (fun i => i = x) t := by
  have h := w.total
  exact descend w (fun i hi => (show i = x from hi).symm ▸ w.mem) (by omega)

/-- A whole replacement can be tested on just the opposite shore's
minimal positive thresholds. The replacement supplies ONE antitone
avoiding rank on all label sets. -/
theorem threshold_test (s : Profile ι) (newLeft : Labels ι → Nat)
    (bound : ∀ V, newLeft V ≤ s.p)
    (anti : ∀ {V W}, Sub V W → newLeft W ≤ newLeft V)
    (size : ∀ {V W}, Sub V W → ¬ Sub W V → s.n V < s.n W) :
    (∀ V, s.n V + newLeft V + s.right V ≤ s.p + s.q) ↔
    (∀ V, s.q < s.n V + s.right V →
      (∀ W, Sub W V → ¬ Sub V W → s.n W + s.right W < s.n V + s.right V) →
      s.n V + newLeft V + s.right V ≤ s.p + s.q) := by
  classical
  constructor
  · exact fun h V _ _ => h V
  intro test V
  suffices aux : ∀ m W, s.n W ≤ m → s.n W + newLeft W + s.right W ≤ s.p + s.q from
    aux (s.n V) V (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W hW
    by_cases pos : s.q < s.n W + s.right W
    · by_cases small : ∀ U, Sub U W → ¬ Sub W U →
          s.n U + s.right U < s.n W + s.right W
      · exact test W pos small
      · apply Classical.byContradiction
        intro fail
        apply small
        intro U sub strict
        have lt := size sub strict
        have h := ih (s.n U) (by omega) U (Nat.le_refl _)
        have a := anti sub
        omega
    · have b := bound W
      omega

/-- For w labels admitting padding by k centers over a shore of rank r
and deficit e, gap = M (r+k-1) - M r. The hypotheses are the neighborhood
bound and the return bound with four independent marked neighbors. -/
theorem padded {w k r e gap d z : Nat}
    (deg : d + z ≤ r + k)
    (ret : w + k + 3 ≤ e + gap + d + z) :
    w + 3 ≤ e + gap + r := by
  omega

/-- A minimal demand of size m has padding by k-1 after each deletion.
t counts the original contacts in those m labels. inc is the degree test
for a deletion of a neighbor, out for a nonneighbor. The last two tests
return the same vertex on each type of deletion. -/
theorem demand_bound {m k r e gap d t : Nat}
    (hk : 2 ≤ k) (hg : k ≤ gap + 2) (hd : 9 ≤ d) (hr : d ≤ r)
    (hm : 1 ≤ m) (ht : t ≤ m)
    (inc : 0 < t → d + t ≤ r + k)
    (out : t < m → d + t + 1 ≤ r + k)
    (retInc : 0 < t → m + k + 2 ≤ e + gap + d + t)
    (retOut : t < m → m + k + 1 ≤ e + gap + d + t) :
    m + 3 ≤ e + gap + r := by
  omega

/-- da = M (b+1) - M b. -/
theorem eight {a b w da : Nat} (small : min a b = 11)
    (shift : da + 2 ≤ a) (ord : w + 1 ≤ da) (ret : w + 3 ≤ b) : w ≤ 8 := by
  omega

/-- The deficient shore receives the labels. db = M (a+1) - M a. -/
theorem nine {a b w db : Nat} (small : min a b = 11)
    (shift : db + 2 ≤ b) (ord : w ≤ db) (ret : w + 2 ≤ a) : w ≤ 9 := by
  omega

#print axioms exact_step
#print axioms descend
#print axioms minimal_demand
#print axioms all_deletions
#print axioms singleton
#print axioms threshold_test
#print axioms padded
#print axioms demand_bound
#print axioms eight
#print axioms nine

end Erdos151.RamseyRelative.Critical85
