import Order67TriangleFreeAtlasEightBase
import Order67TriangleFreeAtlasEightLevel8
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Powerset

/-! The eight-high finite projection at ordinary independence nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- Effective contacts from selected lows, selected high spokes, and omitted highs. -/
def eightHighProjectedEffectiveCap (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (c : Fin 8 → Nat) (S : Finset (Fin 8)) : Nat :=
  5 * (9 - S.card) + (∑ x ∈ S, c x) +
    ∑ y ∈ univ \ S, min 2 ((S.filter (B.Adj y)).card)

def EightHighProjectedCandidate (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (c : Fin 8 → Nat) (S : Finset (Fin 8)) : Prop :=
  4 ≤ S.card ∧ B.IsIndepSet S ∧ 52 ≤ eightHighProjectedEffectiveCap B c S

instance (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj] (c : Fin 8 → Nat) (S : Finset (Fin 8)) :
    Decidable (EightHighProjectedCandidate B c S) := by
  unfold EightHighProjectedCandidate
  infer_instance

/-- A nonbare pair can use the three-spoke argument. Two six-spoke
centers can use the separate all-low argument regardless of their edge. -/
def EightHighPairAvoidanceRequired (B : SimpleGraph (Fin 8)) (c : Fin 8 → Nat)
    (u v : Fin 8) : Prop :=
  (¬ B.Adj u v ∧ (3 ≤ c u ∨ 3 ≤ c v)) ∨ (c u = 6 ∧ c v = 6)

instance (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj] (c : Fin 8 → Nat) (u v : Fin 8) :
    Decidable (EightHighPairAvoidanceRequired B c u v) := by
  unfold EightHighPairAvoidanceRequired
  infer_instance

/-- A grade-seven center retains at least five neighbors after two
ordinary enlargements. The smallest possible retained low count is
checked against both the raw and effective budgets. -/
def EightHighProjectedRetention (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (c : Fin 8 → Nat) (u : Fin 8) (S : Finset (Fin 8)) : Prop :=
  let e := (S.filter (B.Adj u)).card
  let q := 5 - e
  B.degree u - e ≤ 2 ∧ S.card - e ≤ 4 ∧ q ≤ c u ∧ q ≤ 9 - S.card ∧
  52 + (e + q - 2) ≤ 5 * (9 - S.card) + (∑ x ∈ S, (c x + B.degree x)) ∧
  52 + q + min 2 e ≤ eightHighProjectedEffectiveCap B c S + 2

instance (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (c : Fin 8 → Nat) (u : Fin 8) (S : Finset (Fin 8)) :
    Decidable (EightHighProjectedRetention B c u S) := by
  unfold EightHighProjectedRetention
  infer_instance

/-- These four conditions are the graph-side inputs to the finite exclusion. -/
structure EightHighProjectedProfile (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (c : Fin 8 → Nat) : Prop where
  spokeBounds : ∀ v, c v ≤ 6 ∧ 6 ≤ c v + B.degree v ∧ c v + B.degree v ≤ 7
  avoidSingle : ∀ u, ∃ S, EightHighProjectedCandidate B c S ∧ u ∉ S
  avoidPair : ∀ u v, u ≠ v → EightHighPairAvoidanceRequired B c u v →
    ∃ S, EightHighProjectedCandidate B c S ∧ u ∉ S ∧ v ∉ S
  retainCenter : ∀ u, c u + B.degree u = 7 →
    ∃ S, EightHighProjectedCandidate B c S ∧ u ∉ S ∧ EightHighProjectedRetention B c u S

private def eightHighLower (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj] (v : Fin 8) : Nat :=
  6 - B.degree v

private def eightHighUpper (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj] (v : Fin 8) : Nat :=
  min 6 (7 - B.degree v)

private theorem eight_high_effective_mono {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {lo hi : Fin 8 → Nat} (hle : ∀ v, lo v ≤ hi v) (S : Finset (Fin 8)) :
    eightHighProjectedEffectiveCap B lo S ≤ eightHighProjectedEffectiveCap B hi S := by
  have hSum : (∑ v ∈ S, lo v) ≤ ∑ v ∈ S, hi v := sum_le_sum fun v _ => hle v
  unfold eightHighProjectedEffectiveCap
  omega

private theorem eight_high_candidate_mono {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {lo hi : Fin 8 → Nat} (hle : ∀ v, lo v ≤ hi v) {S : Finset (Fin 8)}
    (h : EightHighProjectedCandidate B lo S) : EightHighProjectedCandidate B hi S :=
  ⟨h.1, h.2.1, h.2.2.trans (eight_high_effective_mono hle S)⟩

private theorem eight_high_retention_mono {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {lo hi : Fin 8 → Nat} (hle : ∀ v, lo v ≤ hi v) {u : Fin 8} {S : Finset (Fin 8)}
    (h : EightHighProjectedRetention B lo u S) : EightHighProjectedRetention B hi u S := by
  have hSum : (∑ v ∈ S, (lo v + B.degree v)) ≤ ∑ v ∈ S, (hi v + B.degree v) :=
    sum_le_sum fun v _ => Nat.add_le_add_right (hle v) _
  have hEffective := eight_high_effective_mono (B := B) hle S
  unfold EightHighProjectedRetention at h ⊢
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3.trans (hle u), h4, by omega, by omega⟩

private theorem eight_high_pair_mono {B : SimpleGraph (Fin 8)} {lo hi : Fin 8 → Nat}
    (hle : ∀ v, lo v ≤ hi v) (hCap : ∀ v, hi v ≤ 6) {u v : Fin 8}
    (h : EightHighPairAvoidanceRequired B lo u v) : EightHighPairAvoidanceRequired B hi u v := by
  rcases h with ⟨hNonedge, hThree⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hNonedge, hThree.imp (fun h => h.trans (hle u)) (fun h => h.trans (hle v))⟩
  · exact Or.inr ⟨le_antisymm (hCap u) (hu ▸ hle u), le_antisymm (hCap v) (hv ▸ hle v)⟩

private theorem eight_high_profile_bounds {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {c : Fin 8 → Nat} (h : EightHighProjectedProfile B c) :
    (∀ v, eightHighLower B v ≤ c v) ∧ (∀ v, c v ≤ eightHighUpper B v) := by
  constructor
  · intro v
    have hLower := (h.spokeBounds v).2.1
    unfold eightHighLower
    omega
  · intro v
    obtain ⟨hc, _, hGrade⟩ := h.spokeBounds v
    exact le_min hc (by omega)

private theorem eight_high_bounds_width (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (v : Fin 8) : eightHighUpper B v ≤ eightHighLower B v + 1 := by
  have h := min_le_right 6 (7 - B.degree v)
  unfold eightHighUpper eightHighLower
  omega

private def EightHighDirectFailure (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (u v : Fin 8) : Prop :=
  (u = v ∨ (¬ B.Adj u v ∧ (B.degree u ≤ 3 ∨ B.degree v ≤ 3))) ∧
  ¬ ∃ S ∈ (univ \ {u, v}).powerset, EightHighProjectedCandidate B (eightHighUpper B) S

private def eightHighCandidateCheck (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (c : Fin 8 → Nat) (S : Finset (Fin 8)) : Bool :=
  decide (4 ≤ S.card) && decide (B.IsIndepSet S) && decide (52 ≤ eightHighProjectedEffectiveCap B c S)

private theorem eight_high_candidate_check_iff {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {c : Fin 8 → Nat} {S : Finset (Fin 8)} :
    eightHighCandidateCheck B c S = true ↔ EightHighProjectedCandidate B c S := by
  simp [eightHighCandidateCheck, EightHighProjectedCandidate, and_assoc]

local instance : Std.Commutative Bool.and := ⟨Bool.and_comm⟩
local instance : Std.Associative Bool.and := ⟨Bool.and_assoc⟩

private theorem eight_high_bool_fold_sound {α : Type} {s : Finset α} {f : α → Bool}
    (h : s.fold Bool.and true f = true) : ∀ x ∈ s, f x = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Bool.and_eq_true] at h
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private def eightHighDirectFailureCheck (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (u v : Fin 8) : Bool :=
  decide (u = v ∨ (¬ B.Adj u v ∧ (B.degree u ≤ 3 ∨ B.degree v ≤ 3))) &&
    (univ \ {u, v}).powerset.fold Bool.and true
      (fun S => !(eightHighCandidateCheck B (eightHighUpper B) S))

private theorem eight_high_direct_failure_check_sound {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {u v : Fin 8} (hCheck : eightHighDirectFailureCheck B u v = true) :
    EightHighDirectFailure B u v := by
  simp only [eightHighDirectFailureCheck, Bool.and_eq_true] at hCheck
  refine ⟨of_decide_eq_true hCheck.1, ?_⟩
  rintro ⟨S, hS, hCandidate⟩
  have hReject := eight_high_bool_fold_sound hCheck.2 S hS
  simp [eight_high_candidate_check_iff.mpr hCandidate] at hReject

private theorem eight_high_direct_failure_sound {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {u v : Fin 8} (hFail : EightHighDirectFailure B u v) {c : Fin 8 → Nat} :
    ¬ EightHighProjectedProfile B c := by
  intro h
  obtain ⟨_, hUpper⟩ := eight_high_profile_bounds h
  obtain ⟨S, hS, hu, hv⟩ : ∃ S, EightHighProjectedCandidate B c S ∧ u ∉ S ∧ v ∉ S := by
    by_cases he : u = v
    · subst v
      obtain ⟨S, hS, hu⟩ := h.avoidSingle u
      exact ⟨S, hS, hu, hu⟩
    · obtain ⟨hNonedge, hDegree⟩ := hFail.1.resolve_left he
      have hSpokes (x : Fin 8) (hx : B.degree x ≤ 3) : 3 ≤ c x := by
        have hLower := (h.spokeBounds x).2.1
        omega
      exact h.avoidPair u v he (Or.inl ⟨hNonedge, hDegree.imp (hSpokes u) (hSpokes v)⟩)
  have hSub : S ⊆ univ \ {u, v} := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hu hx
    · exact hv hx
  exact hFail.2 ⟨S, mem_powerset.mpr hSub, eight_high_candidate_mono hUpper hS⟩

private inductive EightHighColorTree
  | single (u : Fin 8)
  | pair (u v : Fin 8)
  | retain (u : Fin 8)
  | split (v : Fin 8) (lower upper : EightHighColorTree)

private def EightHighColorTree.check (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (menu : List (Finset (Fin 8))) (lo hi : Fin 8 → Nat) : EightHighColorTree → Bool
  | .single u =>
    decide (¬ ∃ S ∈ menu, u ∉ S ∧ 52 ≤ eightHighProjectedEffectiveCap B hi S)
  | .pair u v =>
    decide (u ≠ v ∧ EightHighPairAvoidanceRequired B lo u v ∧
      ¬ ∃ S ∈ menu, u ∉ S ∧ v ∉ S ∧ 52 ≤ eightHighProjectedEffectiveCap B hi S)
  | .retain u =>
    decide (7 ≤ lo u + B.degree u ∧
      ¬ ∃ S ∈ menu, u ∉ S ∧ 52 ≤ eightHighProjectedEffectiveCap B hi S ∧
        EightHighProjectedRetention B hi u S)
  | .split v lower upper =>
    lower.check B menu lo (Function.update hi v (lo v)) &&
      upper.check B menu (Function.update lo v (hi v)) hi

private theorem eight_high_color_tree_sound {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {c : Fin 8 → Nat} (h : EightHighProjectedProfile B c) {menu : List (Finset (Fin 8))}
    (hMenu : ∀ S, EightHighProjectedCandidate B c S → S ∈ menu) (tree : EightHighColorTree)
    {lo hi : Fin 8 → Nat} (hLo : ∀ v, lo v ≤ c v) (hHi : ∀ v, c v ≤ hi v)
    (hWidth : ∀ v, hi v ≤ lo v + 1) (hCheck : tree.check B menu lo hi = true) : False := by
  induction tree generalizing lo hi with
  | single u =>
    have hFail : ¬ ∃ S ∈ menu, u ∉ S ∧ 52 ≤ eightHighProjectedEffectiveCap B hi S :=
      of_decide_eq_true hCheck
    obtain ⟨S, hS, hu⟩ := h.avoidSingle u
    exact hFail ⟨S, hMenu S hS, hu, (eight_high_candidate_mono hHi hS).2.2⟩
  | pair u v =>
    have hFail : u ≠ v ∧ EightHighPairAvoidanceRequired B lo u v ∧
        ¬ ∃ S ∈ menu, u ∉ S ∧ v ∉ S ∧ 52 ≤ eightHighProjectedEffectiveCap B hi S :=
      of_decide_eq_true hCheck
    have hRequired := eight_high_pair_mono hLo (fun x => (h.spokeBounds x).1) hFail.2.1
    obtain ⟨S, hS, hu, hv⟩ := h.avoidPair u v hFail.1 hRequired
    exact hFail.2.2 ⟨S, hMenu S hS, hu, hv, (eight_high_candidate_mono hHi hS).2.2⟩
  | retain u =>
    have hFail : 7 ≤ lo u + B.degree u ∧
        ¬ ∃ S ∈ menu, u ∉ S ∧ 52 ≤ eightHighProjectedEffectiveCap B hi S ∧
          EightHighProjectedRetention B hi u S := of_decide_eq_true hCheck
    have hLower := hLo u
    have hUpper := (h.spokeBounds u).2.2
    have hSeven : c u + B.degree u = 7 := by omega
    obtain ⟨S, hS, hu, hRetain⟩ := h.retainCenter u hSeven
    exact hFail.2 ⟨S, hMenu S hS, hu, (eight_high_candidate_mono hHi hS).2.2,
      eight_high_retention_mono hHi hRetain⟩
  | split v lower upper ihLower ihUpper =>
    simp only [EightHighColorTree.check, Bool.and_eq_true] at hCheck
    by_cases he : c v = lo v
    · apply ihLower hLo ?_ ?_ hCheck.1
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self, he]
        · simpa [Function.update_of_ne hx] using hHi x
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self]
          omega
        · simpa [Function.update_of_ne hx] using hWidth x
    · have hEq : c v = hi v := by
        have hLower := hLo v
        have hUpper := hHi v
        have hOne := hWidth v
        omega
      apply ihUpper ?_ hHi ?_ hCheck.2
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self, hEq]
        · simpa [Function.update_of_ne hx] using hLo x
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self]
          omega
        · simpa [Function.update_of_ne hx] using hWidth x

private def eightHighMaskSet (mask : Nat) : Finset (Fin 8) :=
  univ.filter fun v => mask.testBit v.val

private def EightHighMenuCovers (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (menu : List (Finset (Fin 8))) : Prop :=
  ∀ S ∈ (univ : Finset (Fin 8)).powerset,
    EightHighProjectedCandidate B (eightHighUpper B) S → S ∈ menu

private def eightHighMenuCheck (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (menu : List (Finset (Fin 8))) : Bool :=
  (univ : Finset (Fin 8)).powerset.fold Bool.and true fun S =>
    !(eightHighCandidateCheck B (eightHighUpper B) S) || decide (S ∈ menu)

private theorem eight_high_menu_check_sound {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {menu : List (Finset (Fin 8))} (hCheck : eightHighMenuCheck B menu = true) :
    EightHighMenuCovers B menu := by
  intro S hS hCandidate
  have hEntry := eight_high_bool_fold_sound hCheck S hS
  simpa [eight_high_candidate_check_iff.mpr hCandidate] using hEntry

private inductive EightHighAtlasCertificate
  | direct (u v : Fin 8)
  | colored (masks : List Nat) (tree : EightHighColorTree)

private def EightHighAtlasCertificate.check (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj] :
    EightHighAtlasCertificate → Bool
  | .direct u v => eightHighDirectFailureCheck B u v
  | .colored masks tree =>
    let menu := masks.map eightHighMaskSet
    eightHighMenuCheck B menu &&
      tree.check B menu (eightHighLower B) (eightHighUpper B)

private theorem eight_high_atlas_certificate_sound {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {cert : EightHighAtlasCertificate} (hCheck : cert.check B = true) (c : Fin 8 → Nat) :
    ¬ EightHighProjectedProfile B c := by
  cases cert with
  | direct u v => exact eight_high_direct_failure_sound (eight_high_direct_failure_check_sound hCheck)
  | colored masks tree =>
    intro h
    obtain ⟨hLo, hHi⟩ := eight_high_profile_bounds h
    simp only [EightHighAtlasCertificate.check, Bool.and_eq_true] at hCheck
    have hCover : EightHighMenuCovers B (masks.map eightHighMaskSet) :=
      eight_high_menu_check_sound hCheck.1
    have hMenu (S : Finset (Fin 8)) (hS : EightHighProjectedCandidate B c S) :
        S ∈ masks.map eightHighMaskSet :=
      hCover S (mem_powerset.mpr (subset_univ _)) (eight_high_candidate_mono hHi hS)
    exact eight_high_color_tree_sound h hMenu tree hLo hHi (eight_high_bounds_width B) hCheck.2

-- BEGIN GENERATED EIGHT-HIGH CERTIFICATES
private def eightHighAtlasCertificates : Array EightHighAtlasCertificate := #[
  .direct 0 1,
  .direct 0 1,
  .direct 0 5,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 4 5,
  .direct 0 5,
  .direct 0 3,
  .direct 0 0,
  .direct 0 4,
  .direct 0 1,
  .colored [31, 47, 55, 59, 61, 62, 63, 79, 87, 91, 93, 94, 95, 103, 107, 109, 110, 111, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127]
    (.split 3
      (.pair 0 1)
      (.retain 3)),
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 4 5,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 2 3,
  .direct 2 2,
  .direct 0 0,
  .direct 0 0,
  .direct 2 4,
  .direct 2 4,
  .direct 0 1,
  .direct 3 4,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 2 2,
  .direct 0 1,
  .colored [31, 47, 55, 59, 61, 62, 63, 79, 87, 91, 93, 94, 95, 103, 107, 109, 110, 111, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127]
    (.split 2
      (.pair 0 1)
      (.retain 2)),
  .direct 0 0,
  .direct 0 0,
  .direct 0 5,
  .direct 0 3,
  .direct 0 0,
  .direct 0 4,
  .direct 0 3,
  .colored [27, 29, 43, 45, 51, 53, 58, 59, 60, 61, 75, 77, 83, 85, 90, 91, 92, 93, 99, 101, 106, 107, 108, 109, 114, 115, 116, 117, 121, 122, 123, 124, 125]
    (.split 3
      (.pair 0 4)
      (.retain 3)),
  .direct 0 0,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 2,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 2,
  .direct 0 1,
  .direct 0 3,
  .direct 0 0,
  .direct 0 0,
  .direct 1 1,
  .colored [15, 23, 27, 30, 31, 45, 53, 57, 60, 61, 71, 75, 78, 79, 83, 86, 87, 90, 91, 93, 94, 95]
    (.split 1
      (.pair 0 2)
      (.retain 1)),
  .direct 1 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63, 89, 105, 113, 120, 121, 135]
    (.split 1
      (.pair 3 4)
      (.retain 1)),
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63, 121]
    (.split 1
      (.pair 0 2)
      (.retain 1)),
  .colored [15, 23, 27, 29, 30, 31, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63, 89, 135]
    (.split 1
      (.pair 0 2)
      (.retain 1)),
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .colored [15, 23, 27, 30, 31, 39, 43, 46, 47, 51, 54, 55, 58, 59, 61, 62, 63, 93, 109, 117, 121, 124, 125]
    (.split 1
      (.pair 0 2)
      (.retain 1)),
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .colored [31, 47, 55, 59, 61, 62, 63, 79, 87, 91, 93, 94, 95, 103, 107, 109, 110, 111, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127]
    (.split 1
      (.pair 0 2)
      (.retain 1)),
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .colored [85, 86, 89, 90, 101, 102, 105, 106, 149, 150, 153, 154, 165, 166, 169, 170]
    (.split 0
      (.split 2
        (.pair 1 3)
        (.retain 2))
      (.retain 0)),
  .direct 4 5,
  .colored [101, 102, 105, 106, 149, 150, 153, 154]
    (.split 0
      (.split 2
        (.pair 1 3)
        (.retain 2))
      (.retain 0)),
  .direct 4 5,
  .direct 2 5,
  .direct 2 3,
  .direct 2 7,
  .direct 2 4,
  .direct 2 3,
  .direct 2 2,
  .direct 0 0,
  .direct 0 0,
  .direct 2 4,
  .direct 2 4,
  .direct 2 3,
  .direct 3 4,
  .direct 2 3,
  .direct 2 5,
  .direct 4 4,
  .direct 2 2,
  .direct 2 3,
  .colored [29, 30, 45, 46, 53, 54, 57, 58, 61, 62, 77, 78, 85, 86, 89, 90, 93, 94, 101, 102, 105, 106, 109, 110, 113, 114, 117, 118, 121, 122, 124, 125, 126]
    (.split 2
      (.pair 3 4)
      (.retain 2)),
  .direct 2 2,
  .direct 0 0,
  .direct 0 4,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 3 3,
  .direct 0 2,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 1 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 1 1,
  .direct 1 1,
  .direct 0 0,
  .direct 0 1,
  .direct 1 1,
  .direct 1 1,
  .direct 1 1,
  .direct 0 0,
  .direct 0 0,
  .colored [102, 105, 150, 153]
    (.split 0
      (.split 3
        (.single 1)
        (.retain 3))
      (.retain 0)),
  .direct 0 5,
  .direct 0 0,
  .direct 0 4,
  .direct 4 4,
  .direct 0 0,
  .direct 1 1,
  .direct 1 1,
  .direct 0 0,
  .direct 1 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 2,
  .direct 0 1,
  .direct 0 0,
  .direct 0 1,
  .direct 0 2,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 5 5,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 2 4,
  .direct 2 2,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 2,
  .direct 0 0,
  .direct 0 2,
  .direct 0 1,
  .direct 0 2,
  .direct 0 1,
  .direct 0 3,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 2,
  .direct 2 2,
  .direct 0 1,
  .direct 0 0,
  .direct 0 1,
  .direct 1 2,
  .direct 0 0,
  .direct 0 0,
  .direct 1 1,
  .direct 1 2,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 2,
  .direct 0 1,
  .direct 0 3,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 1 3,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 2 3,
  .direct 2 3,
  .direct 2 3,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .colored [15, 23, 27, 29, 31, 46, 54, 58, 60, 62, 71, 75, 77, 79, 83, 85, 87, 89, 91, 93, 94, 95]
    (.split 0
      (.pair 1 2)
      (.retain 0)),
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 120, 135]
    (.split 0
      (.pair 3 4)
      (.retain 0)),
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]
    (.split 0
      (.pair 1 2)
      (.retain 0)),
  .direct 0 1,
  .direct 0 2,
  .direct 0 1,
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 92, 108, 116, 120, 124]
    (.split 2
      (.pair 0 3)
      (.retain 2)),
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 124]
    (.split 0
      (.pair 1 2)
      (.retain 0)),
  .colored [15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 92]
    (.split 0
      (.pair 1 2)
      (.retain 0)),
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .colored [15, 23, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 62, 63, 94, 110, 118, 122, 124, 126]
    (.split 0
      (.pair 1 2)
      (.retain 0)),
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 2 2,
  .direct 0 0,
  .direct 0 0,
  .direct 0 3,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 0,
  .direct 0 0,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .direct 0 1,
  .colored [31, 47, 55, 59, 61, 62, 63, 79, 87, 91, 93, 94, 95, 103, 107, 109, 110, 111, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127]
    (.split 0
      (.pair 1 2)
      (.retain 0)),
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
  .direct 0 0,
]

def eightHighColoredIndices : List Nat := [12, 35, 43, 72, 79, 80, 81, 85, 99, 107, 109, 128, 170, 282, 312, 313, 317, 318, 319, 335, 390]
-- END GENERATED EIGHT-HIGH CERTIFICATES

/-- Kernel check of the certificate recorded at an atlas index. -/
def eightHighCheckRow (i : Nat) : Bool :=
  (eightHighAtlasCertificates[i]?.getD (.direct 0 0)).check
    (atlasGraphOfRows (atlasLevel8Rows[i]?.getD #[]))

private def EightHighAtlasCertificate.directCheck (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (i : Nat) : EightHighAtlasCertificate → Bool
  | .direct u v => eightHighDirectFailureCheck B u v
  | .colored _ _ => decide (i ∈ eightHighColoredIndices)

/-- A direct obstruction or membership in the finite list of colored indices. -/
def eightHighDirectCheckRow (i : Nat) : Bool :=
  (eightHighAtlasCertificates[i]?.getD (.direct 0 0)).directCheck
    (atlasGraphOfRows (atlasLevel8Rows[i]?.getD #[])) i

private theorem eight_high_direct_certificate_check {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    {cert : EightHighAtlasCertificate} {i : Nat} (hDirect : cert.directCheck B i = true)
    (hColored : i ∈ eightHighColoredIndices → cert.check B = true) : cert.check B = true := by
  cases cert with
  | direct u v => exact hDirect
  | colored masks tree => exact hColored (of_decide_eq_true hDirect)

theorem eight_high_direct_check_of_block {base len i : Nat}
    (h : ∀ j : Fin len, eightHighDirectCheckRow (base + j.val) = true)
    (hLo : base ≤ i) (hHi : i < base + len) : eightHighDirectCheckRow i = true := by
  have hCheck := h ⟨i - base, by omega⟩
  change eightHighDirectCheckRow (base + (i - base)) = true at hCheck
  simpa [Nat.add_sub_of_le hLo] using hCheck

set_option maxRecDepth 20000 in
theorem eight_high_atlas_row_sound (i : Fin 410) (c : Fin 8 → Nat)
    (hDirect : eightHighDirectCheckRow i.val = true)
    (hColored : ∀ j ∈ eightHighColoredIndices, eightHighCheckRow j = true) :
    ¬ EightHighProjectedProfile (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])) c := by
  have hChecked : eightHighCheckRow i.val = true :=
    eight_high_direct_certificate_check
      (B := atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[]))
      (cert := eightHighAtlasCertificates[i.val]?.getD (.direct 0 0)) hDirect (hColored i.val)
  exact eight_high_atlas_certificate_sound
    (B := atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[]))
    (cert := eightHighAtlasCertificates[i.val]?.getD (.direct 0 0)) hChecked c

end Erdos151.Order67
