import order67_lean.master.OmitRoot

/-! The remaining integer windows at 33 highs. A small debt forces
a pure exterior, so no inactive low remains there. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

def thin33 (t : Nat) (e q : Int) : Prop :=
  (e = 18 ∧ 8 ≤ q ∧
    ((t ≤ 29 ∧ q ≤ 12) ∨ (t = 30 ∧ q ≤ 11) ∨ (t = 31 ∧ q ≤ 10) ∨ (t = 32 ∧ q ≤ 9))) ∨
  (e = 20 ∧ 8 ≤ q ∧ ((t = 28 ∧ q ≤ 10) ∨ (29 ≤ t ∧ t ≤ 30 ∧ q ≤ 9)))

instance (t : Nat) (e q : Int) : Decidable (thin33 t e q) := by unfold thin33; infer_instance

def quiet33 (e q : Int) : Prop :=
  (e = 18 ∧ q ≤ 4) ∨ (e = 20 ∧ q ≤ 1)

instance (e q : Int) : Decidable (quiet33 e q) := by unfold quiet33; infer_instance

structure Pure33 (G : Host) : Prop where
  levels : quiet33 (exc (J G)) (debt G - exc (J G))
  size : supportSize G = 34
  pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v
  noCross : crossing G = 0
  exactMarks : J G = marked G
  prices : OmissionRows G

def remaining33 (t : Nat) (e q : Int) : Prop :=
  (e = 18 ∧ 8 ≤ q ∧ ((t = 28 ∧ q ≤ 12) ∨ (t = 32 ∧ q ≤ 9))) ∨
  (e = 20 ∧ 8 ≤ q ∧ ((t = 28 ∧ q ≤ 10) ∨ (t = 29 ∧ q ≤ 9) ∨ (t = 30 ∧ q = 8)))

def Window33 (G : Host) : Prop :=
  remaining33 (supportSize G) (exc (J G)) (debt G - exc (J G)) ∨ Pure33 G

theorem pure_width {G : Host} (k : K4Free G) (p : Pure33 G) :
    Selection.width G + 8 * 34 + exc (J G) = 4 * edges G := by
  have h : twice (marked G) = Exterior41.total
      (fun v => (degree G v : Int) - Reduction.bareDegree G v) := by
    rw [← sum_degree]
    apply total_congr
    intro v
    have := degree_split G v
    omega
  unfold Selection.width exc
  rw [orderJ k,p.size,p.exactMarks,h,total_sub,total_add,sum_degree,twice_edges]
  omega

theorem pure_edges {G : Host} (k : K4Free G) (p : Pure33 G)
    (e : exc (J G) = 18) (lo : 413 ≤ edges G) (hi : edges G ≤ 415) :
    Selection.width G = 1362 ∨ Selection.width G = 1366 ∨ Selection.width G = 1370 := by
  have := pure_width k p
  omega

theorem pure33 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 33)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (low : quiet33 (exc (J G)) (debt G - exc (J G))) : Pure33 G := by
  have levels := low
  unfold quiet33 at low
  have pure := pure_cut f.free f.cap stop (by omega)
  obtain ⟨size,cross,j⟩ := pure_partition f.free f.cap done pure
  exact ⟨levels,by omega,pure,cross,j,omission_rows f.free f.cap pure (f.span (by omega)) nine ten⟩

def cutAt33 (c : Book) (a : AcrossRates) (t : Nat) (e d : Int) : Int :=
  scale * (3 * loss32 e d) - (c.live * t + c.e * e + c.debt * d) + c.one - acrossCost a c.H t e

def fits33 (c : Book) (a : AcrossRates) (t : Nat) (e d : Int) : Prop :=
  cutAt33 c a t e d ≤ c.f.cut

instance (c : Book) (a : AcrossRates) (t : Nat) (e d : Int) : Decidable (fits33 c a t e d) :=
  inferInstanceAs (Decidable (cutAt33 c a t e d ≤ c.f.cut))

theorem actual33 {G : Host} {c : Book} {a : AcrossRates}
    (h : fits33 c a (supportSize G) (exc (J G)) (debt G)) :
    scale * (3 * loss32 (exc (J G)) (debt G)) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut := h

end Erdos151.Order67.Master
