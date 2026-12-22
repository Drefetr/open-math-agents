import Order67ThirteenHighTwelveProfileDropConsequences

/-! Finite choices of low-pure highs that only the discarded neighbours of mark zero can cover. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

structure DiscardPlan where
  s : Nat
  n : Nat
  requested : Nat
  slack : Nat
deriving Repr, DecidableEq

structure DiscardTable where
  pure : Nat
  columns : List (Fin 13 × Nat)
  plans : List DiscardPlan

def DiscardStatic (p : Profile) (t : DiscardTable) : Prop :=
  p.b 0=8 ∧ p.d 0=0 ∧
  (∀ i : Fin 13, t.pure.testBit i → 8≤p.b i) ∧
  (∀ c ∈ t.columns, 8≤p.b c.1) ∧
  ∀ a ∈ t.plans,
    a.requested.testBit 0=false ∧
    8 < pop13 a.requested + (8 - (a.n-8) - pop13 (row p.rows 0 &&& a.s)) ∧
    (∀ i : Fin 13, a.requested.testBit i → t.pure.testBit i ∧
      (a.s.testBit i ∨ (2≤pop13 (row p.rows i &&& a.s) ∧ a.slack=0))) ∧
    (∀ i j : Fin 13, a.requested.testBit i → a.requested.testBit j → i≠j →
      (row p.rows i).testBit j ∨ ∃ c ∈ t.columns,
        c.2.testBit 0=true ∧ c.2.testBit i=true ∧ c.2.testBit j=true)

set_option synthInstance.maxSize 2048 in
instance (p : Profile) (t : DiscardTable) : Decidable (DiscardStatic p t) := by
  unfold DiscardStatic
  infer_instance

def discardScanAt (p : Profile) (t : DiscardTable) (s : Nat) : Bool :=
  if !independent p.rows s then true else
  let w := pop13 s
  let score := probeScore p s
  let spent := probeExcess p s
  (List.finRange 13).all fun i =>
    if s.testBit i then true else
    let b := p.b i
    let d := pop13 (row p.rows i)
    let f := pop13 (row p.rows i &&& s)
    (List.range 4).all fun j =>
      let n := 9+j
      let budget := rawRowBudget w d f score spent b
      (!t.pure.testBit i || !budget 1 n 0) &&
      (!budget 0 n 0 ||
        (t.columns.all (fun c => !decide (i=c.1) || (decide (s &&& c.2=c.2) && !budget 0 n 1)) &&
          (!decide (i.val=0) || t.plans.any (fun a =>
            decide (s=a.s ∧ n=a.n) && !budget 0 n (a.slack+1)))))

def DiscardInterval (p : Profile) (t : DiscardTable) (lo hi : Nat) : Prop :=
  ∀ s : Nat, lo≤s → s<hi → discardScanAt p t s=true

theorem discard_interval_of_check (p : Profile) (t : DiscardTable) (lo n : Nat)
    (h : (List.range n).all (fun j => discardScanAt p t (lo+j))=true) :
    DiscardInterval p t lo (lo+n) := by
  intro s hlo hhi
  have hh := List.all_eq_true.mp h (s-lo) (List.mem_range.mpr (by omega))
  change discardScanAt p t (lo+(s-lo))=true at hh
  rwa [show lo+(s-lo)=s by omega] at hh

theorem discard_interval_join {p : Profile} {t : DiscardTable} {a b c : Nat}
    (h : DiscardInterval p t a b) (k : DiscardInterval p t b c) : DiscardInterval p t a c := by
  intro s hA hC
  by_cases hb : s<b
  · exact h s hA hb
  · exact k s (by omega) hC

#print axioms discard_interval_of_check
#print axioms discard_interval_join
end Erdos151.Order67.RankTwelveProfile
