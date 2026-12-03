import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Weighted triangle capacity for width-seven support graphs

The two private outsiders of an anchor give a budget for its support neighbors
and incident support triangles. The finite-graph contradictions here use that
budget and the exact pattern of single-private anchors.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The support triangles having the given anchor as a vertex. -/
def supportTrianglesAt [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (x : V) : Finset (Finset V) :=
  (F.cliqueFinset 3).filter (x ∈ ·)

private def adjacentPairs (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) :
    Finset (Finset V) :=
  (S.powersetCard 2).filter fun (p : Finset V) => F.IsClique p

private theorem adjacentPairs_eq_of_clique (F : SimpleGraph V) (S : Finset V)
    [DecidableRel F.Adj] (hS : F.IsClique S) : adjacentPairs F S = S.powersetCard 2 := by
  apply filter_eq_self.mpr
  intro p hp
  exact hS.subset (fun _ hu => (mem_powersetCard.mp hp).1 hu)

private theorem neighborPairTriangles [Fintype V] (F : SimpleGraph V) (x : V) (S : Finset V)
    [DecidableRel F.Adj] (hN : S ⊆ F.neighborFinset x) :
    ((adjacentPairs F S).image (insert x) ⊆ supportTrianglesAt F x) ∧
    ((adjacentPairs F S).image (insert x)).card = (adjacentPairs F S).card := by
  have hx : x ∉ S := fun h => ((F.mem_neighborFinset x x).mp (hN h)).ne rfl
  have hPairSub {p : Finset V} (hp : p ∈ adjacentPairs F S) : p ⊆ S :=
    (mem_powersetCard.mp (mem_filter.mp hp).1).1
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hData := mem_filter.mp hp
    have hPair : F.IsNClique 2 p := ⟨hData.2, (mem_powersetCard.mp hData.1).2⟩
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (hPair.insert ?_), by simp⟩
    intro y hy
    exact (F.mem_neighborFinset x y).mp (hN (hPairSub hp hy))
  · apply card_image_of_injOn
    intro p hp q hq heq
    have hxp : x ∉ p := fun h => hx (hPairSub hp h)
    have hxq : x ∉ q := fun h => hx (hPairSub hq h)
    simpa only [erase_insert hxp, erase_insert hxq] using
      congrArg (fun t : Finset V => t.erase x) heq

private theorem privateWeightSum (D S : Finset V) (p : V → ℕ)
    (hp : ∀ v, p v = if v ∈ D then 1 else 2) :
    (∑ v ∈ S, p v) + (S ∩ D).card = 2 * S.card := by
  have hfilter : S.filter (· ∈ D) = S ∩ D := by
    ext v
    simp
  have hboole : (∑ v ∈ S, if v ∈ D then (1 : ℕ) else 0) = (S ∩ D).card := by
    rw [← hfilter]
    exact sum_boole (R := ℕ) (· ∈ D) S
  rw [← hboole, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, (2 : ℕ) := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ D <;> simp [hp, hv]
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- In the zero-excess width-seven case, each eligible ninth already needs
ten clique triangles. Its remaining capacity forces both single-private
anchors into its neighborhood, and any second ninth gives another triangle. -/
theorem widthSeven_zeroExcess_privateCapacity
    [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (single pure ninths : Finset V) (p : V → ℕ)
    (hp : ∀ v, p v = if v ∈ single then 1 else 2)
    (hSingle : single.card = 2) (hDisjoint : Disjoint pure single)
    (hPure : F.IsClique pure) (hSix : 6 ≤ pure.card)
    (hNinths : ninths ⊆ pure) (hTwoNinths : 2 ≤ ninths.card)
    (hDegree : ∀ x ∈ ninths, (F.neighborFinset x).card = 7)
    (hCapacity : ∀ x ∈ ninths,
      (∑ y ∈ F.neighborFinset x, p y) + (supportTrianglesAt F x).card ≤ 22) : False := by
  have cliqueData {x : V} (hx : x ∈ ninths) :
      let family := ((pure.erase x).powersetCard 2).image (insert x)
      family ⊆ supportTrianglesAt F x ∧ 10 ≤ family.card := by
    dsimp only
    have hxp := hNinths hx
    have hN : pure.erase x ⊆ F.neighborFinset x := by
      intro y hy
      exact (F.mem_neighborFinset x y).mpr
        (hPure hxp (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm)
    have hpureErase : F.IsClique (pure.erase x : Finset V) :=
      hPure.subset (fun _ hy => mem_of_mem_erase hy)
    have h := neighborPairTriangles F x (pure.erase x) hN
    rw [adjacentPairs_eq_of_clique F (pure.erase x) hpureErase] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, card_powersetCard, card_erase_of_mem hxp]
    have hFive : 5 ≤ pure.card - 1 := by omega
    exact Nat.choose_le_choose 2 hFive
  have lower {x : V} (hx : x ∈ ninths) :
      12 ≤ ∑ y ∈ F.neighborFinset x, p y := by
    have h := privateWeightSum single (F.neighborFinset x) p hp
    have hinter := card_le_card (inter_subset_right :
      F.neighborFinset x ∩ single ⊆ single)
    rw [hDegree x hx] at h
    rw [hSingle] at hinter
    omega
  have bothSingle {x : V} (hx : x ∈ ninths) : single ⊆ F.neighborFinset x := by
    have h := privateWeightSum single (F.neighborFinset x) p hp
    have hLower := (cliqueData hx).2.trans (card_le_card (cliqueData hx).1)
    have hcap := hCapacity x hx
    have hinter : single.card ≤ (F.neighborFinset x ∩ single).card := by
      rw [hDegree x hx] at h
      omega
    have heq := eq_of_subset_of_card_le inter_subset_right hinter
    rw [← heq]
    exact inter_subset_left
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp (show 1 < ninths.card by omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < single.card by omega)
  have hzp : z ∉ pure := fun h => disjoint_left.mp hDisjoint h hz
  have hxz := (F.mem_neighborFinset x z).mp (bothSingle hx hz)
  have hyz := (F.mem_neighborFinset y z).mp (bothSingle hy hz)
  have hT : {x, y, z} ∈ supportTrianglesAt F x := by
    have hpair : F.IsNClique 2 ({y, z} : Finset V) := by
      refine ⟨?_, ?_⟩
      · simpa only [coe_insert, coe_singleton] using
          (isClique_pair.mpr (fun _ => hyz) : F.IsClique {y, z})
      · simp [hyz.ne]
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (hpair.insert ?_), by simp⟩
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hPure (hNinths hx) (hNinths hy) hxy
    · exact hxz
  let family := ((pure.erase x).powersetCard 2).image (insert x)
  have hOld : {x, y, z} ∉ family := by
    intro h
    obtain ⟨s, hs, heq⟩ := mem_image.mp h
    have hzs : z ∈ insert x s := by rw [heq]; simp
    rcases mem_insert.mp hzs with rfl | hzs
    · exact hzp (hNinths hx)
    · exact hzp (mem_of_mem_erase ((mem_powersetCard.mp hs).1 hzs))
  have hExtra := card_le_card (insert_subset hT (cliqueData hx).1 :
    insert {x, y, z} family ⊆ supportTrianglesAt F x)
  rw [card_insert_of_notMem hOld] at hExtra
  have hTen : 10 ≤ family.card := (cliqueData hx).2
  have hCost := lower hx
  have hcap := hCapacity x hx
  omega

/-- In the excess-one case, losing at most three support pairs among six
neighbors of a ninth leaves at least twelve incident triangles. -/
theorem widthSeven_oneExcess_privateCapacity
    [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (x : V)
    (single peers : Finset V) (p : V → ℕ)
    (hp : ∀ v, p v = if v ∈ single then 1 else 2)
    (hSingle : single.card = 2) (hDegree : (F.neighborFinset x).card = 7)
    (hPeers : peers ⊆ F.neighborFinset x) (hSix : peers.card = 6)
    (hMissing : ((peers.powersetCard 2).filter fun (s : Finset V) => ¬ F.IsClique s).card ≤ 3)
    (hCapacity : (∑ y ∈ F.neighborFinset x, p y) + (supportTrianglesAt F x).card ≤ 22) :
    False := by
  have hPairs : (adjacentPairs F peers).card +
      ((peers.powersetCard 2).filter fun (s : Finset V) => ¬ F.IsClique s).card = 15 := by
    change ((peers.powersetCard 2).filter fun (s : Finset V) => F.IsClique s).card + _ = _
    rw [card_filter_add_card_filter_not, card_powersetCard, hSix]
    decide
  obtain ⟨hSub, hCard⟩ := neighborPairTriangles F x peers hPeers
  have hTri := card_le_card hSub
  rw [hCard] at hTri
  have hWeight := privateWeightSum single (F.neighborFinset x) p hp
  have hInter := card_le_card (inter_subset_right :
    F.neighborFinset x ∩ single ⊆ single)
  rw [hSingle] at hInter
  rw [hDegree] at hWeight
  omega

end Erdos151.Order67
