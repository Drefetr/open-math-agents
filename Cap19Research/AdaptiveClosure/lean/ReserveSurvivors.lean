import Trace19

/-!
Reserve q-1 live vertices disjoint from the complete deletion set D.
If all those survivors had low exterior bare degree, D would have to
be expensive. A price for each of the two disjoint roles gives a test
on the initial rows. The erased cost v can include marked contacts.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β d U a b : ℤ} {G : SimpleGraph (Fin n)}
  {P D : Finset (Fin n)} {x : Fin n} {v : Fin n → ℤ}

/-- A vertex may be deleted, reserved as a low survivor, or unused.
Take the maximum locally since these three roles are mutually exclusive. -/
def reserveCharge (G : SimpleGraph (Fin n)) (v : Fin n → ℤ) (d a b : ℤ) (y : Fin n) : ℤ :=
  max (max 0 (a - v y))
    (if into (bare G) (univ \ liveSet G univ) y < d then b else 0)

/-- Lower price for k+1 deletions compatible with q-1 low survivors. -/
def reservePrice (G : SimpleGraph (Fin n)) (q k : ℕ) (v : Fin n → ℤ) (d a b : ℤ) : ℤ :=
  ((k+1:ℕ):ℤ)*a + ((q-1:ℕ):ℤ)*b -
    ∑ y ∈ liveSet G univ, reserveCharge G v d a b y

/-- A price pair witnessing that the erased budget precludes reserving
q-1 survivors all of exterior bare degree strictly below d. -/
def ReservedCut (G : SimpleGraph (Fin n)) (q k : ℕ) (v : Fin n → ℤ) (U d : ℤ) : Prop :=
  ∃ a b : ℤ, 0 ≤ b ∧ U < reservePrice G q k v d a b

theorem reservePrice_le {S : Finset (Fin n)}
    (sub : D ⊆ liveSet G univ) (len : D.card = k+1)
    (live : S ⊆ liveSet G univ) (many : q-1 ≤ S.card)
    (dis : Disjoint D S)
    (low : ∀ y ∈ S, into (bare G) (univ \ liveSet G univ) y < d)
    (hb : 0 ≤ b) :
    reservePrice G q k v d a b ≤ ∑ y ∈ D, v y := by
  let charge := reserveCharge G v d a b
  have erased : ∑ y ∈ D, (a-v y) ≤ ∑ y ∈ D, charge y := by
    refine sum_le_sum fun y _ => ?_
    exact (le_max_right _ _).trans (le_max_left _ _)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,len] at erased
  have saved : ∑ _y ∈ S, b ≤ ∑ y ∈ S, charge y := by
    refine sum_le_sum fun y hy => ?_
    unfold charge reserveCharge
    rw [if_pos (low y hy)]
    exact le_max_right _ _
  rw [sum_const,nsmul_eq_mul] at saved
  have reserved := (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr many) hb).trans saved
  have total : ∑ y ∈ D ∪ S, charge y ≤ ∑ y ∈ liveSet G univ, charge y := by
    refine sum_le_sum_of_subset_of_nonneg (union_subset sub live) fun _ _ _ => ?_
    exact (le_max_left _ _).trans (le_max_left _ _)
  rw [sum_union dis] at total
  unfold reservePrice
  change ((k+1:ℕ):ℤ)*a + ((q-1:ℕ):ℤ)*b - (∑ y ∈ liveSet G univ, charge y) ≤ _
  omega

/-- At any prefix, one current live vertex outside the full deletion
set has at least d original bare neighbours outside the support. -/
theorem ReservedCut.survivor
    (test : ReservedCut G q k v U d)
    (sub : D ⊆ liveSet G univ) (len : D.card = k+1)
    (budget : ∑ y ∈ D, v y ≤ U)
    (survive : q-1 ≤ (liveSet G P \ D).card) :
    ∃ y ∈ liveSet G P \ D, d ≤ into (bare G) (univ \ liveSet G univ) y := by
  obtain ⟨a,b,hb,strict⟩ := test
  by_contra! low
  have live : liveSet G P \ D ⊆ liveSet G univ :=
    fun _ h => liveSet_subset (subset_univ P) (mem_sdiff.mp h).1
  have dis : Disjoint D (liveSet G P \ D) :=
    disjoint_left.mpr fun _ hy hm => (mem_sdiff.mp hm).2 hy
  exact (not_le_of_gt strict)
    ((reservePrice_le sub len live survive dis low hb).trans budget)

theorem ReservedCut.peak
    (test : ReservedCut G q k v U d)
    (sub : D ⊆ liveSet G univ) (len : D.card = k+1)
    (budget : ∑ y ∈ D, v y ≤ U)
    (survive : q-1 ≤ (liveSet G P \ D).card)
    (outside : univ \ liveSet G univ ⊆ P) :
    ∃ y ∈ liveSet G P, d ≤ into (bare G) P y := by
  obtain ⟨y,hy,high⟩ := test.survivor sub len budget survive
  exact ⟨y,(mem_sdiff.mp hy).1,high.trans (into_mono _ outside y)⟩

/-- Every nonterminal maximum must dominate this survivor's score. -/
theorem ReservedCut.score
    (test : ReservedCut G q k v U d)
    (sub : D ⊆ liveSet G univ) (len : D.card = k+1)
    (budget : ∑ y ∈ D, v y ≤ U)
    (survive : q-1 ≤ (liveSet G P \ D).card)
    (outside : univ \ liveSet G univ ⊆ P)
    (h4 : G.CliqueFree 4)
    (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) :
    adaptiveScore C G P x ≤ -(2*(d-(C:ℤ)+8)) := by
  obtain ⟨y,hy,high⟩ := test.peak sub len budget survive outside
  have w := live_weight_nonneg h4 hy
  have score := least y hy
  unfold adaptiveScore gapAt shortfall deficit extraAt at score ⊢
  omega

/-- Both terminal branches can use the peak obtained from this particular
deletion set. In the second branch eight units of extra energy are available. -/
theorem ReservedCut.last
    (test : ReservedCut G q k v U d)
    (sub : D ⊆ liveSet G univ) (len : D.card = k+1)
    (budget : ∑ y ∈ D, v y ≤ U)
    (survive : q-1 ≤ (liveSet G P \ D).card)
    (outside : univ \ liveSet G univ ⊆ P)
    (h4 : G.CliqueFree 4) (hx : Live G P x)
    (en : β ≤ energy G P) (rule : StopRule C β G P x) :
    16 + 4*min 6 d ≤ payAt G P x + 2*(energy G P-β) := by
  obtain ⟨y,hy,high⟩ := test.peak sub len budget survive outside
  have wy := live_weight_nonneg h4 hy
  have wx := live_weight_nonneg h4 (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
  have bx := into_nonneg (bare G) P x
  rcases rule with first | ⟨extra,second⟩
  · have pay := first y hy
    unfold payAt at pay ⊢
    omega
  · have score := second y hy
    unfold adaptiveScore gapAt shortfall deficit extraAt at score
    unfold payAt
    omega

#print axioms reservePrice_le
#print axioms ReservedCut.survivor
#print axioms ReservedCut.score
#print axioms ReservedCut.last
end
end Erdos151.Adaptive
