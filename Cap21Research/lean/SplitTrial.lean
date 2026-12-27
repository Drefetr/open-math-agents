import LayerCount
import SplitPrices

/-! Fix the set of degree-eight nonlive survivors and its layer count
    before choosing any threshold, rate or terminal price. -/
namespace Erdos151.PriceCheck.Paired.Live.Split
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}

def lights {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n) :=
  (T.erase z ∩ activeSet G).filter fun y => Components.light (cutRow G y) (label G T z y)

def layers {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) := layerCount G (lights G T z) (univ \ T.erase z) D

theorem same_set {U : Finset (Fin M.n)} (u : Eligible G T z U)
    (size : (lights G T z).card = U.card) : U = lights G T z := by
  refine eq_of_subset_of_card_le ?_ size.le
  intro i hi
  have off : i ∉ liveSet G T := disjoint_left.mp u.off hi
  have eight := u.eight i hi
  rw [into_card] at eight
  refine mem_filter.mpr ⟨u.sub hi,?_,?_⟩
  · exact_mod_cast eight
  · simp [label,off]

set_option maxHeartbeats 1400000 in
theorem split_record {b : Branch} (sideOK : applies b (layers G T z D)) (r : ℕ)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    target b r ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain b (cutRow G y) (degrees v y) (label G T z y)) + t.seven.slack2 +
      ∑ x ∈ univ \ T.erase z, overflow b r (t.e x) := by
  intro v t
  obtain ⟨U,u,size,loss,outside⟩ := Components.component_rows (M:=M) s good
  have eq : U = lights G T z := same_set u (by
    simp only [Components.units,sum_boole] at size
    exact_mod_cast size)
  unfold layers at sideOK
  rw [← eq] at sideOK
  obtain ⟨lo,hi⟩ := light_contracts h4 u s
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have e (x) : t.e x = extraAt G (D x) x := rfl
  dsimp only [v] at loss outside ⊢
  cases b with
  | few =>
    have limit := lo sideOK r
    simp only [gain,target,overflow,← mul_sum,slack,e,loss]
    linarith only [limit]
  | many =>
    have limit := hi sideOK
    simp only [gain,target,overflow,← mul_sum,slack,e]
    linarith only [limit,outside]

theorem funding {b : Branch} (sideOK : applies b (layers G T z D)) (cs : List Fee)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    targets b cs ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        bonuses b cs (cutRow G y) (degrees v y) (label G T z y)) +
      (reserve cs:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflows b cs (t.e x) := by
  induction cs with
  | nil => simp [targets,bonuses,reserve,overflows]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (split_record (M:=M) sideOK c.threshold s h4 good)
      (Int.natCast_nonneg c.rate)
    simp only [targets,bonuses,reserve,overflows,List.map_cons,List.sum_cons,Nat.cast_add,
      sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

#print axioms same_set
#print axioms split_record
#print axioms funding
end
end Erdos151.PriceCheck.Paired.Live.Split
