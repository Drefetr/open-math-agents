import SeriesPrice
import LayerPrices

/-! Fix the two sets on one record. The inclusion and the individual
    ledgers hold before any prices, tests or thresholds are chosen. -/
namespace Erdos151.PriceCheck.Paired.Live.Layers
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}

def chosen {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (v : Bool → Fin n → ℕ) (wide : Bool) :=
  (T.erase z ∩ activeSet G).filter fun y =>
    pickRows wide (cutRow G y) (degrees v y) (label G T z y)

def actual {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (v : Bool → Fin n → ℕ) : Branch :=
  let L := fun wide => layerCount G (chosen G T z v wide) (univ \ T.erase z) D
  ⟨L false,L true⟩

theorem nested (s : Series M.C M.q M.beta G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    chosen G T z v false ⊆ chosen G T z v true := by
  intro v y hy
  obtain ⟨inside,light⟩ := mem_filter.mp hy
  have h : Components.light (cutRow G y) (label G T z y) := of_decide_eq_true light
  have le := into_mono (markedGraph G) (show T.erase z ∩ activeSet G ⊆ activeSet G
    from inter_subset_right) y
  have g := (remaining (M:=M) s good y inside).1
  have q : into (markedGraph G) (activeSet G) y = 8 := by
    rw [into_card]
    exact_mod_cast h.1
  refine mem_filter.mpr ⟨inside,Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2,?_⟩⟩
  exact decide_eq_true (g.trans_le (le.trans_eq q))

theorem coupled (s : Series M.C M.q M.beta G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (actual G T z D (fun i => graphDegree (side (untrimmed good) i))).valid k := by
  have sub := nested (M:=M) s good
  have len := s.length
  have cut := card_erase_add_one s.last.2.1.mem
  have erased : (univ \ T.erase z).card = k+1 := by
    rw [card_sdiff_of_subset (subset_univ T)] at len
    rw [card_sdiff_of_subset (subset_univ _)]
    have := card_le_card (subset_univ T)
    omega
  refine ⟨layerCount_mono sub,?_⟩
  rw [← erased]
  exact card_filter_le _ _

theorem off (wide : Bool) (x d l) : pickRows wide x d l = true → l.onSet = 0 := by
  cases wide
  · intro h
    exact (show Components.light x l from of_decide_eq_true h).2
  · intro h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/- Realise all three tests with one count per selector. -/
set_option maxHeartbeats 1800000 in
theorem layer_record (wide : Bool) (test : Test)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    target (actual G T z D v) wide test ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain wide test (cutRow G y) (degrees v y) (label G T z y)) +
      (share test:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflow test (t.e x) := by
  intro v t
  let U := chosen G T z v wide
  let R := univ \ T.erase z
  have same : (actual G T z D v).count wide = layerCount G U R D := by cases wide <;> rfl
  obtain ⟨u,_,excess,loss,box⟩ := Nine.selected_rows (M:=M) (pickRows wide) (off wide) s good
  have cost := fun (m : ℕ) => count_contracts h4 u s (m:ℤ)
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have e (x) : t.e x = extraAt G (D x) x := rfl
  dsimp only [v,U,R,chosen] at same excess loss box ⊢
  cases test with
  | crossing =>
    obtain ⟨pos,_,hi,_⟩ := cost 0
    simp only [target,coeff,same,gain,share,Nat.cast_one,overflow,sum_add_distrib,← mul_sum,slack,e,excess]
    linear_combination 2*hi + 2*pos + 2*box
  | contacts m =>
    obtain ⟨_,le,_,lo⟩ := cost m
    simp only [target,coeff,same,gain,share,Nat.cast_one,overflow,sum_sub_distrib,← mul_sum,slack,e,excess,loss]
    linear_combination 2*lo + 2*le
  | combined m =>
    obtain ⟨_,_,hi,lo⟩ := cost m
    simp only [target,coeff,same,gain,share,Nat.cast_ofNat,overflow,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,slack,e,excess,loss]
    linear_combination 2*hi + 2*lo + 2*box

theorem funding (cs : List Fee) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    targets (actual G T z D v) cs ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        bonuses cs (cutRow G y) (degrees v y) (label G T z y)) +
      (reserve cs:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflows cs (t.e x) := by
  induction cs with
  | nil => simp [targets,bonuses,reserve,overflows]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (layer_record (M:=M) c.wide c.test s h4 good)
      (Int.natCast_nonneg c.rate)
    simp only [targets,bonuses,reserve,overflows,List.map_cons,List.sum_cons,Nat.cast_add,
      Nat.cast_mul,sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

#print axioms nested
#print axioms coupled
#print axioms off
#print axioms layer_record
#print axioms funding
end
end Erdos151.PriceCheck.Paired.Live.Layers
