import ForkPrices
import SharedTrial
import OuterCut

/-! Choose the two integer supports before pricing. Both support counts
    and the two extinction counts use the same trial. -/
namespace Erdos151.PriceCheck.Paired.Live.Fork
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Layers (actual pickRows off)
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}

def counts {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (v : Bool → Fin n → ℕ) : ℤ × ℤ :=
  (∑ y ∈ T.erase z ∩ activeSet G, fringe (cutRow G y) (degrees v y) (label G T z y),
   ∑ x ∈ univ \ T.erase z, high ((Trial.record G T z D v).e x))

def supports (m : ℤ × ℤ) : Support := ⟨decide (0 < m.1),decide (0 < m.2)⟩

theorem count_supports {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (v : Bool → Fin n → ℕ) :
    let m := counts G T z D v
    passes (supports m).fringe 1 m.1 ∧ passes (supports m).high 1 m.2 := by
  have one (a : ℤ) (pos : 0 ≤ a) : passes (decide (0 < a)) 1 a := by
    simp only [passes,decide_eq_true_eq]
    split <;> omega
  exact ⟨one _ (sum_nonneg fun _ _ => by unfold fringe; split <;> omega),
    one _ (sum_nonneg fun _ _ => by unfold high; split <;> omega)⟩

private theorem pick_off (w ext : Bool) (x d l) : pick w ext x d l = true → l.onSet = 0 := by
  intro h
  rcases Bool.or_eq_true_iff.mp h with a|b
  · exact off w _ _ _ a
  · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp b).2).1

set_option maxHeartbeats 1800000 in
theorem fork_record (test : Test)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    let b := actual G T z D v
    let f := supports (counts G T z D v)
    target b f test ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain f test (cutRow G y) (degrees v y) (label G T z y)) +
      (share test:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflow f test (t.e x) := by
  intro v t b f
  let R := univ \ T.erase z
  have same (w) : b.count w = layerCount G (Layers.chosen G T z v w) R D := by cases w <;> rfl
  have ok := count_supports G T z D v
  cases test with
  | survivor =>
    simp only [target,gain,share,overflow,← mul_sum,Nat.cast_zero,zero_mul,add_zero,sum_const_zero]
    have h := pays ok.1
    rw [one_mul] at h
    exact h
  | deletion =>
    simp only [target,gain,share,overflow,← mul_sum,Nat.cast_zero,zero_mul,zero_add,sum_const_zero]
    have h := pays ok.2
    rw [one_mul] at h
    exact h
  | outside w ext =>
    obtain ⟨u,_,excess,loss,box⟩ := Nine.selected_rows (M:=M) (pick w ext) (pick_off w ext) s good
    have charge := (outer_bounds h4 u s 0).1
    let W := (T.erase z ∩ activeSet G).filter fun y =>
      pick w ext (cutRow G y) (degrees v y) (label G T z y)
    have sub : Layers.chosen G T z v w ⊆ W := by
      intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨a,Bool.or_eq_true_iff.mpr (.inl b)⟩
    have le : (b.count w:ℤ) ≤ layerCount G W R D := by
      rw [same]
      exact Int.ofNat_le.mpr (layerCount_mono sub)
    dsimp only [v,R,W] at le excess loss box ⊢
    simp only [target,gain,share,Nat.cast_zero,overflow,sum_add_distrib,zero_mul,add_zero,
      sum_const_zero,excess,loss]
    linear_combination charge + box + 8*le
  | delayed w m =>
    obtain ⟨u,_,excess,loss,box⟩ := Nine.selected_rows (M:=M) (pickRows w) (off w) s good
    have charge := (outer_bounds h4 u s m).2
    have slack : t.seven.slack2 = _ := Trial.slack_record s good
    have e (x) : t.e x = extraAt G (D x) x := rfl
    dsimp only [v,R,Layers.chosen] at same excess loss box ⊢
    simp only [target,gain,share,Nat.cast_one,overflow,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,slack,e,excess,loss,same]
    linear_combination charge + box

theorem funding (cs : List Fee) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    let f := supports (counts G T z D v)
    targets (actual G T z D v) f cs ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        bonuses f cs (cutRow G y) (degrees v y) (label G T z y)) +
      (reserve cs:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflows f cs (t.e x) := by
  induction cs with
  | nil => simp [targets,bonuses,reserve,overflows]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (fork_record (M:=M) c.test s h4 good)
      (Int.natCast_nonneg c.rate)
    simp only [targets,bonuses,reserve,overflows,List.map_cons,List.sum_cons,Nat.cast_add,
      Nat.cast_mul,sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

#print axioms count_supports
#print axioms fork_record
#print axioms funding
end
end Erdos151.PriceCheck.Paired.Live.Fork
