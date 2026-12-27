import SharedLayers
import SharedPrices
import LayerSize

/-! Price all terms on the same attached rows. -/
namespace Erdos151.PriceCheck.Paired.Live.Shared
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}

open Layers (actual chosen pickRows off size_record Branch)

theorem intermediate {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
    {T U W V : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}
    (h4 : G.CliqueFree 4) (s : Series C q β G T z D univ k p)
    (v : Survivors G T z V) (a : U ⊆ W) (b : W ⊆ V)
    (equal : layerCount G U (univ \ T.erase z) D = layerCount G V (univ \ T.erase z) D) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let L : ℤ := layerCount G U R D
    let F := cutMass H W R
    let B := cutMass H W ((T.erase z ∩ activeSet G) \ W)
    let S := initialExcess G W
    let δ := ∑ x ∈ R, missed G (D x) x
    let P (t : ℤ) := ∑ x ∈ R, max 0 (extraAt G (D x) x-t)
    let O (m : ℕ) := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-m)
    projected L F B S δ (P 11) O ∧
      ∀ m : ℕ, F ≤ ((m:ℤ)-8)*L + O m + B + S + P 8 + 2*δ := by
  intro H R L F B S δ P O
  have w : Survivors G T z W := ⟨b.trans v.sub,v.off.mono_left b⟩
  have eq : layerCount G W R D = layerCount G U R D :=
    (congrArg Finset.card (shared_triggers a b equal)).trans equal.symm
  unfold L
  rw [← eq]
  refine ⟨⟨?_,fun m => ?_⟩,fun m => trigger_contract h4 w s m⟩
  · obtain ⟨nn,_,hi,_⟩ := count_contracts h4 w s 0
    linear_combination hi + nn
  · obtain ⟨_,le,hi,lo⟩ := count_contracts h4 w s m
    exact ⟨by linear_combination le + lo,by linear_combination hi + lo⟩

private theorem middle_off (x d l) : middle x d l = true → l.onSet = 0 := by
  intro h
  rcases Bool.or_eq_true_iff.mp h with a|b
  · exact off false _ _ _ a
  · exact off true _ _ _ (Bool.and_eq_true_iff.mp b).1

set_option maxHeartbeats 1800000 in
theorem shared_record (test : Test)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    let b := actual G T z D v
    target b test ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain b test (cutRow G y) (degrees v y) (label G T z y)) +
      (share test:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflow test (t.e x) := by
  intro v t b
  let R := univ \ T.erase z
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have e (x) : t.e x = extraAt G (D x) x := rfl
  have size := size_record (M:=M) s good
  simp only [Layers.sizes,mul_one] at size
  cases test with
  | trigger wide m =>
    have same : b.count wide = layerCount G (Layers.chosen G T z v wide) R D := by cases wide <;> rfl
    obtain ⟨u,_,excess,loss,box⟩ := Nine.selected_rows (M:=M) (pickRows wide) (off wide) s good
    have charge := trigger_contract h4 u s m
    dsimp only [v,R,Layers.chosen] at same excess loss box ⊢
    simp only [target,same,gain,Layers.gain,share,Nat.cast_ofNat,overflow,sum_add_distrib,
      sum_sub_distrib,← mul_sum,slack,e,excess,loss]
    linear_combination 2*charge + 2*box
  | crossing =>
    obtain ⟨u,_,excess,_,box⟩ := Nine.selected_rows (M:=M) middle middle_off s good
    obtain ⟨pos,_,hi,_⟩ := count_contracts h4 u s 0
    let W := (T.erase z ∩ activeSet G).filter fun y =>
      middle (cutRow G y) (degrees v y) (label G T z y)
    have sub : Layers.chosen G T z v false ⊆ W := by
      intro i h
      obtain ⟨hi,hf⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi,Bool.or_eq_true_iff.mpr (.inl hf)⟩
    have le : (b.light:ℤ) ≤ layerCount G W R D :=
      Int.ofNat_le.mpr (layerCount_mono sub)
    dsimp only [v,R,W] at le excess box ⊢
    simp only [target,gain,share,Nat.cast_one,overflow,sum_add_distrib,← mul_sum,slack,e,excess]
    linear_combination 2*hi + 2*pos + 2*box + 10*le
  | mass wide =>
    simp only [target,gain,share,overflow,Nat.cast_zero,zero_mul,add_zero,sum_const_zero]
    cases wide
    · exact size.1
    · exact size.2.1
  | empty wide =>
    by_cases z0 : b.count wide = 0
    · simp only [target,gain,z0,ite_true,share,overflow,Nat.cast_zero,zero_mul,add_zero,
        sum_const_zero,sum_neg_distrib]
      have h : (∑ y ∈ T.erase z ∩ activeSet G,
          Nine.selectedSize (pickRows wide) (cutRow G y) (degrees v y) (label G T z y)) = 0 := by
        cases wide
        · exact size.2.2.1.mp z0
        · exact size.2.2.2.1.mp z0
      rw [h,neg_zero]
    · simp [target,gain,z0,share,overflow]
  | difference =>
    simp only [target,gain,share,overflow,Nat.cast_zero,zero_mul,add_zero,sum_const_zero,sum_sub_distrib]
    linear_combination size.2.2.2.2

theorem funding (cs : List Fee) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    targets (actual G T z D v) cs ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        bonuses (actual G T z D v) cs (cutRow G y) (degrees v y) (label G T z y)) +
      (reserve cs:ℤ)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflows cs (t.e x) := by
  induction cs with
  | nil => simp [targets,bonuses,reserve,overflows]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (shared_record (M:=M) c.test s h4 good)
      (Int.natCast_nonneg c.rate)
    simp only [targets,bonuses,reserve,overflows,List.map_cons,List.sum_cons,Nat.cast_add,
      Nat.cast_mul,sum_add_distrib,← mul_sum] at ih ⊢
    linear_combination ih + step

#print axioms intermediate
#print axioms shared_record
#print axioms funding
end
end Erdos151.PriceCheck.Paired.Live.Shared
