import ComponentBound
import LiveTrial

/-! The row already contains the initial degree, and the attached
    degree pair and loss recover g. No component identifier is priced. -/
namespace Erdos151.PriceCheck.Paired.Live.Components
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

def light (x : CutRow) (l : Label) : Prop := x.q = 8 ∧ l.onSet = 0

instance (x : CutRow) (l : Label) : Decidable (light x l) := by unfold light; infer_instance

def lost (x : CutRow) (d : ℤ) (l : Label) : ℤ :=
  if light x l then 8 - marked x d l.loss else 0

def boundary (x : CutRow) (d : ℤ) (l : Label) : ℤ :=
  if light x l then 0 else marked x d l.loss + l.link - 8*l.onSet - l.extra

def units (x : CutRow) (_ : ℤ) (l : Label) : ℤ := if light x l then 1 else 0

abbrev Threshold := Fin 20

def coeff (r : Threshold) := r.val*(19-r.val)

def overflow (r : Threshold) (e : ℤ) : ℤ := max 0 (8+e-r.val)

def gain (r : Threshold) (x : CutRow) (d : ℤ) (l : Label) :=
  (r.val:ℤ)*units x d l + (coeff r:ℤ)*boundary x d l - 19*lost x d l

noncomputable section
variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}

theorem boundary_row {n : ℕ} {H : SimpleGraph (Fin n)} {P U : Finset (Fin n)}
    {x y : Fin n} (hz : PaidDeletion.Live H P x) (u : Survivors H P x U) :
    let S := P.erase x ∩ activeSet H
    let l := label H P x y
    into (markedGraph H) U y ≤ into (markedGraph H) S y + l.link - 8*l.onSet - l.extra := by
  intro S l
  by_cases live : y ∈ liveSet H P
  · let V := (liveSet H P).erase x
    have sub : V ⊆ S \ U := by
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have on := mem_inter.mp (live_in_active mem)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨ne,on.1⟩,on.2⟩,
        disjoint_right.mp u.off mem⟩
    have add : into (markedGraph H) (S \ U) y + into (markedGraph H) U y =
        into (markedGraph H) S y := sum_sdiff u.sub
    have last : into (markedGraph H) V y + incidence (markedGraph H) y x =
        into (markedGraph H) (liveSet H P) y :=
      sum_erase_add _ _ (mem_filter.mpr ⟨hz.mem,hz⟩)
    have sym : incidence (markedGraph H) x y = incidence (markedGraph H) y x := by
      simp only [incidence,(markedGraph H).adj_comm (u:=x) (v:=y)]
    have := into_mono (markedGraph H) sub y
    simp only [l,label,if_pos live,sym,extraAt]
    omega
  · simpa only [l,label,if_neg live,mul_zero,add_zero,sub_zero] using
      into_mono (markedGraph H) u.sub y

set_option maxHeartbeats 1400000 in
theorem component_rows (s : Series M.C M.q M.beta G T z D univ k p)
    {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let S := T.erase z ∩ activeSet G
    let l y := label G T z y
    let R := univ \ T.erase z
    ∃ U, Eligible G T z U ∧
      (∑ y ∈ S, units (cutRow G y) (degrees v y) (l y)) = (U.card:ℤ) ∧
      (∑ y ∈ S, lost (cutRow G y) (degrees v y) (l y)) = cutMass (markedGraph G) U R ∧
      cutMass (markedGraph G) U (S \ U) ≤
        ∑ y ∈ S, boundary (cutRow G y) (degrees v y) (l y) := by
  intro v S l R
  let H := markedGraph G
  let U := S.filter fun y => light (cutRow G y) (l y)
  have eight (y) (hy : y ∈ U) : into H (activeSet G) y = 8 := by
    have eq := (mem_filter.mp hy).2.1
    rw [into_card]
    exact_mod_cast eq
  have u : Eligible G T z U := by
    refine ⟨filter_subset _ _,eight,disjoint_left.mpr ?_⟩
    intro y hy live
    have off := (mem_filter.mp hy).2.2
    simp [l,label,live] at off
  have real (y) (hy : y ∈ S) :
      marked (cutRow G y) (degrees v y) (l y).loss = into H S y :=
    (remaining (M:=M) s good y hy).1
  have count : (∑ y ∈ S, units (cutRow G y) (degrees v y) (l y)) = (U.card:ℤ) := by
    simp only [units,sum_boole,U]
  have diff : activeSet G \ S = R := by
    ext i
    simp only [S,R,mem_sdiff,mem_univ,true_and,mem_inter]
    have := s.inactiveRemain (x:=i)
    simp only [mem_compl] at this
    tauto
  have loss : (∑ y ∈ S, lost (cutRow G y) (degrees v y) (l y)) = cutMass H U R := by
    simp only [lost,← sum_filter]
    apply sum_congr rfl
    intro y hy
    have split : into H (activeSet G \ S) y + into H S y = into H (activeSet G) y :=
      sum_sdiff inter_subset_right
    rw [diff,eight y hy] at split
    rw [real y (u.sub hy)]
    omega
  have outside : cutMass H U (S \ U) ≤
      ∑ y ∈ S, boundary (cutRow G y) (degrees v y) (l y) := by
    rw [Order27.cross_comm,← sum_sdiff u.sub]
    have zero : (∑ y ∈ U, boundary (cutRow G y) (degrees v y) (l y)) = 0 :=
      sum_eq_zero fun y hy => if_pos (mem_filter.mp hy).2
    rw [zero,add_zero]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨ys,off⟩ := mem_sdiff.mp hy
    rw [boundary,if_neg (fun h => off (mem_filter.mpr ⟨ys,h⟩)),real y ys]
    exact boundary_row s.last.2.1 u.survivors
  exact ⟨U,u,count,loss,outside⟩

set_option maxHeartbeats 1400000 in
theorem component_record (r : Threshold) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ 2*(∑ y ∈ T.erase z ∩ activeSet G, gain r (cutRow G y) (degrees v y) (label G T z y)) +
      (19+(coeff r:ℤ))*t.seven.slack2 + 38*(∑ x ∈ univ \ T.erase z, overflow r (t.e x)) := by
  intro v t
  obtain ⟨U,u,count,loss,outside⟩ := component_rows (M:=M) s good
  have floor : OrderFloor G (19+1) := fun _ w => (intrinsic20 h4 w).1
  have bound := component_bound (M:=(r.val:ℤ)) h4 floor (by omega) (by omega) u s
  dsimp only at bound
  norm_num only at bound
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have overflow_eq (x) : overflow r (t.e x) = max 0 (8+extraAt G (D x) x-r.val) := rfl
  have cf : (coeff r:ℤ) = (r.val:ℤ)*(19-r.val) := by
    simp [coeff,Nat.cast_sub (show r.val ≤ 19 by omega)]
  have box := mul_le_mul_of_nonneg_left outside (Int.natCast_nonneg (coeff r))
  dsimp only [v] at count loss outside ⊢
  simp only [gain,sum_sub_distrib,sum_add_distrib,← mul_sum,count,loss,slack,overflow_eq]
  rw [cf] at box ⊢
  linarith only [bound,box]

#print axioms boundary_row
#print axioms component_rows
#print axioms component_record
end
end Erdos151.PriceCheck.Paired.Live.Components
