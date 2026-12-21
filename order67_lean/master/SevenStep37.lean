import order67_lean.master.SevenDrop
import order67_lean.master.SevenFront37

/-! A non-colourable live restriction retains at least 28 vertices.
In a support of order n ≤ 30 this leaves at most n - 27 further
deletions, less the neighbours of the selected root already lost. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
variable {G : Host}

private theorem seven_floor37_le {n top d u v j : Nat} (sz : n ≤ 30)
    (h : j = 0 ∨ (j + 28 + (u + v) ≤ n + 1 ∧
      sevenDrop u v + 18 + 8*((j : Int)-1) ≤ top)) :
    sevenFloor37 n top d u v ≤ sevenValue d j := by
  let step := fun (x : Nat) (s : Int) =>
    if x + u + v + 27 ≤ n ∧ sevenDrop u v + 18 + 8*((x : Int)-1) ≤ top then
      min (sevenValue d x) s else s
  have bound (l : List Nat) (a : j = 0 ∨ j ∈ l) :
      l.foldr step (sevenValue d 0) ≤ sevenValue d j := by
    induction l with
    | nil =>
      simp only [List.not_mem_nil,or_false] at a
      simp [a]
    | cons x xs ih =>
      rw [List.foldr_cons]
      dsimp only [step]
      split
      · by_cases eq : j = x
        · subst x
          exact min_le_left ..
        refine Int.le_trans (min_le_right ..) (ih ?_)
        simp only [List.mem_cons] at a
        exact a.imp_right (fun b => b.resolve_left eq)
      · apply ih
        rcases a with a|a
        · exact .inl a
        rcases List.mem_cons.mp a with rfl|a
        · omega
        exact .inr a
  apply bound [1,2,3]
  have nonneg : 0 ≤ sevenDrop u v := Int.le_trans (by omega : (0 : Int) ≤ 8*(u : Int)) (le_max_right ..)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

open private seven_choice from order67_lean.master.SevenDrop

theorem seven_walk37 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 22 ≤ exc Q)
    (top : supportSize G ≤ 30) (small : exc (J G) ≤ 28) (x : V) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → highExterior G x v) ∧
      count S + z + degree G x = 66 ∧
      (z = 0 ∨ (z + 28 + (Selection.r G x + Selection.a G x) ≤ 28 + 1 ∧
        sevenDrop (Selection.r G x) (Selection.a G x) + 18 + 8*((z : Int)-1)
        ≤ exc (J G))) ∧
      residual G S + 16*(z : Int) ≤ residual G (highExterior G x) ∧
      7 * residual G S + 112*(z : Int) + (if z = 0 then 0 else 149) ≤
        7 * residual G (highExterior G x) + liveDebt G (highExterior G x) := by
  have size := high_exterior_size G x
  by_cases good : Colourable (inherited G (highExterior G x))
  · have := debt_energy k cap (highExterior G x)
    have := energy_nonneg k (highExterior G x)
    exact ⟨0,_,good,fun _ h => h,size,.inl rfl,by omega,by simp; omega⟩
  obtain ⟨drop,_⟩ := seven_exterior_drop k tables fl (by omega) good
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp good
  have sz := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have lo := Int.le_trans (ex Q w) (energy_contains k w s)
  have nr : Selection.r G x + Selection.a G x = 0 := by
    have := le_max_left (highDrop (Selection.r G x + Selection.a G x))
      (8 * (Selection.r G x : Int))
    unfold sevenDrop at drop
    unfold highDrop at this drop
    split_ifs at this drop <;> omega
  obtain ⟨v,hv,cost⟩ := seven_choice k cap good (by omega)
  have pay : payAt G (highExterior G x) v = 36 - 4 * slackAt G (highExterior G x) v - 2 * extra G (highExterior G x) v := by
    unfold payAt slackAt extra
    omega
  obtain ⟨q,l,_⟩ := slack_bounds k cap hv
  obtain ⟨p,c,h⟩ := pay_step k hv
  have step := size_step (WitnessCore.live_subset hv)
  have done : Colourable (inherited G (erase (highExterior G x) v)) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨R,r,u⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    have low := Int.le_trans (ex R r) (energy_contains k r u)
    have gain := energy_pay k (fun T t => Nat.le_trans (by decide : 27 ≤ 28) (fl T t))
      (by omega) hv bad
    have : 0 ≤ sevenDrop (Selection.r G x) (Selection.a G x) :=
      Int.le_trans (by omega : (0 : Int) ≤ 8*(Selection.r G x : Int)) (le_max_right ..)
    unfold extra at q
    omega
  refine ⟨1,_,done,fun i hi => hi.1,by omega,.inr (by omega),by omega,?_⟩
  rw [if_neg (by decide : ¬ (1 : Nat) = 0)]
  omega

theorem seven_price37 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {n : Nat} (top : supportSize G ≤ n ∨ (n = 28 ∧ supportSize G ≤ 30 ∧
      exc (J G) ≤ 28 ∧ ∀ Q, Witness G Q → 22 ≤ exc Q)) (sz : n ≤ 30) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    (t : Nat) (hi : exc (J G) ≤ t) (dh : debt G ≤ 57) (x : V) :
    sevenFloor37 n t (degree G x) (Selection.r G x) (Selection.a G x) ≤
      7 * (Selection.width G - 2 * neighbours G (fun v => (degree G v : Int) + Reduction.bareDegree G v) x +
        highLink G r x) + neighbours G (fun v => (Selection.r G v : Int)) x := by
  have walk : ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧
      (∀ v, S v → highExterior G x v) ∧ count S + z + degree G x = 66 ∧
      (z = 0 ∨ (z + 28 + (Selection.r G x + Selection.a G x) ≤ n + 1 ∧
        sevenDrop (Selection.r G x) (Selection.a G x) + 18 + 8*((z : Int)-1) ≤ exc (J G))) ∧
      residual G S + 16*(z : Int) ≤ residual G (highExterior G x) ∧
      7 * residual G S + 112*(z : Int) + (if z = 0 then 0 else 149) ≤
        7 * residual G (highExterior G x) + liveDebt G (highExterior G x) := by
    rcases top with small | ⟨rfl,h,e,b⟩
    · obtain ⟨j,S,good,sub,card,upper,paid,bonus⟩ := seven_walk k cap tables fl ex (by omega) x
      exact ⟨j,S,good,sub,card,by omega,paid,bonus⟩
    exact seven_walk37 k cap tables fl b h e x
  obtain ⟨j,S,good,sub,card,upper,paid,bonus⟩ := walk
  have lower := high_terminal cap sub good (fees _)
  have link := high_link L x
  have mass := high_width G x
  refine Int.le_trans (seven_floor37_le (j := j) sz (by omega)) ?_
  unfold sevenValue minimum12
  rw [show 66 - degree G x - j = count S by omega]
  have debtBound := seven_debt k cap x
  have pos : 0 ≤ neighbours G (fun v => (Selection.r G v : Int)) x := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    unfold keep
    split
    · exact Int.natCast_nonneg _
    exact Int.le_refl _
  split <;> split at bonus <;> omega

end Erdos151.Order67.Master
