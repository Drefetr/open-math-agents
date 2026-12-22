import order67_lean.master.HighDrop

/-! The bare active neighbours of the deleted root form an independent
set. When at most six vertices are omitted, subtracting its missing
edges sharpens the drop given by the general neighbourhood estimate. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x : V}

def bareDrop (u v : Nat) : Int :=
  max (highDrop (u+v))
    (if u = 0 then 0 else if u = 1 then 8 else if u = 2 then 16 else if u = 3 then 24
     else if u = 4 then 30 else if u = 5 then 38 else if u = 6 then 48 else 100 : Int)

private theorem independent_cost {Q : Host} {A B : Set67}
    (sub : ∀ v, B v → A v) (ind : ∀ v w, B v → B w → ¬ Q.adj v w) :
    2 * edges (cut Q A) ≤ (count A : Int) * (count A - 1 : Int) -
      (count B : Int) * (count B - 1 : Int) := by
  rw [← Weighted27.Ramsey.mass_edges,← total_keep,← total_keep,← total_sub]
  apply Exterior41.total_le
  intro v
  by_cases b : B v
  · have bound : count B + into Q A v ≤ count A :=
      count_disjoint_le sub (fun _ h => h.1) (fun w bw h => ind v w b bw h.2)
    simp only [keep,if_pos b,if_pos (sub v b)]
    omega
  by_cases a : A v
  · have lt : into Q A v < count A :=
      count_lt (fun _ h => h.1) a (fun h => Q.loopless v h.2)
    simp only [keep,if_pos a,if_neg b]
    omega
  simp [keep,a,b]

private theorem bare_loss {Q H : Host} (k : K4Free Q) (eight : MinEight Q)
    (diamond : PathRank.LightDiamond Q) (top : count (PathRank.omitted Q H) ≤ 6)
    {B : Set67} (sub : ∀ v, B v → PathRank.omitted Q H v)
    (ind : ∀ v w, B v → B w → ¬ Q.adj v w)
    {a : Nat} (lo : count B + a ≤ count (PathRank.omitted Q H)) :
    bareDrop (count B) a ≤ PathRank.loss Q H := by
  apply max_le
  · exact high_loss k eight diamond (by omega) lo
  have bound := independent_cost sub ind
  have loss := PathRank.omitted_internal eight H
  unfold PathRank.omittedEdges at loss
  have test : (List.range 7).all (fun n => (List.range (n+1)).all (fun r =>
      decide ((if r = 0 then 0 else if r = 1 then 8 else if r = 2 then 16 else if r = 3 then 24
        else if r = 4 then 30 else if r = 5 then 38 else if r = 6 then 48 else 100 : Int) ≤
        8 * (n : Int) - n * (n - 1 : Int) + r * (r - 1 : Int)))) = true := by decide +kernel
  have scan := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp test (count (PathRank.omitted Q H)) (List.mem_range.mpr (by omega)))
    (count B) (List.mem_range.mpr (by omega)))
  exact Int.le_trans scan (by omega)

/-- Every original active neighbour of the root loses its membership,
whether the incident edge is bare or marked. -/
theorem bare_exterior_drop (k : K4Free G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (top : supportSize G ≤ 34)
    (bad : ¬ Colourable (inherited G (highExterior G x))) :
    energy G (highExterior G x) + bareDrop (Selection.r G x) (Selection.a G x) ≤
      exc (J G) ∧
    count (live G (highExterior G x)) + (Selection.r G x + Selection.a G x) ≤ supportSize G := by
  let P := highExterior G x
  let H := inherited G (live G P)
  have inc : ∀ v, live G P v → active G v := fun _ ⟨_,w,_,s⟩ =>
    WitnessCore.support_sub_active w s
  have sub : Sub H (J G) := fun i j h => ⟨h.1,inc i h.2.1,inc j h.2.2⟩
  have hs : support H = live G P := by
    funext v
    exact propext ⟨fun ⟨_,h⟩ => h.2.1,fun h =>
      WitnessCore.support_iff_degree_pos.mpr
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k h))⟩
  have same : cut (J G) (support H) = H := by
    rw [hs]
    exact Graph.ext (fun _ _ h => ⟨h.1.1,h.2⟩)
      (fun _ _ h => ⟨sub h,h.2⟩)
  have missed (v : V) (a : active G v) (edge : G.adj x v) :
      PathRank.omitted (J G) H v := by
    refine ⟨WitnessCore.support_iff_degree_pos.mpr
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) (minJ k v a)),?_⟩
    rw [hs]
    exact fun h => (WitnessCore.live_subset h).2.2 edge
  have lo : Selection.r G x + Selection.a G x ≤ count (PathRank.omitted (J G) H) :=
    count_disjoint_le (fun v h => missed v h.1 h.2.1) (fun v h => missed v h.1 h.2.1)
      (fun _ h m => h.2.2 m.2.2)
  have hi : count (PathRank.omitted (J G) H) ≤ 6 := by
    obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    have lower : 28 ≤ count (live G P) :=
      Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
    have size := PathRank.omitted_size sub
    rw [orderJ k,order,hs] at size
    omega
  have free : K4Free (J G) := k.mono ((cut_sub ..).trans (marked_sub G))
  have eight : MinEight (J G) := fun _ ⟨_,e⟩ => minJ k _ e.2.1
  let B : Set67 := fun v => active G v ∧ Bare G x v
  have incl : ∀ v, B v → PathRank.omitted (J G) H v := fun v h => missed v h.1 h.2.1
  have ind : ∀ v w, B v → B w → ¬ (J G).adj v w :=
    fun _ w h t e => h.2.2 ⟨w,G.symm t.2.1,G.symm e.1.1⟩
  have bound : bareDrop (Selection.r G x) (Selection.a G x) ≤ PathRank.loss (J G) H :=
    bare_loss free eight (high_diamond k tables) hi incl ind lo
  have exactDrop := PathRank.loss_exact sub
  rw [same] at exactDrop
  have size := PathRank.omitted_size sub
  rw [orderJ k,order,hs] at size
  change exc H + _ ≤ _ ∧ count (live G P) + _ ≤ _
  omega

/-- After the root deletion, each further live deletion pays at least
sixteen. The first one also pays the sixfold comparison of All31Simple
with the actual debt of the surviving live set. -/
theorem bare_finish {P : Set67} (k : K4Free G) (cap : Cap G) (fl : WitnessCore.OrderFloor G 28)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (top : supportSize G ≤ 34)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → P v) ∧
      count S + z = count P ∧ 1 ≤ z ∧ z + 28 ≤ count (live G P) + 1 ∧ 18 + 8*((z : Int)-1) ≤ energy G P ∧
      residual G S + 16*(z : Int) ≤ residual G P ∧
      6 * residual G S + 96*(z : Int) + 127 ≤ 6 * residual G P + liveDebt G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have lo := Int.le_trans (ex Q w) (energy_contains k w s)
  obtain ⟨v,hv,cost⟩ := ordinary_choice k cap bad (by omega)
  have pay : payAt G P v = 36 - 4 * slackAt G P v - 2 * extra G P v := by
    unfold payAt slackAt extra
    omega
  obtain ⟨q,l,_⟩ := slack_bounds k cap hv
  obtain ⟨p,c,h⟩ := pay_step k hv
  have first : 223 ≤ 6 * payAt G P v + liveDebt G P := by omega
  have step := size_step (WitnessCore.live_subset hv)
  by_cases done : Colourable (inherited G (erase P v))
  · exact ⟨1,_,done,fun _ h => h.1,step,by decide,by omega,by omega,by omega,by omega⟩
  have gain := energy_pay k (fun R r => Nat.le_trans (by decide : 27 ≤ 28) (fl R r)) (by omega) hv done
  unfold extra at q
  have dec := shrink hv
  obtain ⟨z,S,good,sub,card,_,len,budget,price,_⟩ := bare_finish k cap fl ex top done
  exact ⟨z+1,S,good,fun i hi => (sub i hi).1,by omega,by omega,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hv

/-- A single number of further deletions works for both the ordinary and
the sixfold comparison. The witness energy floor here is eighteen. -/
theorem bare_walk (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 34) (x : V) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → highExterior G x v) ∧
      count S + z + degree G x = 66 ∧
      (z = 0 ∨ (z + 28 + (Selection.r G x + Selection.a G x) ≤ supportSize G + 1 ∧
        bareDrop (Selection.r G x) (Selection.a G x) + 18 + 8*((z : Int)-1)
        ≤ exc (J G))) ∧
      residual G S + 16*(z : Int) ≤ residual G (highExterior G x) ∧
      6 * residual G S + 96*(z : Int) + (if z = 0 then 0 else 127) ≤
        6 * residual G (highExterior G x) + liveDebt G (highExterior G x) := by
  have size := high_exterior_size G x
  by_cases good : Colourable (inherited G (highExterior G x))
  · have := debt_energy k cap (highExterior G x)
    have := energy_nonneg k (highExterior G x)
    exact ⟨0,_,good,fun _ h => h,size,.inl rfl,by omega,by simp; omega⟩
  obtain ⟨drop,len⟩ := bare_exterior_drop k tables fl top good
  obtain ⟨z,S,c,sub,sz,p,t,b,u,v⟩ := bare_finish k cap fl ex top good
  exact ⟨z,S,c,sub,by omega,.inr (by omega),u,by rw [if_neg (show z ≠ 0 by omega)]; exact v⟩

/-- The independent comparison floor and the actual link of the chosen
root give the all-high price. Both bounds on the deletion count are
retained, since either one can determine the smaller set of prices. -/
theorem bare_price (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 34) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    (x : V) :
    ∃ j : Nat, (j = 0 ∨ (j + 28 + (Selection.r G x + Selection.a G x) ≤ supportSize G + 1 ∧
        bareDrop (Selection.r G x) (Selection.a G x) + 18 + 8*((j : Int)-1) ≤ exc (J G))) ∧
      4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G x-j) : Int) + 16*(j : Int) ≤
        Selection.width G - 2 * neighbours G (fun v => (degree G v : Int) + bareDegree G v) x +
          highLink G r x := by
  obtain ⟨j,S,good,sub,card,upper,paid,_⟩ := bare_walk k cap tables fl ex top x
  have lower := high_terminal cap sub good (fees _)
  have link := high_link L x
  have mass := high_width G x
  refine ⟨j,upper,?_⟩
  rw [show 66 - degree G x - j = count S by omega]
  omega

end Erdos151.Order67.Master
