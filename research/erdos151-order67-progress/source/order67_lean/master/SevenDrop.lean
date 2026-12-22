import order67_lean.master.SevenCheck

/-! With a floor of 28 in a support of order at most 33, at most
five vertices leave before colouring. For the first subsequent live
deletion, retain the exact factor seven in the averaging argument. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
open private independent_cost from order67_lean.master.BareDrop
variable {G : Host} {P : Set67} {x : V}

private theorem seven_loss {Q H : Host} (k : K4Free Q) (eight : MinEight Q)
    (diamond : PathRank.LightDiamond Q) (top : count (PathRank.omitted Q H) ≤ 5)
    {B : Set67} (sub : ∀ v, B v → PathRank.omitted Q H v)
    (ind : ∀ v w, B v → B w → ¬ Q.adj v w)
    {a : Nat} (lo : count B + a ≤ count (PathRank.omitted Q H)) :
    sevenDrop (count B) a ≤ PathRank.loss Q H := by
  apply max_le
  · exact high_loss k eight diamond (by omega) lo
  have bound := independent_cost sub ind
  have loss := PathRank.omitted_internal eight H
  unfold PathRank.omittedEdges at loss
  have test : (List.range 6).all (fun n => (List.range (n+1)).all (fun r =>
      decide (8 * (r : Int) ≤
        8 * (n : Int) - n * (n - 1 : Int) + r * (r - 1 : Int)))) = true := by decide +kernel
  have scan := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp test (count (PathRank.omitted Q H)) (List.mem_range.mpr (by omega)))
    (count B) (List.mem_range.mpr (by omega)))
  exact Int.le_trans scan (by omega)

/-- Every original active neighbour of the root loses its membership,
whether the incident edge is bare or marked. -/
theorem seven_exterior_drop (k : K4Free G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (top : supportSize G ≤ 33)
    (bad : ¬ Colourable (inherited G (highExterior G x))) :
    energy G (highExterior G x) + sevenDrop (Selection.r G x) (Selection.a G x) ≤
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
  have hi : count (PathRank.omitted (J G) H) ≤ 5 := by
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
  have bound : sevenDrop (Selection.r G x) (Selection.a G x) ≤ PathRank.loss (J G) H :=
    seven_loss free eight (high_diamond k tables) hi incl ind lo
  have exactDrop := PathRank.loss_exact sub
  rw [same] at exactDrop
  have size := PathRank.omitted_size sub
  rw [orderJ k,order,hs] at size
  change exc H + _ ≤ _ ∧ count (live G P) + _ ≤ _
  omega

private theorem seven_choice (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (inherited G P)) (sz : 28 ≤ count (live G P)) :
    ∃ x, live G P x ∧ 28 * (2 * slackAt G P x + extra G P x) ≤
      2 * liveDebt G P - energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  let cost := fun y => 2 * slackAt G P y + extra G P y
  have nonneg {y} (h : live G P y) : 0 ≤ cost y := by
    obtain ⟨_,_,_⟩ := slack_bounds k cap h
    unfold cost
    omega
  obtain ⟨x,hx,least⟩ := minimise (fun y => (cost y).toNat) (live G P)
    v (WitnessCore.supported_live w s v hv)
  have avg : (count (live G P) : Int) * cost x ≤
      2 * liveDebt G P - energy G P := by
    rw [← total_keep,liveDebt,energy_live k,← total_mul,← total_sub]
    apply Exterior41.total_le
    intro y
    by_cases hy : live G P y
    · simp only [keep,if_pos hy]
      have cmp : cost x ≤ cost y := by
        have := least y hy
        have := nonneg hy
        omega
      refine Int.le_trans cmp ?_
      unfold cost slackAt extra
      omega
    simp [keep,hy]
  exact ⟨x,hx,Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show (28 : Int) ≤ (count (live G P) : Int) by omega) (nonneg hx)) avg⟩

theorem seven_finish {P : Set67} (k : K4Free G) (cap : Cap G) (fl : WitnessCore.OrderFloor G 28)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (top : supportSize G ≤ 33)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → P v) ∧
      count S + z = count P ∧ 1 ≤ z ∧ z + 28 ≤ count (live G P) + 1 ∧ 18 + 8*((z : Int)-1) ≤ energy G P ∧
      residual G S + 16*(z : Int) ≤ residual G P ∧
      7 * residual G S + 112*(z : Int) + 149 ≤ 7 * residual G P + liveDebt G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have lo := Int.le_trans (ex Q w) (energy_contains k w s)
  obtain ⟨v,hv,cost⟩ := seven_choice k cap bad (by omega)
  have pay : payAt G P v = 36 - 4 * slackAt G P v - 2 * extra G P v := by
    unfold payAt slackAt extra
    omega
  obtain ⟨q,l,_⟩ := slack_bounds k cap hv
  obtain ⟨p,c,h⟩ := pay_step k hv
  have first : 261 ≤ 7 * payAt G P v + liveDebt G P := by omega
  have step := size_step (WitnessCore.live_subset hv)
  by_cases done : Colourable (inherited G (erase P v))
  · exact ⟨1,_,done,fun _ h => h.1,step,by decide,by omega,by omega,by omega,by omega⟩
  have gain := energy_pay k (fun R r => Nat.le_trans (by decide : 27 ≤ 28) (fl R r)) (by omega) hv done
  unfold extra at q
  have dec := shrink hv
  obtain ⟨z,S,good,sub,card,_,len,budget,price,_⟩ := seven_finish k cap fl ex top done
  exact ⟨z+1,S,good,fun i hi => (sub i hi).1,by omega,by omega,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hv

/-- A single number of further deletions works for both the ordinary and
the sixfold comparison. The witness energy floor here is eighteen. -/
theorem seven_walk (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 33) (x : V) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → highExterior G x v) ∧
      count S + z + degree G x = 66 ∧
      (z = 0 ∨ (z + 28 + (Selection.r G x + Selection.a G x) ≤ supportSize G + 1 ∧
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
  obtain ⟨drop,len⟩ := seven_exterior_drop k tables fl top good
  obtain ⟨z,S,c,sub,sz,p,t,b,u,v⟩ := seven_finish k cap fl ex top good
  exact ⟨z,S,c,sub,by omega,.inr (by omega),u,by rw [if_neg (show z ≠ 0 by omega)]; exact v⟩


/-- Only bare incidences from removed neighbours into the original
active set can increase debt on the surviving live set. -/
theorem seven_debt (k : K4Free G) (cap : Cap G) (x : V) :
    liveDebt G (highExterior G x) ≤ debt G +
      neighbours G (fun v => (Selection.r G v : Int)) x := by
  change liveDebt G (highExterior G x) ≤ debt G +
    mass (Selection.bareNet G) (G.adj x) (active G)
  rw [mass_symm,debt_eq,liveDebt,mass,← total_add]
  apply Exterior41.total_le
  intro v
  by_cases hv : live G (highExterior G x) v
  · have a : active G v := by
      rw [← WitnessCore.live_all]
      exact WitnessCore.live_mono (fun _ _ => trivial) hv
    have le : bareDegree G v ≤ into (Trim.bare G) (highExterior G x) v +
        into (Selection.bareNet G) (G.adj x) v := by
      apply count_cover_le
      intro y hy
      by_cases e : G.adj x y
      · exact .inr ⟨e,hy⟩
      exact .inl ⟨⟨trivial,fun eq => (WitnessCore.live_subset hv).2.2
        (eq ▸ G.symm hy.1),e⟩,hy⟩
    simp only [keep,if_pos hv,if_pos a]
    omega
  by_cases a : active G v
  · have := WitnessCore.active_low k cap a
    simp only [keep,if_neg hv,if_pos a]
    omega
  simp [keep,a,hv]

private theorem seven_floor_le {top d u v j : Nat} (hi : top ≤ 52)
    (h : j = 0 ∨ (j + 28 + (u + v) ≤ 33 + 1 ∧
      sevenDrop u v + 18 + 8*((j : Int)-1) ≤ top)) :
    sevenFloor top d u v ≤ sevenValue d j := by
  let step := fun (n : Nat) (s : Int) =>
    if n + u + v ≤ 6 ∧ sevenDrop u v + 18 + 8*((n : Int)-1) ≤ top then
      min (sevenValue d n) s else s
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
  apply bound [1,2,3,4,5]
  have nonneg : 0 ≤ sevenDrop u v := Int.le_trans (by omega : (0 : Int) ≤ 8*(u : Int)) (le_max_right ..)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem seven_price (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 33) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    (t : Nat) (hi : exc (J G) ≤ t) (small : t ≤ 52) (dh : debt G ≤ 57) (x : V) :
    sevenFloor t (degree G x) (Selection.r G x) (Selection.a G x) ≤
      7 * (Selection.width G - 2 * neighbours G (fun v => (degree G v : Int) + bareDegree G v) x +
        highLink G r x) + neighbours G (fun v => (Selection.r G v : Int)) x := by
  obtain ⟨j,S,good,sub,card,upper,paid,bonus⟩ := seven_walk k cap tables fl ex top x
  have lower := high_terminal cap sub good (fees _)
  have link := high_link L x
  have mass := high_width G x
  refine Int.le_trans (seven_floor_le (j := j) small (by omega)) ?_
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
