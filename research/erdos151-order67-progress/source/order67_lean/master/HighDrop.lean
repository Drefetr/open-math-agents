import order67_lean.master.PathSender
import order67_lean.master.SmallScreen
import order67_lean.master.Ratio
import order67_lean.selection32.ComparisonMass
import order67_lean.master.DropBound
import order67_lean.pathrank.Numbering
import order67_lean.lowerprices.Selection

/-! Delete the closed neighbourhood of a high root. Measure the excess
on the live vertices of the inherited marked graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x : V}

def highDrop (u : Nat) : Int :=
  if u = 0 then 0 else if u = 1 then 8 else if u = 2 then 14 else 16

def highExterior (G : Host) (x : V) : Set67 :=
  Weighted27.Ramsey.far G (fun _ => True) x

/-- A witness containing a vertex of degree eight in J uses all eight
spokes there. Its neighbours of degree eight then also use all spokes. -/
theorem high_diamond (k : K4Free G) (tables : ShortTables) :
    PathRank.LightDiamond (J G) := by
  intro w i j t dw di dj dt wi wj wt ij it
  obtain ⟨R,u,sw⟩ := WitnessCore.active_iff.mp wi.2.1
  have all {a b : V} (s : support R a) (da : degree (J G) a = 8) (ab : (J G).adj a b) :
      R.adj a b := by
    apply Classical.byContradiction
    intro no
    have lt : degree R a < degree (J G) a := count_lt (fun _ h => inside u h) ab no
    have := minimum k u a s
    omega
  have full {a : V} (s : support R a) (da : degree (J G) a = 8) : degree R a = 8 :=
    Nat.le_antisymm (Nat.le_trans (degree_mono (inside u) a) (Nat.le_of_eq da)) (minimum k u a s)
  have ri := all sw dw wi
  have rj := all sw dw wj
  have rt := all sw dw wt
  have si : support R i := ⟨w,R.symm ri⟩
  have free := k.mono (u.1.trans (marked_sub G))
  have cov := ((tables.words R free u.2).admission path_census free u.2).cover free u.2.1
  exact cov.diamond (minimum k u) w i j t (full sw dw) (full si di)
    (full ⟨w,R.symm rj⟩ dj) (full ⟨w,R.symm rt⟩ dt)
    ri rj rt (all si di ij) (all si di it)

/-- Count all discarded vertices, including those outside the deleted
neighbourhood whose witnesses disappear. The only exceptional size for
the Turán estimate is ten with all ten discarded degrees equal to eight. -/
theorem high_loss {Q H : Host} (k : K4Free Q) (eight : MinEight Q)
    (diamond : PathRank.LightDiamond Q) (top : count (PathRank.omitted Q H) ≤ 10)
    {u : Nat} (lo : u ≤ count (PathRank.omitted Q H)) : highDrop u ≤ PathRank.loss Q H := by
  have turan := PathRank.omitted_turan k H
  have loss := PathRank.omitted_internal eight H
  have light : count (PathRank.omitted Q H) = 10 → PathRank.omittedHeavy Q H = 0 →
      PathRank.omittedEdges Q H ≤ 27 := by
    intro ten zero
    obtain ⟨b,ub,bd⟩ := PathRank.omitted_light (H := H) eight diamond (by omega) (by omega)
    rw [ten,zero] at ub bd
    omega
  by_cases ten : count (PathRank.omitted Q H) = 10
  · rw [ten] at turan loss
    have bound : highDrop u ≤ 16 := by
      unfold highDrop
      repeat' split
      all_goals omega
    by_cases zero : PathRank.omittedHeavy Q H = 0
    · have := light ten zero
      omega
    omega
  have scan : (List.range 10).all (fun n =>
      decide (highDrop n ≤ 8 * (n : Int) - 2 * (((n : Int) * n) / 3))) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp scan (count (PathRank.omitted Q H))
    (List.mem_range.mpr (by omega)))
  have mono : highDrop u ≤ highDrop (count (PathRank.omitted Q H)) := by
    unfold highDrop
    repeat' split
    all_goals omega
  omega

/-- Every original active neighbour of the root loses its membership,
whether the incident edge is bare or marked. -/
theorem high_exterior_drop (k : K4Free G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (top : supportSize G ≤ 37)
    (bad : ¬ Colourable (inherited G (highExterior G x))) :
    energy G (highExterior G x) + highDrop (Selection.r G x + Selection.a G x) ≤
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
  have hi : count (PathRank.omitted (J G) H) ≤ 10 := by
    obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    have lower : 27 ≤ count (live G P) :=
      Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
    have size := PathRank.omitted_size sub
    rw [orderJ k,order,hs] at size
    omega
  have free : K4Free (J G) := k.mono ((cut_sub ..).trans (marked_sub G))
  have eight : MinEight (J G) := fun _ ⟨_,e⟩ => minJ k _ e.2.1
  have := high_loss free eight (high_diamond k tables) hi lo
  have exactDrop := PathRank.loss_exact sub
  rw [same] at exactDrop
  have size := PathRank.omitted_size sub
  rw [orderJ k,order,hs] at size
  change exc H + _ ≤ _ ∧ count (live G P) + _ ≤ _
  omega

/-- After the root deletion, each further live deletion pays at least
sixteen. The first one also pays the sixfold comparison of All31Simple
with the actual debt of the surviving live set. -/
theorem high_finish {P : Set67} (k : K4Free G) (cap : Cap G) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (top : supportSize G ≤ 37)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → P v) ∧
      count S + z = count P ∧ 1 ≤ z ∧ z + 27 ≤ count (live G P) + 1 ∧ 18 + 8*((z : Int)-1) ≤ energy G P ∧
      residual G S + 16*(z : Int) ≤ residual G P ∧
      6 * residual G S + 96*(z : Int) + 127 ≤ 6 * residual G P + liveDebt G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have lo := Int.le_trans (ex Q w) (energy_contains k w s)
  obtain ⟨v,hv,cost⟩ := ordinary_choice k cap bad sz
  have pay : payAt G P v = 36 - 4 * slackAt G P v - 2 * extra G P v := by
    unfold payAt slackAt extra
    omega
  obtain ⟨q,l,_⟩ := slack_bounds k cap hv
  obtain ⟨p,c,h⟩ := pay_step k hv
  have first : 223 ≤ 6 * payAt G P v + liveDebt G P := by omega
  have step := size_step (WitnessCore.live_subset hv)
  by_cases done : Colourable (inherited G (erase P v))
  · exact ⟨1,_,done,fun _ h => h.1,step,by decide,by omega,by omega,by omega,by omega⟩
  have gain := energy_pay k fl (by omega) hv done
  unfold extra at q
  have dec := shrink hv
  obtain ⟨z,S,good,sub,card,_,len,budget,price,_⟩ := high_finish k cap fl ex top done
  exact ⟨z+1,S,good,fun i hi => (sub i hi).1,by omega,by omega,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hv

theorem high_exterior_size (G : Host) (x : V) :
    count (highExterior G x) + degree G x = 66 := by
  have h := Weighted27.Ramsey.split_size (P := fun _ => True) (x := x) trivial G
  rw [count_all,show into G (fun _ => True) x = degree G x by simp [into,degree]] at h
  unfold highExterior
  omega

/-- The root can be added to any safe subset outside its closed
neighbourhood. Both comparison graphs inherit this improved cap. -/
theorem high_comparison {F : Host} (cap : Cap G) (sub : ∀ v, P v → highExterior G x v)
    (ok : ComparisonOK G P F) : Weighted27.Ramsey.Bound F P 12 := by
  intro S mem ind
  have safe := ok.safe S mem ind
  let A := fun v => S v ∨ v = x
  have off (i) (h : S i) : ¬ G.adj x i := (sub i (mem i h)).2.2
  have miss (i) (h : A i) : ¬ G.adj x i := h.elim (off i) (fun e => e.symm ▸ G.loopless _)
  have both {i j} (a : A i) (b : A j) (e : G.adj i j) : S i ∧ S j :=
    ⟨a.resolve_right (fun eq => miss _ b (eq ▸ e)),
      b.resolve_right (fun eq => miss _ a (eq ▸ G.symm e))⟩
  have valid : Safe G A := by
    constructor
    · intro i hi j hj u hu t
      obtain ⟨a,b⟩ := both hi hj t.1
      exact safe.1 i a j b u (both hj hu t.2.1).2 t
    intro i hi j hj e
    obtain ⟨a,b⟩ := both hi hj e.1
    exact safe.2 i a j b e
  have := cap _ valid
  have sum : count S + count (fun i => i = x) ≤ count A :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun i h => (sub i (mem i h)).2.1)
  rw [count_singleton] at sum
  omega

theorem high_terminal {m : Nat} (cap : Cap G) (sub : ∀ v, P v → highExterior G x v)
    (good : Colourable (inherited G P)) (floor : ComparisonFloors.Floor 12 (count P) m) :
    4 * (m : Int) ≤ residual G P := by
  obtain ⟨c,ok⟩ := good
  have v := Trim.untrimmed ok
  have b (i : Bool) := floor _ (Trim.ok v i).triangleFree P
      (high_comparison cap sub (Trim.ok v i)) rfl
  have := b true
  have := b false
  have := Trim.side_mass v
  unfold residual
  omega

/-- A single number of further deletions works for both the ordinary and
the sixfold comparison. The witness energy floor here is eighteen. -/
theorem high_walk (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) (x : V) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → highExterior G x v) ∧
      count S + z + degree G x = 66 ∧
      (z = 0 ∨ (z + 27 + (Selection.r G x + Selection.a G x) ≤ supportSize G + 1 ∧
        highDrop (Selection.r G x + Selection.a G x) + 18 + 8*((z : Int)-1)
        ≤ exc (J G))) ∧
      residual G S + 16*(z : Int) ≤ residual G (highExterior G x) ∧
      6 * residual G S + 96*(z : Int) + (if z = 0 then 0 else 127) ≤
        6 * residual G (highExterior G x) + liveDebt G (highExterior G x) := by
  have size := high_exterior_size G x
  by_cases good : Colourable (inherited G (highExterior G x))
  · have := debt_energy k cap (highExterior G x)
    have := energy_nonneg k (highExterior G x)
    exact ⟨0,_,good,fun _ h => h,size,.inl rfl,by omega,by simp; omega⟩
  obtain ⟨drop,len⟩ := high_exterior_drop k tables fl top good
  obtain ⟨z,S,c,sub,sz,p,t,b,u,v⟩ := high_finish k cap fl ex top good
  exact ⟨z,S,c,sub,by omega,.inr (by omega),u,by rw [if_neg (show z ≠ 0 by omega)]; exact v⟩

/-- Outside the open neighbourhood, the root itself has become isolated.
Consequently we lose no extra mass when passing to the exterior. -/
private theorem outside_mass {F : Host} (sub : Sub F G) (x : V) :
    mass F (highExterior G x) (highExterior G x) +
      2 * neighbours G (fun v => (degree F v : Int)) x =
      twice F + mass F (G.adj x) (G.adj x) := by
  let N := G.adj x
  have eq : mass F (complement N) (complement N) =
      mass F (highExterior G x) (highExterior G x) := by
    apply total_congr
    intro v
    by_cases e : v = x
    · subst v
      have z : into F (complement N) x = 0 := count_empty (fun _ a => a.1 (sub a.2))
      simp [z,keep,highExterior,Weighted27.Ramsey.far]
    by_cases h : N v
    · simp [keep,complement,h,N,highExterior,Weighted27.Ramsey.far] at *
    have same : into F (complement N) v = into F (highExterior G x) v :=
      Nat.le_antisymm (count_mono fun y a =>
        ⟨⟨trivial,fun e' => h (show G.adj x v from e' ▸ G.symm (sub a.2)),a.1⟩,a.2⟩)
        (count_mono (fun _ a => ⟨a.1.2.2,a.2⟩))
    have hv : highExterior G x v := ⟨trivial,e,h⟩
    simp [keep,hv,complement,h,same]
  have adj : mass F N N + mass F N (complement N) =
      neighbours G (fun v => (degree F v : Int)) x := by
    unfold mass neighbours
    rw [← total_add]
    apply total_congr
    intro v
    have := partition_degree F N v
    change keep (N v) _ + keep (N v) _ = keep (N v) _
    by_cases h : N v <;> simp [keep,h] ; omega
  rw [← eq,← adj,twice_edges,Selection32.split_edges F N,
    Weighted27.Ramsey.mass_edges,Weighted27.Ramsey.mass_edges]
  omega

/-- All internal edges of the neighbourhood are marked. -/
theorem high_width (G : Host) (x : V) :
    residual G (highExterior G x) + 2 * neighbours G
      (fun v => (degree G v : Int) + bareDegree G v) x =
    Selection.width G + mass (marked G) (G.adj x) (G.adj x) := by
  have bare := outside_mass (G := G) (F := Trim.bare G) (fun _ _ a => a.1) x
  have mark := outside_mass (marked_sub G) x
  have inside : mass (Trim.bare G) (G.adj x) (G.adj x) = 0 := by
    rw [← total_zero]
    apply total_congr
    intro v
    by_cases h : G.adj x v
    · have z : into (Trim.bare G) (G.adj x) v = 0 :=
        count_empty (fun _ a => a.2.2 ⟨x,h,a.1⟩)
      simp [keep,h,z]
    simp [keep,h]
  have weights : (fun v => (degree G v : Int) + bareDegree G v) =
      (fun v => 2 * (degree (Trim.bare G) v : Int) + degree (marked G) v) := by
    funext v
    have := degree_split G v
    change _ = 2 * (bareDegree G v : Int) + _
    omega
  unfold residual Selection.width
  rw [weights,neighbours_add,neighbours_mul,total_add,total_mul,sum_degree,sum_degree]
  rw [Int.mul_add,← Int.add_assoc,Int.add_right_comm]
  rw [Int.add_assoc _ (mass (marked G) _ _) _,mark,Int.add_right_comm,← Int.mul_add,bare,inside]
  omega

noncomputable def highLink (G : Host) (r : V → Nat) (x : V) : Int :=
  let h := degree (marked G) x
  (min (2 * (h*h / 4)) (h * r x) : Nat)

theorem high_link {r : V → Nat} (L : Links G r) (x : V) :
    mass (marked G) (G.adj x) (G.adj x) ≤ highLink G r x := by
  let M := (marked G).adj x
  have le : mass (marked G) (G.adj x) (G.adj x) ≤ mass (L.F x) M M := by
    apply Exterior41.total_le
    intro v
    by_cases m : M v
    · have h : G.adj x v := m.1
      simp only [keep,if_pos m,if_pos h]
      apply Int.ofNat_le.mpr
      exact count_mono fun z a =>
        ⟨⟨a.1,⟨v,G.symm h,a.2.1⟩⟩,L.extendsLink x v z h a.1 a.2.1⟩
    by_cases h : G.adj x v
    · have z : into (marked G) (G.adj x) v = 0 :=
        count_empty (fun y a => m ⟨h,⟨y,G.symm a.1,G.symm a.2.1⟩⟩)
      simp [keep,h,m,z]
    simp [keep,h,m]
  have deg : mass (L.F x) M M ≤ (count M : Int) * r x := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro v
    by_cases m : M v
    · simp only [keep,if_pos m]
      exact Int.ofNat_le.mpr (Nat.le_trans (count_mono (fun _ h => h.2)) (L.maxDegree x v m))
    simp [keep,m]
  have b := Weighted27.mantel (L.free x) M
  have z := Weighted27.Ramsey.mass_edges (L.F x) M
  change _ ≤ ((min (2 * (count M * count M / 4)) (count M * r x) : Nat) : Int)
  omega

/-- The independent comparison floor and the actual link of the chosen
root give the all-high price. Both bounds on the deletion count are
retained, since either one can determine the smaller set of prices. -/
theorem high_price (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    (x : V) :
    ∃ j : Nat, (j = 0 ∨ (j + 27 + (Selection.r G x + Selection.a G x) ≤ supportSize G + 1 ∧
        highDrop (Selection.r G x + Selection.a G x) + 18 + 8*((j : Int)-1) ≤ exc (J G))) ∧
      4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G x-j) : Int) + 16*(j : Int) ≤
        Selection.width G - 2 * neighbours G (fun v => (degree G v : Int) + bareDegree G v) x +
          highLink G r x := by
  obtain ⟨j,S,good,sub,card,upper,paid,_⟩ := high_walk k cap tables fl ex top x
  have lower := high_terminal cap sub good (fees _)
  have link := high_link L x
  have mass := high_width G x
  refine ⟨j,upper,?_⟩
  rw [show 66 - degree G x - j = count S by omega]
  omega

end Erdos151.Order67.Master
