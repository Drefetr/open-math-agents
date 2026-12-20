import order67_lean.master.Window33

/-! Exact edge and triangle losses under deletion of an independent set.
For a pure high root the removed active neighbours form such a set. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open scoped Classical
variable {G Q : Host} {S : Set67} {x : V}

noncomputable def linkEdges (Q : Host) (v : V) : Int := edges (cut Q (Q.adj v))

theorem independent_edge_loss (ind : ∀ i j, ¬ S i → ¬ S j → ¬ Q.adj i j) :
    edges (cut Q S) + Exterior41.total (fun v => keep (¬ S v) (degree Q v : Int)) = edges Q := by
  let f := fun x y => keep (¬ S x) (keep (Q.adj x y) 1)
  have pair : twice (cut Q S) + Exterior41.total (fun x => Exterior41.total (f x)) +
      Exterior41.total (fun y => Exterior41.total (fun x => f x y)) = twice Q := by
    rw [← sum_degree,← sum_degree]
    simp only [degree,← indicator,← total_add]
    refine total_congr fun x => total_congr fun y => ?_
    have swap : Q.adj y x ↔ Q.adj x y := ⟨fun h => Q.symm h,fun h => Q.symm h⟩
    change keep (Q.adj x y ∧ S x ∧ S y) 1 + f x y + f y x = _
    by_cases e : Q.adj x y
    · by_cases sx : S x
      · by_cases sy : S y <;> simp [f,keep,swap,sx,sy,e]
      · have sy : S y := Classical.byContradiction fun no => ind x y sx no e
        simp [f,keep,sx,sy,e]
    · simp [f,keep,swap,e]
  rw [twice_edges,twice_edges,← transpose f] at pair
  have eq : Exterior41.total (fun x => keep (¬ S x) (degree Q x : Int)) =
      Exterior41.total (fun x => Exterior41.total (f x)) := by
    simp only [degree,← indicator,take_out]
    rfl
  omega

theorem independent_triangle_loss (ind : ∀ i j, ¬ S i → ¬ S j → ¬ Q.adj i j) :
    triangles (cut Q S) + Exterior41.total (fun x => keep (¬ S x) (linkEdges Q x)) =
      triangles Q := by
  let f := fun x y z => keep (¬ S x) (increasing Q x y z)
  let g := fun x y z => keep (¬ S y) (increasing Q x y z)
  let h := fun x y z => keep (¬ S z) (increasing Q x y z)
  have links : Exterior41.total (fun x => keep (¬ S x) (linkEdges Q x)) =
      triple f + triple g + triple h := by
    rw [← (shift g).1, ← (shift h).2]
    unfold triple linkEdges
    simp only [edge_total,link_partition,take_out,← total_add]
    refine total_congr fun x => total_congr fun y => total_congr fun z => ?_
    by_cases sx : S x <;> simp [keep,sx,f,g,h]
  rw [links]
  unfold triangles triple
  simp only [← total_add]
  refine total_congr fun x => total_congr fun y => total_congr fun z => ?_
  have kt : Tri (cut Q S) x y z ↔ Tri Q x y z ∧ S x ∧ S y ∧ S z := by
    exact ⟨fun t => ⟨⟨t.1.1,t.2.1.1,t.2.2.1⟩,t.1.2.1,t.1.2.2,t.2.1.2.2⟩,
      fun ⟨t,a,b,c⟩ => ⟨⟨t.1,a,b⟩,⟨t.2.1,b,c⟩,⟨t.2.2,c,a⟩⟩⟩
  by_cases t : Tri Q x y z
  · by_cases sx : S x
    · by_cases sy : S y
      · by_cases sz : S z <;> simp [kt,t,sx,sy,sz,f,g,h,increasing,keep]
      · have sz : S z := Classical.byContradiction fun no => ind y z sy no t.2.1
        simp [kt,t,sx,sy,sz,f,g,h,increasing,keep]
    · have sy : S y := Classical.byContradiction fun no => ind x y sx no t.1
      have sz : S z := Classical.byContradiction fun no => ind z x no sx t.2.2
      simp [kt,t,sx,sy,sz,f,g,h,increasing,keep]
  · simp [kt,t,increasing,keep,f,g,h]

theorem independent_surplus (ind : ∀ i j, ¬ S i → ¬ S j → ¬ Q.adj i j) :
    edges (cut Q S) - triangles (cut Q S) = edges Q - triangles Q +
      Exterior41.total (fun v => keep (¬ S v) (linkEdges Q v - degree Q v)) := by
  have charge : Exterior41.total (fun v => keep (¬ S v) (linkEdges Q v - degree Q v)) =
      Exterior41.total (fun v => keep (¬ S v) (linkEdges Q v)) -
      Exterior41.total (fun v => keep (¬ S v) (degree Q v : Int)) := by
    rw [← total_sub]
    apply total_congr
    intro v
    by_cases h : S v <;> simp [keep,h]
  have := independent_edge_loss ind
  have := independent_triangle_loss ind
  omega

/-- Removing a pure root loses exactly the degrees and link sizes
of its active neighbours, counted once each. -/
theorem omit_loss (allMarks : J G = marked G) (root : ¬ active G x) :
    edges (inherited G (highExterior G x)) - triangles (inherited G (highExterior G x)) =
      edges (J G) - triangles (J G) +
        Exterior41.total (fun v => keep (active G v ∧ Reduction.Bare G x v)
          (linkEdges (J G) v - degree (J G) v)) := by
  have off (v : V) : ¬ (marked G).adj x v := by
    rw [← allMarks]
    exact fun h => root h.2.1
  have touch {v : V} (out : ¬ highExterior G x v) (a : active G v) : Reduction.Bare G x v := by
    have vx : v ≠ x := fun h => root (h ▸ a)
    have e : G.adj x v := Classical.byContradiction fun n => out ⟨trivial,vx,n⟩
    exact ⟨e,fun h => off v ⟨e,h⟩⟩
  have ind : ∀ i j, ¬ highExterior G x i → ¬ highExterior G x j → ¬ (J G).adj i j := by
    intro i j u v e
    exact (touch u e.2.1).2 ⟨j,G.symm (touch v e.2.2).1,G.symm e.1.1⟩
  have eq : inherited G (highExterior G x) = cut (J G) (highExterior G x) := by
    rw [allMarks]
    rfl
  rw [eq,independent_surplus ind]
  apply congrArg (edges (J G) - triangles (J G) + ·)
  apply total_congr
  intro v
  by_cases a : active G v
  · have iff : ¬ highExterior G x v ↔ active G v ∧ Reduction.Bare G x v :=
      ⟨fun n => ⟨a,touch n a⟩, fun t n => n.2.2 t.2.1⟩
    rw [iff]
  · have ds : ¬ support (J G) v := fun ⟨_,h⟩ => a h.2.1
    have ts : linkEdges (J G) v = 0 := by
      unfold linkEdges
      rw [edge_total,← total_zero]
      apply total_congr
      intro i
      rw [← total_zero]
      apply total_congr
      intro j
      have n : ¬ (cut (J G) ((J G).adj v)).adj i j := fun h => ds ⟨i,h.2.1⟩
      simp [keep,n]
    simp [keep,a,ts,isolated ds]

/-- A charge at each active vertex can pay its shortfall below two.
The global budget also pays the initial excess of triangles over edges. -/
theorem omit_surplus (allMarks : J G = marked G) (root : ¬ active G x)
    {charge : V → Int} {budget : Int} (positive : ∀ v, 0 ≤ charge v)
    (localBound : ∀ v, active G v →
      (degree (J G) v : Int) + 2 ≤ linkEdges (J G) v + charge v)
    (cost : triangles (J G) - edges (J G) + Exterior41.total charge ≤ budget) :
    2 * (Selection.r G x : Int) - budget ≤
      edges (inherited G (highExterior G x)) - triangles (inherited G (highExterior G x)) := by
  rw [omit_loss allMarks root]
  let A := fun v => active G v ∧ Reduction.Bare G x v
  have paid : 2 * (Selection.r G x : Int) - Exterior41.total charge ≤
      Exterior41.total (fun v => keep (A v) (linkEdges (J G) v - degree (J G) v)) := by
    change 2 * (count A : Int) - _ ≤ _
    rw [← indicator,← total_mul,← total_sub]
    apply total_le
    intro v
    have pos := positive v
    by_cases a : A v
    · have := localBound v a.1
      simp [keep,a]
      omega
    · simp [keep,a,pos]
  unfold A at paid
  omega

/-- The exceptional vertices each lose one unit. -/
theorem omit_surplus_five (allMarks : J G = marked G) (root : ¬ active G x)
    {exceptions : Set67}
    (weak : ∀ v, active G v → (degree (J G) v : Int) + 1 ≤ linkEdges (J G) v)
    (strong : ∀ v, active G v → ¬ exceptions v →
      (degree (J G) v : Int) + 2 ≤ linkEdges (J G) v)
    (cost : triangles (J G) - edges (J G) + count exceptions ≤ 5) :
    2 * (Selection.r G x : Int) - 5 ≤
      edges (inherited G (highExterior G x)) - triangles (inherited G (highExterior G x)) := by
  apply omit_surplus allMarks root (charge := fun v => keep (exceptions v) 1)
  · intro v
    by_cases h : exceptions v <;> simp [keep,h]
  · intro v a
    by_cases h : exceptions v
    · have := weak v a
      simp [keep,h]
      omega
    · simpa [keep,h] using strong v a h
  · rwa [indicator]

theorem Pure33.omit_row (p : Pure33 G) (k : K4Free G) (cap : Cap G)
    {exceptions : Set67}
    (weak : ∀ v, active G v → (degree (J G) v : Int) + 1 ≤ linkEdges (J G) v)
    (strong : ∀ v, active G v → ¬ exceptions v →
      (degree (J G) v : Int) + 2 ≤ linkEdges (J G) v)
    (cost : triangles (J G) - edges (J G) + count exceptions ≤ 5)
    (hx : high G x) (hit : 0 < Selection.r G x) :
    4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G x) : Int) +
      2 * omitGain (2 * (Selection.r G x : Int) - 5) +
      2 * neighbours G (fun v => (degree G v : Int) + Reduction.bareDegree G v) x
      ≤ Selection.width G :=
  p.prices x hx hit _ (omit_surplus_five p.exactMarks
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) hx) weak strong cost)

open PathRank LowerDensity
noncomputable def omitTest (g : Group) : Bool :=
  decide (20 ≤ g.ordered) &&
    (g.rows.length != 9 || g.ordered != 20 ||
      g.masks.all fun m => decide (-816 ≤ g.tenNet m))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem small_sizes : book.all omitTest = true := by decide +kernel

theorem omit_small (k : K4Free Q) (mi : Minimal Q) (h : support Q x)
    (adm : SeedAdmission Q) (hi : degree Q x ≤ 9) (nn : 0 ≤ LowerDensity.slack Q x) :
    312 * ((degree Q x : Int) + 2 - linkEdges Q x) ≤ LowerDensity.slack Q x := by
  obtain ⟨g,hg,m,hm,a,_⟩ := adm x h hi
  have ok := List.all_eq_true.mp small_sizes g hg
  unfold omitTest at ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  have low := ok.1
  have tri : linkPairs Q x = 2 * linkEdges Q x := twice_edges _
  rw [a.ordered_transfer] at low
  by_cases d : degree Q x = 9 ∧ linkPairs Q x = 20
  · have s := ok.2
    rw [a.size,a.ordered_transfer,d.1,d.2] at s
    have chk : (g.masks.all fun m => decide (-816 ≤ g.tenNet m)) = true := s
    have pay := of_decide_eq_true (List.all_eq_true.mp chk m hm)
    rw [a.ten_transfer id (fun _ h => WitnessCore.minimum_degree k mi h.1)] at pay
    simp only [LowerDensity.slack,LowerDensity.score,weight,keep,if_pos h]
    omega
  omega

private theorem omit_fee (mi : Minimal Q) :
    189 * (degree Q x : Int) ≤ 133 * linkPairs Q x + tenAdjustment Q (fun _ => False) x := by
  rw [link_into]
  unfold degree tenAdjustment neighbours
  rw [← indicator,← total_mul,← total_mul,← total_add]
  apply total_le
  intro y
  by_cases e : Q.adj x y
  · obtain ⟨a,b,ne,xa,ya,xb,yb⟩ := mi.two_triangles e
    have two := count_disjoint_le (U := fun z => Q.adj x z ∧ Q.adj y z)
      (S := fun i => i = a) (T := fun i => i = b)
      (fun i h => by subst i; exact ⟨xa,ya⟩) (fun i h => by subst i; exact ⟨xb,yb⟩)
      (fun _ h k => ne (h.symm.trans k))
    rw [count_singleton,count_singleton] at two
    have lo : 2 ≤ into Q (Q.adj x) y := two
    have line : ∀ p j : Nat, 2 ≤ p → 0 ≤ tenPrice p j ∧
        189 + tenPrice p j ≤ 133 * (p : Int) := by
      intro p j hp
      unfold tenPrice
      split <;> omega
    have pay : 0 ≤ tenFee Q (fun _ => False) x y ∧
        189 + tenFee Q (fun _ => False) x y ≤ 133 * (into Q (Q.adj x) y : Int) := line _ _ lo
    simp only [keep,e,if_true,tenSigned]
    split <;> split <;> omega
  · simp [keep,e]

theorem omit_heavy (mi : Minimal Q) (h : support Q x) (d : 10 ≤ degree Q x)
    (nn : 0 ≤ LowerDensity.slack Q x) :
    312 * ((degree Q x : Int) + 2 - linkEdges Q x) ≤ LowerDensity.slack Q x := by
  have fee := omit_fee (x := x) mi
  have tri : linkPairs Q x = 2 * linkEdges Q x := twice_edges _
  simp only [LowerDensity.slack,LowerDensity.score,weight,keep,if_pos h] at *
  omega

theorem Pure33.omit_direct (p : Pure33 G) (f : Facts G) (e : exc (J G) = 18)
    (w : Witness G (J G)) (a : Local) (hx : high G x) (hit : 0 < Selection.r G x) :
    4 * (ComparisonFloors.val Selection32.reduced12 (66-degree G x) : Int) +
      2 * omitGain (2 * (Selection.r G x : Int) - 5) +
      2 * neighbours G (fun v => (degree G v : Int) + Reduction.bareDegree G v) x
      ≤ Selection.width G := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have adm := (a.paths.words _ k w.2).admission path_census k w.2
  have tests := a.density.tests k w.2
  have nn (v : V) := (localSlack f.free f.cap w tests v).1
  let charge := fun v => LowerDensity.slack (J G) v / 312
  apply p.prices x hx hit
  apply omit_surplus p.exactMarks (fun ac => Nat.not_lt_of_ge
    (WitnessCore.active_low f.free f.cap ac) hx) (charge := charge)
  · intro v
    have := nn v
    unfold charge
    omega
  · intro v av
    have hv := WitnessCore.support_iff_degree_pos.mpr (show 0 < degree (J G) v from
      Nat.lt_of_lt_of_le (by decide) (minJ f.free v av))
    unfold charge
    by_cases small : degree (J G) v ≤ 9
    · have := omit_small k w.2 hv adm small (nn v)
      omega
    · have := omit_heavy w.2 hv (by omega) (nn v)
      omega
  · have sum : 312 * Exterior41.total charge ≤ Exterior41.total (LowerDensity.slack (J G)) := by
      rw [← total_mul]
      apply total_le
      intro v
      unfold charge
      omega
    have idn := slackIdentity (J G)
    rw [orderJ f.free,p.size,e] at idn
    omega

end Erdos151.Order67.Master
