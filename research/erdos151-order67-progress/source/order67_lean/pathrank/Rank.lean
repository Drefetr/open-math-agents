import order67_lean.lower33.Lower33
import order67_lean.pathrank.Core
import order67_lean.pathrank.Drop
import order67_lean.histogram27.Mantel

/-! Rank with fixed edges. A kernel vector has a coordinate only on a
free edge. Its signs leave the prescription unchanged on restoration.
All graphs in the incidence sums retain their original 67 labels. -/

namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {H : Host} {X : Set67}

def outsideSet (H : Host) (X : Set67) : Set67 := fun w => support H w ∧ ¬ X w

noncomputable def outsideExcess (H : Host) (X : Set67) :=
  total fun w => keep (¬ X w) (weight H w)

/-- Exactly one coordinate per edge outside the prescribed subgraph. -/
def freeMask (H : Host) (X : Set67) : Coordinates :=
  fun i j => edgeMask H i j ∧ ¬ (X i ∧ X j)

theorem free_dimension (H : Host) (X : Set67) :
    dimension (freeMask H X) = edges H - edges (cut H X) := by
  rw [edge_total, edge_total, ← total_sub]
  apply total_congr
  intro i
  rw [← total_sub]
  apply total_congr
  intro j
  change keep ((H.adj i j ∧ i < j) ∧ ¬ (X i ∧ X j)) 1 =
    keep (H.adj i j ∧ i < j) 1 - keep ((H.adj i j ∧ X i ∧ X j) ∧ i < j) 1
  by_cases a : H.adj i j <;> by_cases b : i < j <;> by_cases c : X i ∧ X j <;>
    simp [keep,a,b,c]

/-- Integer elimination is applied to triangles against free edges.
No assumption of minimality for the unrestricted colouring problem. -/
theorem prescribed_rank (bad : ¬ Blue H X)
    (minimal : ∀ F, Sub F H → ¬ Sub H F → Sub (cut H X) F → Blue F X) :
    edges H - edges (cut H X) ≤ triangles H := by
  apply Int.le_of_not_gt
  intro fail
  have more : ((triangleList H).length : Int) < dimension (freeMask H X) := by
    rw [list_size,free_dimension]
    exact fail
  obtain ⟨f,hf,⟨x,y,ne⟩,solution⟩ := kernel (triangleList H) (freeMask H X) equation
    equation_linear more
  have xy : freeMask H X x y := Classical.byContradiction fun n => ne (hf x y n)
  have yx : f y x = 0 := hf y x (fun h => Nat.lt_irrefl _ (Nat.lt_trans xy.1.2 h.1.2))
  let s := fun i j => encode (value f i j)
  have symm : SymmetricSign s := fun i j => by simp only [s,value,Int.add_comm]
  have mixed : Mixed H s := by
    intro i j k t
    have := all_triangles solution t
    simp only [Has,s,negative,positive]
    omega
  have fixed (i j) (hi : X i) (hj : X j) : s i j = none := by
    have a := hf i j (fun h => h.2 ⟨hi,hj⟩)
    have b := hf j i (fun h => h.2 ⟨hj,hi⟩)
    simp [s,value,a,b,encode]
  have proper : ¬ Sub H (unsigned H s symm) := by
    intro rev
    have z : s x y = none := (rev xy.1.1).2
    by_cases lt : f x y < 0
    · have hit : s x y = some false := (negative _).mpr (by unfold value; omega)
      rw [z] at hit
      cases hit
    · have hit : s x y = some true := (positive _).mpr (by unfold value; omega)
      rw [z] at hit
      cases hit
  have retains : Sub (cut H X) (unsigned H s symm) :=
    fun i j e => ⟨e.1, fixed i j e.2.1 e.2.2⟩
  obtain ⟨c,good,blue⟩ := minimal (unsigned H s symm) (fun _ _ e => e.1) proper retains
  apply bad
  refine ⟨_, extend_good symm mixed good, ?_⟩
  intro i j hi hj e
  simpa only [extend, fixed i j hi hj, Option.getD] using
    blue i j hi hj (retains ⟨e,hi,hj⟩)

/-- The prescribed positions are never light, even when their degree is eight. -/
def outsideLight (H : Host) (X : Set67) (x : V) : Prop :=
  ¬ X x ∧ degree H x = 8

def tenPrice : Nat → Nat → Int
  | 2,0 => 70
  | 2,1 => 77
  | 2,2 => 44
  | 3,0 => 210
  | 3,1 => 170
  | 3,2 => 142
  | 3,3 => 108
  | 4,0 => 276
  | 4,1 => 254
  | 4,2 => 232
  | 4,3 => 194
  | 4,4 => 144
  | _,_ => 0

theorem tenPrice_bounds (p j : Nat) :
    0 ≤ tenPrice p j ∧ tenPrice p j ≤ 276 ∧ (4 < p → tenPrice p j = 0) := by
  unfold tenPrice
  split <;> omega

noncomputable def tenFee (H : Host) (X : Set67) (x y : V) : Int :=
  tenPrice (into H (H.adj x) y)
    (count fun z => H.adj x z ∧ H.adj y z ∧ ¬ outsideLight H X z)

theorem tenFee_symm (H : Host) (X : Set67) (x y : V) :
    tenFee H X x y = tenFee H X y x := by
  unfold tenFee into
  congr 2
  · funext z
    exact propext And.comm
  · funext z
    exact propext ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

noncomputable def tenSigned (H : Host) (X : Set67) (x y : V) : Int :=
  keep (outsideLight H X x) (tenFee H X x y) -
    keep (outsideLight H X y) (tenFee H X x y)

noncomputable def tenAdjustment (H : Host) (X : Set67) (x : V) : Int :=
  neighbours H (tenSigned H X x) x

theorem ten_cancel (H : Host) (X : Set67) : total (tenAdjustment H X) = 0 := by
  let f := fun x y => keep (H.adj x y) (tenSigned H X x y)
  have zero : total (fun x => total (f x)) + total (fun y => total (fun x => f x y)) = 0 := by
    rw [← total_add]
    apply Eq.trans _ total_zero
    apply total_congr
    intro x
    rw [← total_add]
    apply Eq.trans _ total_zero
    apply total_congr
    intro y
    by_cases e : H.adj x y
    · simp only [f,keep,e,H.symm e,if_true,tenSigned,tenFee_symm H X y x]
      omega
    · have ne : ¬ H.adj y x := fun h => e (H.symm h)
      simp [f,keep,e,ne]
  rw [← transpose f] at zero
  change total (fun x => total (f x)) = 0
  omega

/-- The outstanding local price test on a link. The link count is ordered,
so 52 times that count is 104 times the number of incident triangles. -/
def TenLocal (H : Host) (X : Set67) : Prop :=
  ∀ w, outsideSet H X w →
    52 * linkPairs H w - tenAdjustment H X w ≤ 488 + 1680 * ((degree H w : Int) - 8)

noncomputable def pathCost (H : Host) (X : Set67) (x : V) : Int :=
  52 * linkPairs H x - tenAdjustment H X x -
    156 * ((degree H x : Int) - degree (cut H X) x)

private theorem off_support {x : V} (h : ¬ support H x) (X : Set67) :
    linkPairs H x = 0 ∧ tenAdjustment H X x = 0 := by
  have off : ∀ y, ¬ H.adj x y := fun _ e => h ⟨_,e⟩
  have nil (y) : degree (cut H (H.adj x)) y = 0 := count_empty fun _ e => off y e.2.1
  simp [linkPairs, ← sum_degree, nil, tenAdjustment, neighbours, keep, off]

/-- The free-edge lower bound includes all cross edges once and all
outside-outside edges once. It need not count any edge induced just in Q. -/
theorem pathCost_nonneg (rank : edges H - edges (cut H X) ≤ triangles H) :
    0 ≤ total (pathCost H X) := by
  unfold pathCost
  rw [total_sub,total_sub,total_mul,total_mul,total_sub,sum_degree,sum_degree,ten_cancel,
    twice_edges,twice_edges]
  have tri : total (linkPairs H) = 6 * triangles H := triangle_count _
  omega

theorem prescribed_prices (bad : ¬ Blue H X)
    (minimal : ∀ F, Sub F H → ¬ Sub H F → Sub (cut H X) F → Blue F X)
    (test : TenLocal H X) :
    1524 * outsideExcess H X ≥ 760 * (count (outsideSet H X) : Int) -
      total (fun x => keep (X x) (pathCost H X x)) := by
  have low := pathCost_nonneg (prescribed_rank bad minimal)
  have upper : total (pathCost H X) ≤ total (fun x =>
      1524 * keep (¬ X x) (weight H x) - 760 * keep (outsideSet H X x) 1 +
        keep (X x) (pathCost H X x)) := by
    apply total_le
    intro x
    by_cases h : X x
    · simp [keep,outsideSet,h]
    have nil : degree (cut H X) x = 0 := count_empty (fun _ e => h e.2.1)
    by_cases hx : support H x
    · have := test x ⟨hx,h⟩
      simp [pathCost,keep,weight,h,hx,outsideSet,nil]
      omega
    · obtain ⟨a,b⟩ := off_support hx X
      simp [pathCost,keep,weight,h,hx,outsideSet,nil,a,b,isolated hx]
  rw [total_add,total_sub,total_mul,total_mul,indicator] at upper
  unfold outsideExcess
  omega

variable {Q : Host} {v x y z : V}

theorem PathCore.rank (p : PathCore Q H v x y z) :
    edges H - 2 ≤ Exterior41.triangles H := by
  have r := prescribed_rank p.fails p.minimal
  rw [p.edges_cut] at r
  exact r

theorem PathCore.price_bound (p : PathCore Q H v x y z)
    (test : TenLocal H (pathSet x y z)) {gx gy gz : Int}
    (hx : pathCost H (pathSet x y z) x ≤ gx)
    (hy : pathCost H (pathSet x y z) y ≤ gy)
    (hz : pathCost H (pathSet x y z) z ≤ gz) :
    1524 * outsideExcess H (pathSet x y z) ≥
    760 * (count (outsideSet H (pathSet x y z)) : Int) - (gx + gy + gz) := by
  have bound := prescribed_prices p.fails p.minimal test
  rw [p.total_path] at bound
  omega

theorem link_into (H : Host) (x : V) :
    linkPairs H x = neighbours H (fun y => (into H (H.adj x) y : Int)) x := by
  unfold linkPairs neighbours
  rw [← sum_degree]
  apply total_congr
  intro y
  by_cases h : H.adj x y
  · simp [keep,h,inside_degree h]
  · have nil : degree (cut H (H.adj x)) y = 0 := count_empty fun _ e => h e.2.1
    simp [keep,h,nil]

/-- Apply the checked triangle-free bound to the link, counting both
orientations and then exploiting parity. -/
theorem link_mantel (k : K4Free H) (x : V) :
    linkPairs H x ≤ 2 * (((degree H x : Int) * degree H x) / 4) := by
  let F := cut H (H.adj x)
  have tf : ∀ i j l, ¬ Tri F i j l :=
    fun i j l t => k x i j l t.1.2.1 t.2.1.2.1 t.2.2.2.1 (t.mono (cut_sub ..))
  have eq : mass F (H.adj x) (H.adj x) = linkPairs H x := by
    unfold mass linkPairs
    rw [← sum_degree]
    apply total_congr
    intro y
    by_cases h : H.adj x y
    · have same : into F (H.adj x) y = degree F y :=
        Nat.le_antisymm (count_mono fun _ e => e.2) (count_mono fun _ e => ⟨e.2.2,e⟩)
      simp [keep,h,same,F]
    · have nil : degree F y = 0 := count_empty fun _ e => h e.2.1
      change _ = (degree F y : Int)
      simp [keep,h,nil]
  have bound := Weighted27.mantel tf (H.adj x)
  rw [eq] at bound
  have even : linkPairs H x = 2 * edges F := twice_edges F
  unfold degree
  omega

theorem tenFee_bounds (H : Host) (X : Set67) (x y : V) :
    0 ≤ tenFee H X x y ∧ tenFee H X x y ≤ 276 ∧
    (4 < into H (H.adj x) y → tenFee H X x y = 0) := tenPrice_bounds _ _

/-- Two linear upper bounds for twice the spoke cost. The first joins
(4, 2(52·4 + 276)) to (12, 2(52·12)). For order eleven end at codegree
ten instead. Above codegree four the fee vanishes. -/
private theorem spoke_line (X : Set67) {a b : Int}
    (lo : 11 ≤ degree H x) (hi : degree H x ≤ 13)
    (line : (a = 828 ∧ b = 35) ∨ (degree H x = 11 ∧ a = 920 ∧ b = 12)) :
    104 * linkPairs H x ≤ a * (degree H x : Int) +
        b * linkPairs H x + 2 * tenAdjustment H X x := by
  rw [link_into]
  unfold tenAdjustment
  have sep : a * (degree H x : Int) = neighbours H (fun _ => a) x := by
    rw [neighbours_const,Int.mul_comm]
  rw [sep,← neighbours_mul,← neighbours_mul,← neighbours_mul,
    ← neighbours_add,← neighbours_add]
  apply neighbours_le
  intro y e
  have lt : into H (H.adj x) y < degree H x :=
    count_lt (fun _ h => h.1) e (fun h => H.loopless y h.2)
  obtain ⟨_,cost,zero⟩ := tenFee_bounds H X x y
  have notLight : ¬ outsideLight H X x := fun h => by have := h.2; omega
  rcases line with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;>
    by_cases light : outsideLight H X y <;>
    simp [tenSigned,keep,light,notLight] <;> omega

theorem cost_of_thirteen (k : K4Free H) (X : Set67) (deg : degree H x = 13) :
    52 * linkPairs H x - tenAdjustment H X x ≤ 6852 := by
  have h := spoke_line (H := H) (x := x) (a := 828) (b := 35) X
    (by omega) (by omega) (.inl ⟨rfl,rfl⟩)
  have := link_mantel k x
  rw [deg] at this h
  omega

/-- Only the local extension tests at orders eight to ten remain for
a capped core with the outside minimum degree bound. -/
def TenSmall (H : Host) (X : Set67) : Prop :=
  ∀ w, outsideSet H X w → degree H w ≤ 10 →
    52 * linkPairs H w - tenAdjustment H X w ≤ 488 + 1680 * ((degree H w : Int) - 8)

theorem tenLocal (k : K4Free H) (cap : ∀ x, degree H x ≤ 13)
    (h : TenSmall H X) : TenLocal H X := by
  intro i hi
  by_cases small : degree H i ≤ 10
  · exact h i hi small
  have bound := link_mantel k i
  have top := cap i
  have lo : 11 ≤ degree H i := by omega
  have cases : degree H i = 11 ∨ degree H i = 12 ∨ degree H i = 13 := by omega
  rcases cases with deg | deg | deg
  · have line := spoke_line (a := 920) (b := 12) X lo top (.inr ⟨deg,rfl,rfl⟩)
    rw [deg] at bound line
    omega
  · have line := spoke_line (a := 828) (b := 35) X lo top (.inl ⟨rfl,rfl⟩)
    rw [deg] at bound line
    omega
  · have := cost_of_thirteen k X deg
    omega

/-- The unprescribed slack controlling the order-19 pivot, obtained from
the same local inequality but with no fixed vertices. -/
theorem thirteen_slack (k : K4Free Q) (m : Minimal Q) (test : TenLocal Q (fun _ => False)) :
    ∃ f : V → Int, (∀ i, 0 ≤ f i) ∧ (∀ i, degree Q i = 13 → 2036 ≤ f i) ∧
      total f ≤ 1524 * Lower33.exc Q - 760 * (order Q : Int) := by
  let X : Set67 := fun _ => False
  let f := fun i => 488 * keep (support Q i) 1 + 1680 * weight Q i -
    52 * linkPairs Q i + tenAdjustment Q X i
  refine ⟨f,?_,?_,?_⟩
  · intro i
    by_cases h : support Q i
    · have hi : 52 * linkPairs Q i - tenAdjustment Q X i ≤
          488 + 1680 * ((degree Q i : Int) - 8) := test i ⟨h,id⟩
      simp [f,weight,keep,h]
      omega
    · obtain ⟨a,b⟩ := off_support h X
      simp [f,weight,keep,h,a,b,isolated h]
  · intro i hi
    have h : support Q i := WitnessCore.support_iff_degree_pos.mpr (by omega)
    have := cost_of_thirteen k X hi
    simp [f,weight,keep,h,hi]
    omega
  · unfold f
    rw [total_add,total_sub,total_add,total_mul,total_mul,total_mul,indicator,
      sum_weight,ten_cancel]
    have low : 3 * twice Q ≤ total (linkPairs Q) := triangle_rank m
    unfold Lower33.exc order
    unfold order at *
    omega

theorem basicPathCost (k : K4Free H) (hx : X x) :
    pathCost H X x ≤ 104 * (((degree H x : Int) * degree H x) / 4) +
      120 * ((degree H x : Int) - degree (cut H X) x) := by
  have sum : neighbours H (fun y => keep (X y) 276) x =
      (degree (cut H X) x : Int) * 276 := by
    unfold neighbours degree
    rw [← total_keep]
    apply total_congr
    intro y
    change keep (H.adj x y) (keep (X y) 276) = keep (H.adj x y ∧ X x ∧ X y) 276
    by_cases a : H.adj x y <;> simp [keep,a,hx]
  have bound : neighbours H (fun y => keep (X y) 276 + (-276)) x ≤ tenAdjustment H X x := by
    apply neighbours_le
    intro y _
    have a : ¬ outsideLight H X x := fun h => h.1 hx
    by_cases b : X y
    · have c : ¬ outsideLight H X y := fun h => h.1 b
      simp [keep,b,tenSigned,a,c]
    · have := (tenFee_bounds H X x y).2.1
      by_cases c : outsideLight H X y <;> simp [keep,b,tenSigned,a,c] <;> omega
  rw [neighbours_add,neighbours_const,sum] at bound
  have := link_mantel k x
  unfold pathCost
  omega

theorem largePathCost (k : K4Free H) (hx : X x) (large : 8 ≤ degree H x) :
    pathCost H X x ≤ gain (degree H x) (degree (cut H X) x) := by
  have bound := basicPathCost k hx
  unfold gain
  repeat' first | exact bound | rw [if_neg (by omega)]

#print axioms prescribed_rank
#print axioms PathCore.price_bound
#print axioms tenLocal
#print axioms thirteen_slack
#print axioms largePathCost

end Erdos151.Order67.PathRank
