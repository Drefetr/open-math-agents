import order67_lean.master.CnfCheck38
import order67_lean.master.Exterior38
import order67_lean.master.H37Double
import order67_lean.master.H37Parity

/-! One incidence ledger for both exterior sizes. The width is
congruent to the marked excess modulo four. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 Lower33 LowerPrices Sloped Conflict37
open scoped Classical
variable {G : Host}

private theorem double_cap (f : Facts G) (stop : NoSigning G) (p : Exterior G) :
    Busy.CapDoubles G 7 := by
  have on (v : V) (big : 8 ≤ degree (marked G) v) : active G v := by
    by_contra off
    have := p.pure v off
    have := degree_split G v
    omega
  have empty : count (Initial34.mixed G) = 0 := by
    apply count_empty
    intro v hv
    have off := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hv.1
    have := p.pure v off
    have := degree_split G v
    have := WitnessCore.support_iff_degree_pos.mp hv.2
    omega
  exact H37.capSeven f stop on (by omega)

private theorem bare_bounds (p : Exterior G) (a : Initial34.Partition G)
    (h : 38 ≤ Reduction.highCount G) : 0 ≤ B G ∧ B G ≤ 160 := by
  constructor
  · unfold B
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    have := highBare_le G v
    unfold keep
    split <;> omega
  have size := p.size
  apply Int.le_trans _ (show (supportSize G:Int)*5 ≤ 160 by omega)
  unfold B supportSize
  rw [← total_keep]
  apply Exterior41.total_le
  intro v
  have c : ¬ high G v ↔ active G v := by rw [← a v,not_not]
  by_cases hi : high G v
  · have off := (a v).mpr hi
    simp [keep,hi,off]
  have on := c.mp hi
  simp only [keep,if_pos on,if_pos hi]
  unfold high at hi
  omega

private theorem width_bounds (f : Facts G) : 0 ≤ Selection.width G ∧ Selection.width G ≤ 1742 := by
  unfold Selection.width
  constructor
  · rw [← total_zero]
    apply Exterior41.total_le
    intro v
    omega
  rw [show (1742:Int) = Exterior41.total (fun _ => 26) by decide +kernel]
  apply Exterior41.total_le
  intro v
  have := degree_split G v
  have := degree_le f.free f.cap v
  omega

structure Feasible (n m : Nat) (e w b : Int) : Prop where
  parity : e%2 = 0
  residue : (w-e)%4 = 0
  low : 0 ≤ w
  high : w ≤ 1742
  nonneg : 0 ≤ b
  even : b%2 = 0
  cap : b ≤ 160
  step : ∀ {k lo hi lim target : Int}, Conflict.Accepts n m k 52 lo hi k lim target →
    k ≤ e → lo ≤ w → w ≤ hi → b ≤ 2*lim → b < 2*target

theorem feasible (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : 38 ≤ Reduction.highCount G) (p : Exterior G)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) (hi : exc (J G) ≤ 52) :
    Feasible (supportSize G) (Reduction.highCount G) (exc (J G)) (Selection.width G) (B G) := by
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have w := width_bounds f
  have b := bare_bounds p part h
  have residue : (Selection.width G - exc (J G)) % 4 = 0 := by
    have := ambient_width G
    have := p.noCross
    have := marked_cut_size f.free stop (by omega)
    have := twice_edges G
    have := twice_edges (marked G)
    omega
  refine ⟨f.even,residue,w.1,w.2,b.1,evenB G,b.2,?_⟩
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have can := can_one span
  have rt : RootAt G 1 1 := rootAt l f p can (fun Q w => by have := span Q w; omega) (by decide)
  have sl := plain l f done p can
  have bill := Spend38.demand_bound f p done part src.pure
  intro k lo u lim target cert lower left right limB
  exact Conflict.exclude (double_cap f stop p) f stop done p src.pure limB bill rt sl lower hi left right
    (Int.le_trans lower (internal_le_debt f.free f.cap)) cert

end Erdos151.Order67.Master.Spend38
