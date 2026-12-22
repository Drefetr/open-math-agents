import Order67G11Fuel
import Order67G11PrivateAssignment
import Order67G11PrivateMatch
import order67_lean.master.ContactBridge

/-! Adapt Order67G11PrivateActual to a tight sum on the reduced host.
The private assignment needs the exact contact sum and clean supports.
It does not depend on the historical shared root or a high count. -/
namespace Erdos151.Order67.Master
open Finset SimpleGraph G12 G11 G11.PrivatePath Adapters Exterior41 LowerPrices
open scoped Classical

section
variable (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ 13) (v : Fin 67) (d : G.degree v = 13)
    (raw : (∑ x ∈ coverOutsiders G v, (2*contactB G v x + contactU G v x)) =
      186 + 2*Repair.excess G v)
    (clean : ∀ {i x y}, i ∈ G.neighborFinset v → x ∈ coverOutsiders G v →
      y ∈ coverOutsiders G v → G.Adj i x → G.Adj i y → G.Adj x y →
      i ∉ contactUTarget G v x → i ∉ contactUTarget G v y → Bare G v i)
include raw

private theorem incidence :
    186 + 2*Repair.excess G v ≤ (∑ i ∈ G.neighborFinset v,
      if Bare G v i then 2*(bareDegree G i-1) else 2*bareDegree G i + PrivatePath.slots G v i) := by
  have lower := raw
  have h := lower.ge.trans (raw_fiber_bound G v)
  have b : (G.neighborFinset v).filter (Bare G v) = univ.filter (Bare G v) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
    exact and_iff_right_of_imp (fun h => h.1)
  have m : (G.neighborFinset v).filter (fun i => ¬Bare G v i) = markedNbrs G v := by
    ext i
    simp [markedNbrs]
  rw [sum_ite,b,m,← mul_sum]
  apply h.trans
  refine Nat.add_le_add_left (sum_le_sum fun i _ => ?_) _
  rw [PrivatePath.slots,cover_outsiders_eq_outsiderSet]
  exact Nat.add_le_add (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ (subset_univ _)))) le_rfl

include h4 cap d clean in
private theorem actual_tight (all : ∀ i ∈ G.neighborFinset v, ∃ p ∈ repairGroup G v i, Bare G p i) :
    ∃ p X ends, Assignment G v p X ends := by
  choose! p priv using all
  let J := coverOutsiders G v \ (G.neighborFinset v).image p
  let X := J.filter fun x => contactB G v x ≤ 2
  have rest : X ⊆ coverOutsiders G v \ (G.neighborFinset v).image p := filter_subset _ _
  have many : ∀ x ∈ skipped G v p X, 2 < contactB G v x := by
    intro x hx
    obtain ⟨mem,no⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun h => no (mem_filter.mpr ⟨mem,h⟩))
  have cost (x) (hx : x ∈ X) : 2*contactB G v x + contactU G v x = 4 := by
    have off := no_private h4 cap d priv rest hx
    have z : charge2 G v x = 0 := sum_eq_zero fun i hi => if_neg (off i hi)
    have := (Repair.paid G h4 cap v d raw.le).2.2 x (outside_rest rest hx)
    have : contactB G v x ≤ 2 := (mem_filter.mp hx).2
    omega
  obtain ⟨ends,inj,opt⟩ := distinct_representatives h4 cap d priv rest cost
  have hd (i) : G.degree i ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 i)
  refine ⟨p,X,ends,h4,cap,hd,d,priv,rest,many,fun x hx => (opt x hx).sub,
    fun x hx => (opt x hx).two,inj,fun x hx => (opt x hx).safe,?_,
    clean,Repair.U_bound G h4 cap v,
    incidence G v raw⟩
  exact fun x hx i hi => ((opt x hx).touch i hi).imp And.left id

end

theorem historic_fuel (G : Host) (v : V) :
    (Repair.excess (toSimple G) v : Int) = Pay.fuel G v := by
  rw [Repair.excess,contact_total,Pay.fuel]
  apply Exterior41.total_congr
  intro x
  rw [contactB_eq]
  apply congrArg (keep _)
  omega

theorem fuel_assignment {G : Host} {v : V}
    (k : Reduction.K4Free G) (cap : Reduction.Cap G) (d : Reduction.degree G v = 13)
    (eq : Exterior41.total (fun x => keep (Pay.outsider G v x) (Pay.cost G v x)) =
      186 + 2 * Pay.fuel G v)
    (clean : CleanSupports G v)
    (all : ∀ i, G.adj v i → ∃ p, repair G v p i ∧ Reduction.Bare G p i) :
    ∃ p X ends, Assignment (toSimple G) v p X ends := by
  refine actual_tight (toSimple G) (simple_k4 k) (simple_cap cap) v
    ((simple_degree G v).trans d) ?_ ?_ ?_
  · rw [← simple_cost,← historic_fuel] at eq
    omega
  · intro i x y a b c ix iy xy nx ny
    exact clean i x y (((toSimple G).mem_neighborFinset v _).mp a)
      (mem_coverOutsiders.mp b) (mem_coverOutsiders.mp c) (G.symm ix) (G.symm iy) xy
      (fun t => nx ((contact_target G v x i).mpr t)) (fun t => ny ((contact_target G v y i).mpr t))
  · intro i hi
    obtain ⟨p,r,b⟩ := all i (((toSimple G).mem_neighborFinset v _).mp hi)
    exact ⟨p,simple_repair k cap d r,b⟩

/-- The tight private assignment is impossible, leaving six units of
reverse payment. This holds independently of the ambient high count. -/
theorem fuel_split {G : Host} {r : V → Nat} (k : Reduction.K4Free G) (cap : Reduction.Cap G)
    (L : Links G r) : Pay.FuelSplit G (income L) := by
  intro v low d _ few raw
  obtain ⟨col,clean,eq⟩ := tight_fuel k cap d L raw
  rcases split_repairs k cap low d col clean with all|six
  · obtain ⟨_,_,_,h⟩ := fuel_assignment k cap d eq clean all
    rw [← historic_fuel] at few
    unfold high at low
    exact (impossible_small h (by rw [simple_bare]; omega) (by omega)).elim
  exact Or.inr six

end Erdos151.Order67.Master
