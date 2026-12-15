import Order67G11PrivateAssignment
import Order67G11PrivateMatch
import Order67G11RepairBase

/-! In the all-private case choose an injective system of repair
pairs for the remaining outsiders. The incidence count includes the
contacts through both the bare and marked neighbours. -/
namespace Erdos151.Order67.G11.PrivatePath
open Generalisation12.Luna
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v x y z i j : V} {P : Finset V}

variable (G : SimpleGraph V) (L : ∀ y, SharedRoot G y 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13) (v : V)
    (d : G.degree v = 13)
    (raw : 2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
      ∑ y ∈ markedNbrs G v, markedPrice G L y v ≤ 186 + 2*Repair.excess G v)

include h4 cap d raw

private theorem incidence :
    186 + 2*Repair.excess G v ≤ (∑ i ∈ G.neighborFinset v,
      if Bare G v i then 2*(bareDegree G i-1) else 2*bareDegree G i + slots G v i) := by
  have lower := (Repair.paid G h4 cap v d ((unclipped_price_bound G L v).trans raw)).1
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
  rw [slots,cover_outsiders_eq_outsiderSet]
  exact Nat.add_le_add (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ (subset_univ _)))) le_rfl

theorem actual (all : ∀ i ∈ G.neighborFinset v, ∃ p ∈ repairGroup G v i, Bare G p i) :
    ∃ p X ends, Assignment G v p X ends := by
  choose! p priv using all
  let J := coverOutsiders G v \ (G.neighborFinset v).image p
  let X := J.filter fun x => contactB G v x ≤ 2
  have rest : X ⊆ coverOutsiders G v \ (G.neighborFinset v).image p := filter_subset _ _
  have many : ∀ x ∈ skipped G v p X, 2 < contactB G v x := by
    intro x hx
    obtain ⟨mem,no⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge (fun h => no (mem_filter.mpr ⟨mem,h⟩))
  have cost (x) (hx : x ∈ X) : 2*contactB G v x + contactU G v x = 4 :=
    Repair.raw_eq_four G L h4 cap v d raw x (outside_rest rest hx) (mem_filter.mp hx).2
      (no_private h4 cap d priv rest hx)
  obtain ⟨ends,inj,opt⟩ := distinct_representatives h4 cap d priv rest cost
  have hd (i) : G.degree i ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 i)
  refine ⟨p,X,ends,h4,cap,hd,d,priv,rest,many,fun x hx => (opt x hx).sub,
    fun x hx => (opt x hx).two,inj,fun x hx => (opt x hx).safe,?_,
    Repair.clean_of_raw G L h4 cap v d raw,Repair.U_bound G h4 cap v,
    incidence G L h4 cap v d raw⟩
  exact fun x hx i hi => ((opt x hx).touch i hi).imp And.left id

#print axioms actual
end Erdos151.Order67.G11.PrivatePath
