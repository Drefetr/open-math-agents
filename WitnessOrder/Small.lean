import WitnessOrder.Bridge
import GeneralHypothesisEquivalence67

/-!
Small ambient safe caps give the same comparison floors as triangle-free
independence bounds. The reduction uses just one colour after certifying
colourability from the degree bound inside the chosen set.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W Y P : Finset (Fin n)} {h : ℕ}

theorem local_colourable (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h < 8) :
    GraphColourable (PaidDeletion.restrict (markedGraph G) W) := by
  by_contra bad
  obtain ⟨x,hx⟩ := exists_live_of_bad bad
  have sub : (liveSet G W).filter ((markedGraph G).Adj x) ⊆ W.filter (G.Adj x) := by
    intro y hy
    obtain ⟨u,v⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp u).1,v.1⟩
  exact lo.not_ge ((live_degree k hx).trans ((card_le_card sub).trans (link_cap k cap x)))

theorem local_comparison_seven (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h ≤ 7)
    {b : ℕ} (line : ComparisonFloors.Floor h W.card b) :
    2 * (b : ℤ) ≤ mass G W := by
  have room : W.card ≤ 67 := by
    have t := size k cap
    have := Nat.mul_le_mul lo (show h + 3 ≤ 10 by omega)
    omega
  obtain ⟨c,good⟩ := local_colourable k cap (by omega)
  let t := untrimmed good
  let F := side t false
  have bounded (S : Finset (Fin n)) (inc : S ⊆ W) (ind : F.IsIndepSet S) :
      S.card ≤ h := by
    apply cap S inc
    constructor
    · intro i hi j hj l hl tri
      obtain ⟨ij,il,jl⟩ := tri
      have no {u v} (hu : u ∈ S) (hv : v ∈ S)
          (e : (markedGraph G).Adj u v ∧ c u v = false) : False :=
        ind hu hv e.1.ne ⟨Or.inr e,inc hu,inc hv⟩
      exact (t.both i j l (inc hi) (inc hj) (inc hl) ij jl il.symm false).elim
        (no hi hj) (fun u => u.elim (no hj hl) (no hl hi))
    · intro i hi j hj e
      exact ind hi hj e.1.ne ⟨Or.inl e,inc hi,inc hj⟩
  have floor := (comparisonEdgeFloor_at_67 line).relabel room W F rfl
    (side_triangleFree t false) (fun {_ _} e => e.2) bounded
  have host : F ≤ G := fun _ _ e => e.1.elim (fun p => p.1) (fun p => p.1.1)
  have le := mass_mono_graph host W
  have eq : mass F W = 2 * (F.edgeFinset.card : ℤ) :=
    supported_mass (F := F) (fun {_ _} e => e.2)
  omega

theorem local_order_seven (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h ≤ 7)
    {b : ℕ} (lim : ComparisonFloors.Limit h b) : W.card ≤ b := by
  by_contra! large
  let price := (mass G W).toNat + 1
  have fl : ComparisonFloors.Floor h W.card price := by
    intro F tf S bound num
    have := lim F tf S bound
    omega
  have := local_comparison_seven k cap lo fl
  dsimp [price] at this
  omega

open Order67.ComparisonFloors

def roomAt (h : ℕ) : ℕ :=
  match h with
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | 4 => 13
  | 5 => 17
  | 7 => 29
  | _ => 23

def rowAt (h : ℕ) : List ℕ :=
  match h with
  | 1 => core1
  | 2 => core2
  | 3 => core3
  | 4 => core4
  | 5 => core5
  | 6 => core6
  | 7 => core7
  | _ => []

theorem small_charge_seven (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h ≤ 7) :
    W.card ≤ roomAt h ∧ 2 * (val (rowAt h) W.card : ℤ) ≤ mass G W := by
  have enough {r : List ℕ} (lim : Limit h (roomAt h)) (floor : Valid h r) :
      W.card ≤ roomAt h ∧ 2 * (val r W.card : ℤ) ≤ mass G W :=
    ⟨local_order_seven k cap lo lim,local_comparison_seven k cap lo (floor _)⟩
  interval_cases h
  · have := size k cap
    rw [show W = ∅ from card_eq_zero.mp (by omega)]
    simp [mass,ComparisonFloors.val,rowAt]
  · exact enough limitCore1 validCore1
  · exact enough limitCore2 validCore2
  · exact enough limitCore3 validCore3
  · exact enough limitCore4 validCore4
  · exact enough limitCore5 validCore5
  · exact enough limitCore6 validCore6
  · exact enough limitCore7 validCore7

-- Preserve the cap-six interfaces used by the original cap-14 argument.
theorem local_comparison (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h ≤ 6)
    {b : ℕ} (line : ComparisonFloors.Floor h W.card b) :
    2 * (b : ℤ) ≤ mass G W :=
  local_comparison_seven k cap (by omega) line

theorem local_order (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h ≤ 6)
    {b : ℕ} (lim : ComparisonFloors.Limit h b) : W.card ≤ b :=
  local_order_seven k cap (by omega) lim

theorem small_charge (k : G.CliqueFree 4) (cap : CapOn G W h) (lo : h ≤ 6) :
    W.card ≤ roomAt h ∧ 2 * (val (rowAt h) W.card : ℤ) ≤ mass G W :=
  small_charge_seven k cap (by omega)

end
end Erdos151.GeneralLower.Order27
