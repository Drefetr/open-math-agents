import MergeRows
import PortBound

/-! From a pair of exposed blocks with independent indexed anchors to
one graph with the summed cap. No extremality hypothesis is used here. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

variable {p q n m k : Nat}
variable (A : Block p n k) (B : Block q m k) (W : Witness B)

def floorEnum (A : Block p n k) (B : Block q m k) : Enumeration (FloorV A B) :=
  (A.d.sum B.d).sum (indices k)

theorem merge_bound (S : Port → Prop) (U : FloorV A B → Prop)
    (s : Independent link S) (u : Independent (field A.K B.K A.x B.x) U)
    (away : ∀ i, S i → Apart U (mergeRow A B W i)) :
    (floorEnum A B).card U + sites.card S ≤ p+q := by
  have gp := (graph_host_iff.mp A.good.1).1
  have gq := (graph_host_iff.mp B.good.1).1
  obtain ⟨I, J, hi, hj, size, first, second⟩ :=
    refill A.d B.d (indices k) gp gq A.inj B.inj A.ind B.ind u
  have left (t : Port) (b : Bool) (eq : leftRow A B W t = A.U b)
      (st : S t) : Apart I (A.U b) := by
    intro a ia ua
    rcases first a ia with old|⟨i, rfl⟩
    · rw [← eq] at ua
      exact away t st (.inl (.inl a)) old ua
    · exact A.free i b ua
  have right (t : Port) (b : Bool) (eq : rows B.K B.U W.z W.w t = B.U b)
      (st : S t) : Apart J (B.U b) := by
    intro y jy uy
    rcases second y jy with old|⟨i, rfl, _⟩
    · rw [← eq] at uy
      exact away t st (.inl (.inr y)) old uy
    · exact B.free i b uy
  -- A right mate added during refill had its left mate already selected.
  -- The redirected row excludes exactly those partners that could spoil
  -- the outer miss required for a three-site selection.
  have keep (t r : Port) (v : B.V)
      (eq : rows B.K B.U W.z W.w t = outer B.K B.U v)
      (redirected : leftRow A B W r = redirect A B v)
      (st : S t) (sr : S r) : Apart J (outer B.K B.U v) := by
    intro y jy hit
    rcases second y jy with old|⟨i, rfl, used⟩
    · rw [← eq] at hit
      exact away t st (.inl (.inr y)) old hit
    · have h : leftRow A B W r (A.x i) := by
        rw [redirected]
        exact ⟨i, rfl, hit⟩
      exact away r sr (.inl (.inl (A.x i))) used h
  unfold floorEnum
  rw [← size]
  exact port_bound A.good B.good W.hz W.hw s hi hj
    (fun h => h.elim (left .a false rfl) (left .e false rfl))
    (fun h => h.elim (left .b true rfl) (left .f true rfl))
    (fun h => h.elim (right .c false rfl) (right .e false rfl))
    (fun h => h.elim (right .d true rfl) (right .f true rfl))
    (keep .a .d W.z rfl rfl) (keep .b .c W.w rfl rfl)

theorem merge_good :
    Good ((floorEnum A B).sum sites) (p+q)
      (graph (field A.K B.K A.x B.x) link (mergeRow A B W)) := by
  obtain ⟨host, tf⟩ := field_shape (graph_host_iff.mp A.good.1).1
    (graph_host_iff.mp B.good.1).1 (triangle_iff.mp A.good.2.1).1
    (triangle_iff.mp B.good.2.1).1 A.inj B.inj A.ind B.ind
  exact ⟨graph_host host port_shape.1, triangle_iff.mpr ⟨tf, port_shape.2, merge_rows A B W⟩,
    cap_iff.mpr (merge_bound A B W)⟩

theorem merge_order : ((floorEnum A B).sum sites).card allV = n+m+k+2 := by
  unfold floorEnum
  rw [Enumeration.card_sum, Enumeration.card_sum, Enumeration.card_sum]
  change A.d.card allV + B.d.card allV + (indices k).card allV + sites.card allV = _
  have six : sites.card allV = 6 := card_labels sites
  rw [card_indices, six]
  have left := block_order A
  have right := block_order B
  omega

theorem merge_blocks (A : Block p n k) (B : Block q m k) (W : Witness B) : WithSquare (p+q) (n+m+k+2) :=
  ⟨_, _, _, merge_good A B W, merge_order A B, output_square _ _⟩

end Erdos151.RamseyRelative.Gap
