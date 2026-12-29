import Table107
import Refill107
import Prepare

/-! Two copies of a single witnessed block. Site 4 sees exactly
the right W row and the refill vertices indexed by W on the floor. -/
namespace Erdos151.RamseyRelative.Gap.Round107
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Four (outer)
open Erdos151.RamseyRelative.Direct (Enumeration)

variable {p n k : Nat} {B : Block p n k} (H : Witness B)

def row : Label → B.V → Prop
  | .a => B.U false
  | .b => B.U true
  | .u => outer B.K B.U H.z
  | .w => outer B.K B.U H.w
  | .nil => fun _ => False

def footprint (s : Site) : FloorV B B → Prop :=
  Sum.elim (Sum.elim (row H (left s)) (row H (right s)))
    (fun i => s = .s4 ∧ row H .w (B.x i))

private theorem independent_row (l : Label) : Independent B.K (row H l) := by
  obtain ⟨tf, _, ind, _⟩ := triangle_iff.mp B.good.2.1
  have base := (graph_host_iff.mp B.good.1).1
  have aux (v : B.V) : Independent B.K (outer B.K B.U v) :=
    fun a b ha hb ab => tf v a b trivial trivial trivial ha.1 ab (base.symm v b hb.1)
  cases l
  · exact ind false
  · exact ind true
  · exact aux H.z
  · exact aux H.w
  · exact fun _ _ h => False.elim h

private theorem distinct_rows (l r : Label) (ne : l ≠ r) : Apart (row H l) (row H r) := by
  have ab := (triangle_iff.mp B.good.2.1).2.2.2 false true (by decide)
  have uw := H.sep
  intro a
  cases l <;> cases r <;> simp only [row] <;> intro hl hr <;>
    first | exact ne rfl | exact hl | exact hr | exact ab a hl hr | exact ab a hr hl
          | exact uw a hl hr | exact uw a hr hl | exact hl.2.1 hr
          | exact hl.2.2 hr | exact hr.2.1 hl | exact hr.2.2 hl

private theorem no_mate (s : Site) (i : Fin k) (l : row H (left s) (B.x i))
    (r : row H (right s) (B.x i)) : False := by
  cases s <;> first | exact l | exact r | exact B.free i false l | exact B.free i true l
                    | exact B.free i false r | exact B.free i true r

theorem footprint_ind (s : Site) :
    Independent (field B.K B.K B.x B.x) (footprint H s) := by
  apply (independent_iff _).mpr
  refine ⟨fun _ _ _ _ h => h, (independent_iff _).mpr
    ⟨independent_row H (right s), independent_row H (left s), ?_⟩, ?_⟩
  · rintro b hb a ha ⟨i, rfl, rfl⟩
    exact no_mate H s i ha hb
  · intro i hit
    have hi : s = .s4 ∧ row H .w (B.x i) := hit
    obtain ⟨rfl, hw⟩ := hi
    rintro (a|b) h
    · exact False.elim h
    · exact independent_row H .w (B.x i) b hw h

theorem footprint_sep (s t : Site) (st : link s t) : Apart (footprint H s) (footprint H t) := by
  obtain ⟨dl, dr⟩ := diff s t st
  rintro ((a|b)|i) hs ht
  · exact distinct_rows H _ _ dl a hs ht
  · exact distinct_rows H _ _ dr b hs ht
  · have a : s = .s4 ∧ row H .w (B.x i) := hs
    have b : t = .s4 ∧ row H .w (B.x i) := ht
    exact dl (congrArg left (a.1.trans b.1.symm))

def floorList (B : Block p n k) : Enumeration (FloorV B B) :=
  (B.d.sum B.d).sum (indices k)

def output := graph (field B.K B.K B.x B.x) link (footprint H)

theorem output_shape : Host (output H) ∧ TriangleFreeOn (output H) allV := by
  have g := (graph_host_iff.mp B.good.1).1
  have f := (triangle_iff.mp B.good.2.1).1
  obtain ⟨hg, tf⟩ := field_shape g g f f B.inj B.inj B.ind B.ind
  exact ⟨graph_host hg shape.1, triangle_iff.mpr
    ⟨tf, shape.2, footprint_ind H, footprint_sep H⟩⟩

theorem output_order (B : Block p n k) :
    ((floorList B).sum sites).card allV = 2*n+k+7 := by
  unfold floorList
  rw [Enumeration.card_sum, Enumeration.card_sum, Enumeration.card_sum]
  change B.d.card allV + B.d.card allV + (indices k).card allV + sites.card allV = _
  rw [card_indices, sites_size]
  have := block_order B
  omega

end Erdos151.RamseyRelative.Gap.Round107
