import Fifteen
import Prepare

/-! Replace the exposed edge by fifteen sites, as in 54 §2. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four

-- The private refill arguments of 59/PortBound, now used for just one block.
section
variable {α : Type} {d : Enumeration α} {P : α → α → Prop} {A : Bool → α → Prop}
    {p : Nat} {I : α → Prop} {z : α}

private theorem refill68_zero (h : Good (d.sum ends) p (graph P pair A))
    (hi : Independent P I) : d.card I ≤ p := by
  have v := cap_iff.mp h.2.2 (fun _ => False) I
    (by intro _ _ k; contradiction) hi (by intro _ k; contradiction)
  exact Nat.le_trans (Nat.le_add_right _ _) v

private theorem refill68_one (h : Good (d.sum ends) p (graph P pair A))
    (hi : Independent P I) (i : Bool) (miss : Apart I (A i)) : d.card I + 1 ≤ p := by
  have v := cap_iff.mp h.2.2 (fun j => j = i) I
    (by rintro _ _ rfl rfl; exact fun ne => ne rfl) hi
    (by intro j hj; subst j; exact miss)
  have size : ends.card (fun j => j = i) = 1 := by
    cases i <;> simp [Enumeration.card, ends]
  rwa [size] at v

/-- Insert the auxiliary point and the opposite endpoint of the exposed edge. -/
private theorem refill68_two (h : Good (d.sum ends) p (graph P pair A))
    (hi : Independent P I) (hz : ∃ i, A i z)
    (mf : Apart I (A false)) (mt : Apart I (A true)) (mz : Apart I (outer P A z)) :
    d.card I + 2 ≤ p := by
  obtain ⟨i, row⟩ := hz
  have miss (b : Bool) : Apart I (A b) := by cases b; exact mf; exact mt
  have free := (graph_host_iff.mp h.1).1
  have ins := ind_insert free.symm z (free.irr z) hi
    (fun x hx k => mz x hx ⟨k, mf x hx, mt x hx⟩)
  have sep : Apart (DegreeThree.Insert z I) (A (!i)) := by
    rintro x (rfl|hx)
    · exact (triangle_iff.mp h.2.1).2.2.2 i (!i) (by cases i <;> decide) _ row
    · exact miss _ x hx
  have v := refill68_one h ins _ sep
  rw [d.counts z I (fun iz => miss i z iz row)] at v
  exact v

end

section
variable {q n k : Nat}

/-- The two outer rows are taken off the union of the endpoint rows. -/
def classRow (B : Block q n k) (w : Witness B) : SiteClass → B.V → Prop
  | .p => B.U false
  | .q => B.U true
  | .r => outer B.K B.U w.z
  | .s => outer B.K B.U w.w
  | .solo => fun _ => False

def fifteenRows (B : Block q n k) (w : Witness B) (i : Fin 15) : B.V → Prop :=
  classRow B w (siteClass i)

private theorem class_free (B : Block q n k) (w : Witness B) (a : SiteClass) :
    Independent B.K (classRow B w a) := by
  have hk := (graph_host_iff.mp B.good.1).1
  obtain ⟨tf, _, ind, _⟩ := triangle_iff.mp B.good.2.1
  have sub (v : B.V) : Independent B.K (outer B.K B.U v) :=
    fun x y vx vy xy => tf v x y trivial trivial trivial vx.1 xy (hk.symm v y vy.1)
  cases a with
  | p => exact ind false
  | q => exact ind true
  | r => exact sub w.z
  | s => exact sub w.w
  | solo => exact fun _ _ h _ _ => h

set_option maxHeartbeats 800000 in
private theorem class_apart (B : Block q n k) (w : Witness B)
    (a b : SiteClass) (ne : a ≠ b) : Apart (classRow B w a) (classRow B w b) := by
  have rev {A C : B.V → Prop} (h : Apart A C) : Apart C A := fun x c u => h x u c
  have offRow (v : B.V) (i : Bool) : Apart (outer B.K B.U v) (B.U i) := by
    intro x hx hit
    cases i
    · exact hx.2.1 hit
    · exact hx.2.2 hit
  have endsApart := (triangle_iff.mp B.good.2.1).2.2.2 false true (by decide)
  cases a <;> cases b <;>
    first | exact (ne rfl).elim
          | exact endsApart | exact rev endsApart | exact w.sep | exact rev w.sep
          | exact offRow w.z false | exact offRow w.z true
          | exact offRow w.w false | exact offRow w.w true
          | exact rev (offRow w.z false) | exact rev (offRow w.z true)
          | exact rev (offRow w.w false) | exact rev (offRow w.w true)
          | exact fun _ h _ => h | exact fun _ _ h => h

/-- Hitting a row removes its entire class. Recover an endpoint if its
row is missed, and also a witness if both endpoints and its outer row
are missed. No comparison of the endpoints seeing the witnesses is used. -/
private theorem fifteen_bound (B : Block q n k) (w : Witness B)
    (S : Fin 15 → Prop) (I : B.V → Prop) (s : Independent fifteenLink S)
    (ii : Independent B.K I) (away : ∀ i, S i → Apart I (fifteenRows B w i)) :
    B.d.card I + (indices 15).card S ≤ q + 3 := by
  have blocked (a : SiteClass) (hit : ¬ Apart I (classRow B w a)) : OmitsClass S a := by
    intro i si eq
    have dis : Apart I (classRow B w (siteClass i)) := away i si
    rw [eq] at dis
    exact hit dis
  obtain ⟨body, noP, noQ, noRS, full⟩ := fifteen_caps S s
  by_cases u : Apart I (B.U false)
  · have one := refill68_one B.good ii false u
    by_cases v : Apart I (B.U true)
    · by_cases r : Apart I (outer B.K B.U w.z)
      · have two := refill68_two B.good ii w.hz u v r
        omega
      · by_cases t : Apart I (outer B.K B.U w.w)
        · have two := refill68_two B.good ii w.hw u v t
          omega
        · have small := noRS (blocked .r r) (blocked .s t)
          omega
    · have small := noQ (blocked .q v)
      omega
  · by_cases v : Apart I (B.U true)
    · have one := refill68_one B.good ii true v
      have small := noP (blocked .p u)
      omega
    · have zero := refill68_zero B.good ii
      have small := body (blocked .p u) (blocked .q v)
      omega

private theorem fifteen_square {α : Type} (K : α → α → Prop) (R : Fin 15 → α → Prop) :
    Square (graph K fifteenLink R) :=
  ⟨.inr 7, .inr 0, .inr 1, .inr 11, rfl, rfl, rfl, rfl,
    (fun e => (show (7 : Fin 15) ≠ 11 by decide) (Sum.inr.inj e)),
    (fun e => (show (0 : Fin 15) ≠ 1 by decide) (Sum.inr.inj e))⟩

/-- The local replacement preserves the exterior and supplies the square
p₀, 0, q₀, 1. The k anchors of the input block are unused. -/
theorem thirteen_block (B : Block q n k) (w : Witness B) : WithSquare (q+3) (n+13) := by
  have hk := (graph_host_iff.mp B.good.1).1
  have tf := (triangle_iff.mp B.good.2.1).1
  have good : Good (B.d.sum (indices 15)) (q+3) (graph B.K fifteenLink (fifteenRows B w)) :=
    ⟨graph_host hk fifteen_shape.1,
      triangle_iff.mpr ⟨tf, fifteen_shape.2, fun i => class_free B w (siteClass i),
        fun i j ij => class_apart B w (siteClass i) (siteClass j) (fifteen_classes i j ij)⟩,
      cap_iff.mpr (fifteen_bound B w)⟩
  refine ⟨_, _, _, good, ?_, fifteen_square _ _⟩
  rw [Enumeration.card_sum]
  change B.d.card allV + (indices 15).card allV = n + 13
  rw [card_indices]
  have size := block_order B
  omega

end

/-- Three units of independence buy thirteen vertices at every rank from three. -/
theorem thirteen_gap {q : Nat} (hq : 3 ≤ q) : M q + 13 ≤ M (q+3) := by
  obtain ⟨B, ⟨w⟩⟩ := second_block (q := q) (k := 0) hq (Nat.zero_le _)
  exact realized_iff.mp (forget_square (thirteen_block B w))

/-- For smaller orders one may change the graph before trimming. -/
theorem thirteen_repair {q n : Nat} (hq : 3 ≤ q) (h : Realized q n) :
    Realized (q+3) (n+13) := by
  apply realized_iff.mpr
  have le := realized_iff.mp h
  have gap := thirteen_gap hq
  omega

end Erdos151.RamseyRelative.Gap
