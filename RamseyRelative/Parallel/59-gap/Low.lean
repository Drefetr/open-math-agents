import Counting

/-! Low-degree input graphs. Recurse on induced subsets with the original
enumeration, so both the independence cap and all costs refer to one count. -/

namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop}

private theorem unique_card (d : Enumeration α) (A : α → Prop)
    (single : ∀ x y, A x → A y → x = y) : d.card A ≤ 1 := by
  by_cases h : ∃ x, A x
  · obtain ⟨x, hx⟩ := h
    have bound := d.mono A (DegreeThree.Insert x (fun _ => False))
      (fun y hy => Or.inl (single y x hy hx))
    rw [d.counts _ _ (fun h => h), card_empty] at bound
    exact bound
  · have bound := d.mono A (fun _ => False) (fun x hx => h ⟨x, hx⟩)
    rw [card_empty] at bound
    omega

private theorem low_subset (g : Host Q) (tf : TriangleFreeOn Q allV)
    (low : ∀ v, d.card (Q v) ≤ 2) (q : Nat) (S : α → Prop)
    (cap : Capped Q d.card q S) : 2 * d.card S ≤ 5 * q := by
  induction q using Nat.strongRecOn generalizing S with
  | ind q ih =>
    -- Even the empty remainder can return the chosen vertices.
    -- This rules out a singleton at cap zero and a pair at caps zero and one.
    have pay (B : α → Prop) (k : Nat) (pos : 0 < k) (cost : 2 * d.card B ≤ 5 * k)
        (back : ∀ I, Inside I (fun z => S z ∧ ¬ B z) → Independent Q I →
          d.card I + k ≤ q) : 2 * d.card S ≤ 5 * q := by
      let R := fun z => S z ∧ ¬ B z
      have fit := back (fun _ => False) (fun _ h => h.elim) (fun _ _ h => h.elim)
      rw [card_empty] at fit
      have rem : Capped Q d.card (q-k) R := by
        intro I sub ind
        have := back I sub ind
        omega
      have recBound := ih (q-k) (by omega) R rem
      have cover : Inside S (BothRows B R) := by
        intro z hz
        by_cases bz : B z
        · exact .inl bz
        · exact .inr ⟨hz, bz⟩
      have total := Nat.le_trans (d.mono _ _ cover) (d.union_le B R)
      omega
    by_cases two : ∃ v x y, S v ∧ S x ∧ S y ∧ Q v x ∧ Q v y ∧ x ≠ y
    · obtain ⟨v, x, y, _, sx, sy, vx, vy, ne⟩ := two
      let N := fun z => DegreeThree.Insert z (Q z)
      have size (z : α) : d.card (N z) ≤ 3 := by
        unfold N
        rw [d.counts _ _ (g.irr z)]
        exact Nat.succ_le_succ (low z)
      have both := overlap_card d (N x) (N y) v (.inr (g.symm _ _ vx)) (.inr (g.symm _ _ vy))
      apply pay (BothRows (N x) (N y)) 2 (by decide) (by
        have := size x
        have := size y
        omega)
      intro I sub ind
      have nx : ¬ I x := fun h => (sub x h).2 (.inl (.inl rfl))
      have ny : ¬ I y := fun h => (sub y h).2 (.inr (.inl rfl))
      have iy := ind_insert g.symm y (g.irr y) ind
        (fun z hz yz => (sub z hz).2 (.inr (.inr yz)))
      have ixy := ind_insert g.symm x (g.irr x) iy (by
        rintro z (rfl|hz) xz
        · exact tf v x z trivial trivial trivial vx xz (g.symm _ _ vy)
        · exact (sub z hz).2 (.inl (.inr xz)))
      have bound := cap _ (by
        rintro z (rfl|rfl|hz)
        · exact sx
        · exact sy
        · exact (sub z hz).1) ixy
      rw [d.counts x _ (fun h => h.elim ne nx), d.counts y _ ny] at bound
      exact bound
    · by_cases nonempty : ∃ x, S x
      · obtain ⟨x, sx⟩ := nonempty
        let T := fun z => S z ∧ Q x z
        have small := unique_card d T (by
          intro y z hy hz
          exact Classical.byContradiction (fun ne =>
            two ⟨x, y, z, sx, hy.1, hz.1, hy.2, hz.2, ne⟩))
        apply pay (DegreeThree.Insert x T) 1 (by decide) (by
          rw [d.counts x _ (fun h => g.irr x h.2)]
          omega)
        intro I sub ind
        have ix := ind_insert g.symm x (g.irr x) ind
          (fun z hz xz => (sub z hz).2 (.inr ⟨(sub z hz).1, xz⟩))
        have bound := cap _ (by
          rintro z (rfl|hz)
          · exact sx
          · exact (sub z hz).1) ix
        rw [d.counts x _ (fun h => (sub x h).2 (.inl rfl))] at bound
        exact bound
      · have empty := d.mono S (fun _ => False) (fun x hx => nonempty ⟨x, hx⟩)
        rw [card_empty] at empty
        omega

/-- Every finite triangle-free graph of maximum degree at most two and
independence at most q has order at most 5q/2, including the empty case. -/
theorem low_bound {α : Type} {d : Enumeration α} {q : Nat} {Q : α → α → Prop}
    (h : Good d q Q) (low : ∀ v, d.card (Q v) ≤ 2) : 2 * d.card allV ≤ 5 * q :=
  low_subset h.1 h.2.1 low q allV h.2.2

end Erdos151.RamseyRelative.Gap
