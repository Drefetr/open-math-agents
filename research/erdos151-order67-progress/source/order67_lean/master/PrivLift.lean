import order67_lean.master.PrivCounts

/-! Lifting the two independence bounds to the labelled instance.
If a chosen side contributes a missed vertex, that vertex uses no masks.
The chosen untouched rows together with the touched rows fit in N. -/
namespace Erdos151.Order67.Master.Priv
open Reduction Exterior41 Private41
open scoped Classical
namespace Sorted
variable {F : Host} {R N : Set67} {p q : V} {k : Nat} {g n : Nat → V}
variable (b : Sorted F R N p q k g n)
include b

theorem alphaLimit (s : Nat) (S T : List Nat) (need : Need s S T)
    (free : ∀ a ∈ S, ∀ c ∈ S, a < c → value F R g n (atom a c) = false)
    (miss : ∀ a ∈ S, ∀ i ∈ T, value F R g n (atom a (10+i)) = false) : False := by
  obtain ⟨sn,tn,sp,tp,big⟩ := need
  simp only [List.all_eq_true,decide_eq_true_eq] at sp tp
  have sd (a) (h : a ∈ S) := (sp a h).1
  let w := if s = 0 then p else q
  have wr : R w := by unfold w; split; exact b.left; exact b.right
  have wz : into F N w = 0 := by unfold w; split; exact b.mp; exact b.mq
  have wn : ¬image g S w := by
    intro h
    have t := (b.cols.sub sd h).2
    unfold w at t
    split at t
    · exact t.1 rfl
    · exact t.2 rfl
  let U := fun y => image g S y ∨ (s < 2 ∧ y = w)
  have sub (y) (h : U y) : R y := h.elim (fun t => (b.cols.sub sd t).1)
    (fun t => t.2.symm ▸ wr)
  have low : S.length + (if s < 2 then 1 else 0) ≤ count U := by
    rw [← b.cols.card sn sd]
    split
    · rename_i t
      exact count_lt (S := image g S) (T := U) (fun _ h => .inl h)
        (v := w) (.inr ⟨t,rfl⟩) wn
    · exact count_mono (fun _ h => .inl h)
  have clear (a) (ha : a ∈ S) (c) (hc : c ∈ S) (ac : a < c) : ¬F.adj (g a) (g c) := by
    intro e
    have t := (linked (F := F) (R := R) (n := n)
      (sd a ha) (sd c hc) (Nat.ne_of_lt ac)).mpr e
    rw [free a ha c hc ac] at t
    contradiction
  have noW (x) (h : image g S x) (small : s < 2) : ¬F.adj w x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have z := (sp a ha).2 small
    unfold w
    split
    · rename_i e
      exact fun h => z (((b.west (sd _ ha)).mp h).trans e.symm)
    · exact fun h => z (((b.east (sd _ ha)).mp h).trans (by omega))
  have ind : Independent F U := by
    rintro x y (hx|⟨l,rfl⟩) (hy|⟨t,rfl⟩)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
      rcases Nat.lt_trichotomy a c with lt|rfl|gt
      · exact clear a ha c hc lt
      · exact F.loopless _
      · exact fun e => clear c hc a ha gt (F.symm e)
    · exact fun e => noW _ hx t (F.symm e)
    · exact noW _ hy l
    · exact F.loopless _
  have a := b.alpha U sub ind
  have u := b.touch U sub ind
  have dis := count_disjoint_le (S := image n T)
    (T := fun i => N i ∧ ∃ z, U z ∧ F.adj i z) (U := N)
    (fun _ h => b.rows.sub tp h) (fun _ h => h.1) (by
      rintro x hx ⟨nx,y,(hy|⟨_,rfl⟩),e⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
        have t := (contact (R := R) (sd v hv) (tp i hi)).mpr (F.symm e)
        rw [miss v hv i hi] at t
        contradiction
      · exact off wz nx e)
  rw [b.rows.card tn tp,b.masks] at dis
  omega

theorem diagram : Diagram (value F R g n) k := by
  refine ⟨signed_neg _,b.counts,?_,fun _ _ => b.apart,fun _ _ => b.ordered,b.alphaLimit⟩
  intro a d c ad dc hc x y z
  exact b.tf _ _ _ ⟨(link ad (Nat.lt_trans dc hc)).mp x,(link dc hc).mp z,
    F.symm ((link (Nat.lt_trans ad dc) hc).mp y)⟩

end Sorted
end Erdos151.Order67.Master.Priv
