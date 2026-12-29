import Rows107

/-! The cap and order on the very same graph, then the balanced
Ramsey comparison using the internally attained maxima of 59. -/
namespace Erdos151.RamseyRelative.Gap.Round107
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Four (outer pair ends)
open Erdos151.RamseyRelative.Direct (Enumeration)

-- Restore zero, one or two points as in 59-gap/PortBound.lean.
section
variable {α : Type} {d : Enumeration α} {P : α → α → Prop} {A : Bool → α → Prop}
    {p : Nat} {I : α → Prop} {z : α}

private theorem gain_zero (h : Good (d.sum ends) p (graph P pair A))
    (hi : Independent P I) : d.card I ≤ p := by
  have v := cap_iff.mp h.2.2 (fun _ => False) I
    (by intro _ _ k; contradiction) hi (by intro _ k; contradiction)
  exact Nat.le_trans (Nat.le_add_right _ _) v

private theorem gain_one (h : Good (d.sum ends) p (graph P pair A))
    (hi : Independent P I) (i : Bool) (miss : Apart I (A i)) : d.card I + 1 ≤ p := by
  have v := cap_iff.mp h.2.2 (fun j => j = i) I
    (by rintro _ _ rfl rfl; exact fun ne => ne rfl) hi
    (by intro j hj; subst j; exact miss)
  have size : ends.card (fun j => j = i) = 1 := by
    cases i <;> simp [Enumeration.card, ends]
  rwa [size] at v

/-- Insert the auxiliary point and the opposite endpoint of the exposed edge. -/
private theorem gain_two (h : Good (d.sum ends) p (graph P pair A))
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
  have v := gain_one h ins _ sep
  rw [d.counts z I (fun iz => miss i z iz row)] at v
  exact v

end


variable {p n k : Nat} {B : Block p n k} (H : Witness B)

private theorem charge (S : Site → Prop) (col : Site → Label) (extra : Prop)
    {I : B.V → Prop} (hi : Independent B.K I)
    (a : seen S col .a → Apart I (row H .a)) (b : seen S col .b → Apart I (row H .b))
    (bonus : extra → Apart I (row H .u) ∨ Apart I (row H .w)) :
    B.d.card I + score S col extra ≤ p := by
  unfold score
  split
  · rename_i h
    split
    · rename_i two
      rcases bonus two.2.2 with u|w
      · exact gain_two B.good hi H.hz (a two.1) (b two.2.1) u
      · exact gain_two B.good hi H.hw (a two.1) (b two.2.1) w
    · rcases h with ha|hb
      · exact gain_one B.good hi false (a ha)
      · exact gain_one B.good hi true (b hb)
  · exact gain_zero B.good hi

private theorem floor_bound (S : Site → Prop) (U : FloorV B B → Prop)
    (selected : Independent link S) (ind : Independent (field B.K B.K B.x B.x) U)
    (away : ∀ s, S s → Apart U (footprint H s)) :
    (floorList B).card U + sites.card S ≤ 2*p+1 := by
  let guard := S .s4 ∧ seen S right .w
  let prefer := sites.card S ≤ 1 + score S left (common S) + score S right guard
  have host := (graph_host_iff.mp B.good.1).1
  obtain ⟨I, J, hi, hj, size, l, r⟩ :=
    directed_refill prefer B.d B.d (indices k) host host B.inj B.inj B.ind B.ind ind
  have oldL {v : Label} (h : seen S left v) (a : B.V)
      (ha : U (.inl (.inl a))) : ¬ row H v a := by
    obtain ⟨s, hs, rfl⟩ := h
    exact away s hs (.inl (.inl a)) ha
  have oldR {v : Label} (h : seen S right v) (a : B.V)
      (ha : U (.inl (.inr a))) : ¬ row H v a := by
    obtain ⟨s, hs, rfl⟩ := h
    exact away s hs (.inl (.inr a)) ha
  have endL (v : Label) (free : ∀ i, ¬ row H v (B.x i))
      (h : seen S left v) : Apart I (row H v) := by
    intro a ha
    rcases l a ha with old|⟨i, rfl, _⟩
    · exact oldL h a old
    · exact free i
  have endR (v : Label) (free : ∀ i, ¬ row H v (B.x i))
      (h : seen S right v) : Apart J (row H v) := by
    intro a ha
    rcases r a ha with old|⟨i, rfl, _⟩
    · exact oldR h a old
    · exact free i
  have keepL (v : Label) (h : seen S left v ∧ seen S right v)
      (pr : prefer) : Apart I (row H v) := by
    intro a ha
    rcases l a ha with old|⟨i, rfl, _, used⟩
    · exact oldL h.1 a old
    · exact oldR h.2 _ (used pr)
  have keepR (v : Label) (h : seen S left v ∧ seen S right v)
      (pr : ¬ prefer) : Apart J (row H v) := by
    intro a ha
    rcases r a ha with old|⟨i, rfl, _, used⟩
    · exact oldR h.2 a old
    · exact oldL h.1 _ (used pr)
  -- This miss is independent of the direction of every refill.
  have blocked (h : guard) : Apart J (row H .w) := by
    intro a ha
    rcases r a ha with old|⟨i, rfl, used, _⟩
    · exact oldR h.2 a old
    · exact fun hit => away .s4 h.1 (.inr i) used ⟨rfl, hit⟩
  have payL := fun (extra : Prop) => charge H S left extra hi
    (endL .a (fun i => B.free i false)) (endL .b (fun i => B.free i true))
  have payR := fun (extra : Prop) => charge H S right extra hj
    (endR .a (fun i => B.free i false)) (endR .b (fun i => B.free i true))
  unfold floorList
  rw [← size]
  by_cases pr : prefer
  · have a := payL (common S) (fun h => Or.imp (fun t => keepL .u t pr)
      (fun t => keepL .w t pr) h)
    have b := payR guard (fun h => .inr (blocked h))
    unfold prefer at pr
    omega
  · have a := payL False (fun h => h.elim)
    have b := payR (common S ∨ guard) (by
      rintro ((u|w)|four)
      · exact .inl (keepR .u u pr)
      · exact .inr (keepR .w w pr)
      · exact .inr (blocked four))
    have upper := (table S selected).resolve_left pr
    unfold guard at b
    omega

theorem output_good :
    Good ((floorList B).sum sites) (2*p+1) (output H) :=
  ⟨(output_shape H).1, (output_shape H).2, cap_iff.mpr (floor_bound H)⟩

/-- Reusable with any witnessed block, including a shortened list. -/
theorem doubled (B : Block p n k) (H : Witness B) :
    2*n + k + 7 ≤ M (2*p+1) :=
  realized_iff.mp ⟨_, _, _, output_good H, output_order B⟩

/-- No gap, degree, host, or supplied graph assumptions. -/
theorem balanced_gain (hp : 3 ≤ p) : 2*M p + p + 6 ≤ M (2*p+1) := by
  obtain ⟨A, ⟨W⟩⟩ := second_block hp (k := p-1) (by omega)
  have := doubled A W
  omega

theorem no_residual (hp : 3 ≤ p) (eq : M (2*p+1) = 2*M p + p + 5) : False := by
  have := balanced_gain hp
  omega

#check output_good
#print axioms output_good
#check doubled
#print axioms doubled
#check balanced_gain
#print axioms balanced_gain
#check no_residual
#print axioms no_residual

end Erdos151.RamseyRelative.Gap.Round107
