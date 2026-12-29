import Gap

/-! The two-block comparison after the matched vertices have been refilled.
The proof uses the special outer-row hypotheses only on the two triples. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four

theorem port_shape : Host link ∧ TriangleFreeOn link allV := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; cases i <;> cases j <;> decide
  · intro i; cases i <;> decide
  · intro i j k _ _ _
    cases i <;> cases j <;> cases k <;> decide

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

/-- Charge ab to the first block and cd to the second. Selecting e or f
allows both charges. Three charges force either ade or bcf. -/
private theorem account {S : Port → Prop} (s : Independent link S)
    {i j p q : Nat} (ip : i ≤ p) (jq : j ≤ q)
    (ab : S .a ∨ S .b → i+1 ≤ p) (cd : S .c ∨ S .d → j+1 ≤ q)
    (ef : S .e ∨ S .f → i+1 ≤ p ∧ j+1 ≤ q)
    (ade : S .a → S .d → S .e → j+2 ≤ q)
    (bcf : S .b → S .c → S .f → j+2 ≤ q) :
    i + j + sites.card S ≤ p + q := by
  have size : sites.card S = tag S .a + (tag S .b + (tag S .c + (tag S .d +
      (tag S .e + (tag S .f + 0))))) := rfl
  have unit (x y : Port) (xy : link x y) : tag S x + tag S y ≤ 1 := by
    by_cases hx : S x
    · simp [tag, hx, (show ¬ S y from fun hy => s x y hx hy xy)]
    · by_cases hy : S y <;> simp [tag, hx, hy]
  have empty (x y : Port) (h : ¬ (S x ∨ S y)) : tag S x + tag S y = 0 := by
    simp [tag, (show ¬ S x from fun hx => h (.inl hx)), (show ¬ S y from fun hy => h (.inr hy))]
  have u := unit .a .b rfl
  have v := unit .c .d rfl
  have w := unit .e .f rfl
  by_cases last : S .e ∨ S .f
  · obtain ⟨first, second⟩ := ef last
    by_cases small : sites.card S ≤ 2
    · omega
    have x : S .a ∨ S .b := Classical.byContradiction fun n => by
      have := empty _ _ n
      omega
    have y : S .c ∨ S .d := Classical.byContradiction fun n => by
      have := empty _ _ n
      omega
    have two : j+2 ≤ q := by
      rcases x with a | b
      · exact ade a (y.resolve_left (fun c => s .a .c a c rfl))
          (last.resolve_right (fun f => s .a .f a f rfl))
      · exact bcf b (y.resolve_right (fun d => s .b .d b d rfl))
          (last.resolve_left (fun e => s .b .e b e rfl))
    omega
  · have := empty _ _ last
    have first : i + (tag S .a + tag S .b) ≤ p := by
      by_cases x : S .a ∨ S .b
      · exact Nat.le_trans (Nat.add_le_add_left u i) (ab x)
      · rw [empty _ _ x, Nat.add_zero]; exact ip
    have second : j + (tag S .c + tag S .d) ≤ q := by
      by_cases y : S .c ∨ S .d
      · exact Nat.le_trans (Nat.add_le_add_left v j) (cd y)
      · rw [empty _ _ y, Nat.add_zero]; exact jq
    omega

theorem port_bound {α β : Type} {d : Enumeration α} {e : Enumeration β}
    {P : α → α → Prop} {Q : β → β → Prop}
    {A : Bool → α → Prop} {C : Bool → β → Prop} {p q : Nat} {z w : β}
    (hp : Good (d.sum ends) p (graph P pair A)) (hq : Good (e.sum ends) q (graph Q pair C))
    (hz : ∃ i, C i z) (hw : ∃ i, C i w)
    {S : Port → Prop} {I : α → Prop} {J : β → Prop}
    (s : Independent link S) (hi : Independent P I) (hj : Independent Q J)
    (ma : S .a ∨ S .e → Apart I (A false)) (mb : S .b ∨ S .f → Apart I (A true))
    (mc : S .c ∨ S .e → Apart J (C false)) (md : S .d ∨ S .f → Apart J (C true))
    (mr : S .a → S .d → Apart J (outer Q C z)) (ms : S .b → S .c → Apart J (outer Q C w)) :
    d.card I + e.card J + sites.card S ≤ p + q := by
  refine account s (gain_zero hp hi) (gain_zero hq hj) ?_ ?_ ?_ ?_ ?_
  · rintro (a|b)
    · exact gain_one hp hi false (ma (.inl a))
    · exact gain_one hp hi true (mb (.inl b))
  · rintro (c|d)
    · exact gain_one hq hj false (mc (.inl c))
    · exact gain_one hq hj true (md (.inl d))
  · rintro (e|f)
    · exact ⟨gain_one hp hi false (ma (.inr e)), gain_one hq hj false (mc (.inr e))⟩
    · exact ⟨gain_one hp hi true (mb (.inr f)), gain_one hq hj true (md (.inr f))⟩
  · exact fun a d e => gain_two hq hj hz (mc (.inr e)) (md (.inl d)) (mr a d)
  · exact fun b c f => gain_two hq hj hw (mc (.inl c)) (md (.inr f)) (ms b c)

end Erdos151.RamseyRelative.Gap
