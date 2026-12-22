import order67_lean.master.Cut31Omit

/-! A released spoke may be omitted from both comparison graphs. -/
namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 LowerPrices Omit
open scoped Classical
set_option maxRecDepth 8192
open private retain retain_count internal_mass from order67_lean.master.Omit
open private released from order67_lean.master.Cut31Omit

variable {G : Host} {S : Set67} {x : V} {c : Paint}

theorem trim_spoke (k : K4Free G) (stop : NoSigning G) (size : degree (marked G) x = 5)
    {w y : V} (hw : (marked G).adj x w) (missing : ¬ S w)
    (hy : (inherited G S).adj x y) (good : Good (inherited G S) c) :
    ∃ D, Trim.Valid G S D c ∧ mass D S S + 2 ≤ mass (marked G) S S := by
  obtain ⟨v,hv,free⟩ := released k stop size hw missing hy good
  let A : Finset Edge := {Omit.key x v}
  let Q := inherited G S
  let D := retain Q A
  have inc : A ⊆ edgeSet Q := by
    apply Finset.singleton_subset_iff.mpr
    apply Finset.mem_filter.mpr
    have neq : v ≠ x := fun h => Q.loopless x (h ▸ hv)
    refine ⟨Finset.mem_univ _,?_⟩
    unfold Omit.key
    split
    · next h => exact ⟨hv,h⟩
    next h => exact ⟨Q.symm hv,lt_of_le_of_ne (le_of_not_gt h) neq⟩
  refine ⟨D,⟨fun _ _ h => h.1.1,good.1,?_⟩,?_⟩
  · have pair {i j t : V} (tri : Tri Q i j t) (mem : Omit.key i j ∈ A) (b : Bool) :
        (D.adj j t ∧ c j t = b) ∨ (D.adj t i ∧ c t i = b) := by
      have ne : c j t ≠ c t i := by
        have eq : Omit.key i j = Omit.key x v := Finset.mem_singleton.mp mem
        rcases key_eq eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact free t tri
        rw [good.1 j t,good.1 t i]
        exact Ne.symm (free t ⟨Q.symm tri.1,Q.symm tri.2.2,Q.symm tri.2.1⟩)
      have keep1 : D.adj j t := by
        refine ⟨tri.2.1,fun bad => ?_⟩
        rcases key_eq ((Finset.mem_singleton.mp mem).trans (Finset.mem_singleton.mp bad).symm)
          with ⟨h,_⟩|⟨h,_⟩
        · exact Q.loopless j (h ▸ tri.1)
        exact Q.loopless t (h ▸ tri.2.2)
      have keep2 : D.adj t i := by
        refine ⟨tri.2.2,fun bad => ?_⟩
        rcases key_eq ((Finset.mem_singleton.mp mem).trans (Finset.mem_singleton.mp bad).symm)
          with ⟨h,_⟩|⟨_,h⟩
        · exact Q.loopless t (h ▸ tri.2.2)
        exact Q.loopless t (h ▸ tri.2.1)
      have eq : c j t = b ∨ c t i = b :=
        (show ∀ i j d : Bool, i ≠ j → i = d ∨ j = d by decide) _ _ _ ne
      exact eq.imp (fun e => ⟨keep1,e⟩) (fun e => ⟨keep2,e⟩)
    intro i j t si sj st tri b
    have inside : Tri Q i j t :=
      ⟨⟨tri.mark,si,sj⟩,⟨tri.rotate.mark,sj,st⟩,⟨tri.rotate.rotate.mark,st,si⟩⟩
    by_cases ij : Omit.key i j ∈ A
    · exact .inr (pair inside ij b)
    by_cases jt : Omit.key j t ∈ A
    · rcases pair inside.rotate jt b with a|a
      · exact .inr (.inr a)
      exact .inl a
    by_cases ti : Omit.key t i ∈ A
    · rcases pair inside.rotate.rotate ti b with a|a
      · exact .inl a
      exact .inr (.inl a)
    rcases (Trim.untrimmed good).both i j t si sj st tri b with a|a|a
    · exact .inl ⟨⟨inside.1,ij⟩,a.2⟩
    · exact .inr (.inl ⟨⟨inside.2.1,jt⟩,a.2⟩)
    exact .inr (.inr ⟨⟨inside.2.2,ti⟩,a.2⟩)
  have bill := retain_count A inc
  have card : A.card = 1 := Finset.card_singleton _
  rw [← inherited_mass_eq,internal_mass (inherited G S) S (fun e => e.2),
    internal_mass D S (fun e => e.1.2)]
  unfold D Q at *
  omega

end Erdos151.Order67.Master.Cut31
