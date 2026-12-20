import order67_lean.hall27.Eleven

/-! A local test on a chosen subfamily of private groups at ten anchors.
It uses only W and the chosen groups, even for the charge constraints.
The independent-subset demands are on at most two groups at a time. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

def avoids (F : Host) (C D : Set67) : Prop := ∀ i j, C i → D j → ¬ F.adj i j

structure Trial (F : Host) (I W : Set67) (B : V → Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 3
  separate : ∀ x, I x → ∀ y, B x y → ¬ W y
  unique : ∀ x z, I x → I z → ∀ y, B x y → B z y → x = z
  indep : ∀ x, I x → Independent F (B x)
  single : ∀ x, I x → ∀ C X : Set67, (∀ t, C t → B x t) → (∀ t, X t → W t) →
    Independent F X → avoids F C X → count C + count X ≤ 4
  demand : ∀ x z, I x → I z → x ≠ z → ∀ C D X : Set67,
    (∀ t, C t → B x t) → (∀ t, D t → B z t) → (∀ t, X t → W t) →
    Independent F X → avoids F C X → avoids F D X → 6 ≤ count C + count D + count X →
      ∃ i j, C i ∧ D j ∧ F.adj i j
  charge : ∀ y, W y ∨ inFibres I B y →
    total (fun x => keep (I x) (max 0 ((into F (B x) y : Int) - 1))) ≤
      3 - (into F W y : Int)

variable {F : Host} {A W I : Set67} {B : V → Set67}

theorem trial_of_group (h : GroupData F A W B) (d : count A = 10)
    (sub : ∀ x, I x → A x) : Trial F I W B := by
  have alpha := base_alpha h
  rw [d] at alpha
  refine ⟨h.triangleFree,alpha,fun x ix => h.separate x (sub x ix),
    fun x z ix iz => h.unique x z (sub x ix) (sub z iz),
    fun x ix => h.indep x (sub x ix),?_,?_,?_⟩
  · intro x ix C X c w ind no
    have := one_group h (sub x ix) c w ind no
    omega
  · intro x z ix iz ne C D X c b w ind m n big
    have ax := sub x ix
    have az := sub z iz
    apply Classical.byContradiction
    intro none
    let P := fun t => t = x ∨ t = z
    let U := fun t => C t ∨ D t ∨ X t
    have test := h.extend P U
      (fun _ t => t.elim (fun e => e.symm ▸ ax) (fun e => e.symm ▸ az))
      (by
        rintro t (ct|dt|xt)
        · exact .inr ⟨x,.inl rfl,c t ct⟩
        · exact .inr ⟨z,.inr rfl,b t dt⟩
        · exact .inl (w t xt))
      (by
        rintro i j (a|a|a) (s|s|s)
        · exact h.indep x ax i j (c i a) (c j s)
        · exact fun e => none ⟨i,j,a,s,e⟩
        · exact m i j a s
        · exact fun e => none ⟨j,i,s,a,F.symm e⟩
        · exact h.indep z az i j (b i a) (b j s)
        · exact n i j a s
        · exact fun e => m j i s a (F.symm e)
        · exact fun e => n j i s a (F.symm e)
        · exact ind i j a s)
    have two := count_cover_le (S := fun t => t = x) (T := fun t => t = z)
      (U := P) (fun _ e => e)
    rw [count_singleton,count_singleton] at two
    have right := count_disjoint_le (S := D) (T := X) (U := fun t => D t ∨ X t)
      (fun _ a => .inl a) (fun _ a => .inr a)
      (fun i a s => h.separate z az i (b i a) (w i s))
    have left := count_disjoint_le (S := C) (T := fun t => D t ∨ X t) (U := U)
      (fun _ a => .inl a) (fun _ a => .inr a) (by
        rintro i a (s|s)
        · exact ne (h.unique x z ax az i (c i a) (b i s))
        · exact h.separate x ax i (c i a) (w i s))
    omega
  · intro y _
    have cap := group_charge h y
    rw [d] at cap
    apply Int.le_trans _ cap
    apply total_le
    intro x
    by_cases ix : I x
    · simp [keep,ix,sub x ix]
    · simp [keep,ix]
      split <;> omega

end Erdos151.Order67.LocalHall
