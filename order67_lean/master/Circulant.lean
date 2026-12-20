import order67_lean.master.Search

/-! An explicit (3,15)-graph on 67 vertices. The edge differences modulo
67 are ±1, ±5, ±12, ±19, ±22, ±28 and ±30. -/
namespace Erdos151.Order67.Master
open Finset SimpleGraph

def differences : Nat := 0x4408120a050481022

theorem difference_list :
    (List.range 67).filter differences.testBit =
      [1,5,12,19,22,28,30,37,39,45,48,55,62,66] := by decide +kernel

def circulant : SimpleGraph (Fin 67) where
  Adj x y := differences.testBit (y.val-x.val) = true ∨
    differences.testBit (x.val-y.val) = true
  symm.symm _ _ h := h.symm
  loopless.irrefl x := by
    rw [Nat.sub_self]
    decide

theorem no_sum {i j : Nat} (lt : i < 67) (a : differences.testBit i = true)
    (b : differences.testBit j = true) : differences.testBit (i+j) = false := by
  have rows : (List.range 67).all (fun x =>
      !differences.testBit x || (differences &&& (differences <<< x)) == 0) = true := by
    decide +kernel
  have zero : differences &&& (differences <<< i) = 0 := by
    have := List.all_eq_true.mp rows i (List.mem_range.mpr lt)
    simpa [a] using this
  have e := congrArg (fun m : Nat => m.testBit (i+j)) zero
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft] at e
  simpa [b] using e

theorem increasing_edge {x y : Fin 67} (le : x.val ≤ y.val) (e : circulant.Adj x y) :
    differences.testBit (y.val-x.val) = true := by
  rcases e with h|h
  · exact h
  rw [Nat.sub_eq_zero_of_le le] at h
  exact (Bool.false_ne_true h).elim

theorem no_chain {x y z : Fin 67} (a : x.val ≤ y.val) (b : y.val ≤ z.val)
    (xy : circulant.Adj x y) (yz : circulant.Adj y z) (xz : circulant.Adj x z) : False := by
  have h := no_sum (by omega) (increasing_edge a xy) (increasing_edge b yz)
  rw [show y.val-x.val + (z.val-y.val) = z.val-x.val by omega,
    increasing_edge (Nat.le_trans a b) xz] at h
  contradiction

theorem circulant_free : circulant.CliqueFree 3 := by
  intro T h
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp h
  by_cases a : x.val ≤ y.val
  · by_cases b : y.val ≤ z.val
    · exact no_chain a b xy yz xz
    by_cases c : x.val ≤ z.val
    · exact no_chain c (by omega) xz yz.symm xy
    exact no_chain (by omega) a xz.symm xy yz.symm
  by_cases b : x.val ≤ z.val
  · exact no_chain (by omega) b xy.symm xz yz
  by_cases c : y.val ≤ z.val
  · exact no_chain c (by omega) yz xz.symm xy.symm
  exact no_chain (by omega) (by omega) yz.symm xy.symm xz.symm

/-- Once zero is selected, discard zero and all its neighbours. -/
def candidates : Nat := removeBits (2^67-1) (1 ||| differences)

set_option maxHeartbeats 4000000 in
theorem search67 : maskSearch differences 52 13 candidates = true := by decide +kernel

theorem anchored {s : Finset Nat} (a : ∀ i ∈ s, i < 67) (z : 0 ∈ s)
    (b : Separated differences s) : s.card ≤ 14 := by
  have fits : FitsMask (s.erase 0) candidates := by
    apply drop_safe
    · intro i hi
      exact (Nat.testBit_two_pow_sub_one 67 i).trans
        (decide_eq_true (a i (mem_erase.mp hi).2))
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have off := b 0 z i mem
    rw [pow_zero,Nat.mul_one] at off
    rw [Nat.testBit_or,off,show (1 : Nat) = 2^0 by rfl,Nat.testBit_two_pow]
    simp [Ne.symm ne]
  have bound := search_sound search67 fits
    (fun u hu v hv => b u (mem_erase.mp hu).2 v (mem_erase.mp hv).2)
  have := card_erase_add_one z
  omega

/-- Subtracting the least label preserves all positive differences. -/
theorem circulant_bound (S : Finset (Fin 67)) (ind : circulant.IsIndepSet ↑S) :
    S.card ≤ 14 := by
  by_cases nonempty : S.Nonempty
  · let base := S.min' nonempty
    let f := fun x : Fin 67 => x.val - base.val
    have lo : ∀ x ∈ S, base.val ≤ x.val := fun x hx => S.min'_le x hx
    have inj : Set.InjOn f ↑S := by
      intro x hx y hy eq
      have := lo x hx
      have := lo y hy
      apply Fin.ext
      unfold f at eq
      omega
    rw [← card_image_of_injOn inj]
    apply anchored
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      unfold f
      omega
    · exact mem_image.mpr ⟨base,S.min'_mem nonempty,Nat.sub_self _⟩
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [Nat.testBit_mul_two_pow,show f y - f x = y.val - x.val from
      Nat.sub_sub_sub_cancel_right (lo x hx)]
    have off : differences.testBit (y.val-x.val) = false := by
      by_cases e : x = y
      · subst y
        rw [Nat.sub_self]
        decide
      exact Bool.eq_false_iff.mpr fun edge =>
        ((isIndepSet_iff circulant).mp ind hx hy e) (.inl edge)
    rw [off,Bool.and_false]
  rw [not_nonempty_iff_eq_empty.mp nonempty]
  simp

theorem upper67 : Erdos151.H 67 ≤ 14 := by
  obtain ⟨S,h⟩ := Threshold.attainH circulant circulant_free
  rw [← h.card_eq]
  exact circulant_bound S h.isIndepSet

end Erdos151.Order67.Master
