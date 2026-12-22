import order67_lean.master.CensusRelabel

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

theorem list_exists_min {α : Type} (f : α → Nat) :
    ∀ l : List α, l ≠ [] → ∃ v ∈ l, ∀ u ∈ l, f v ≤ f u := by
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons a as ih =>
    intro hne
    by_cases has : as = []
    · subst as
      refine ⟨a, by simp, ?_⟩
      intro u hu
      simp at hu
      subst u
      exact Nat.le_refl _
    · obtain ⟨w, hw, hmin⟩ := ih has
      by_cases hle : f a ≤ f w
      · refine ⟨a, by simp, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin u hmem)
      · refine ⟨w, by simp [hw], ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · omega
        · exact hmin u hmem

theorem exists_min_degree {m : Nat} (hm : 0 < m) (X : Graph (Fin m)) :
    ∃ v : Fin m, ∀ u : Fin m, count (X.adj v) ≤ count (X.adj u) := by
  have hne : (List.finRange m) ≠ [] := by
    intro h
    have hv : (⟨0, hm⟩ : Fin m) ∈ List.finRange m := List.mem_finRange _
    rw [h] at hv
    exact List.not_mem_nil hv
  obtain ⟨v, hv, hmin⟩ := list_exists_min (fun v : Fin m => count (X.adj v))
    (List.finRange m) hne
  exact ⟨v, fun u => hmin u (List.mem_finRange u)⟩

def swapFun {n : Nat} (v : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = v then Fin.last n else if i = Fin.last n then v else i

theorem swapFun_last {n : Nat} (v : Fin (n + 1)) :
    swapFun v (Fin.last n) = v := by
  by_cases h : v = Fin.last n
  · subst v; simp [swapFun]
  · have h' : Fin.last n ≠ v := fun e => h e.symm
    simp [swapFun, h, h']

theorem swapFun_involutive {n : Nat} (v : Fin (n + 1)) :
    ∀ i, swapFun v (swapFun v i) = i := by
  by_cases hvl : v = Fin.last n
  · subst v
    intro i
    by_cases hi : i = Fin.last n
    · subst i; simp [swapFun]
    · simp [swapFun, hi]
  · have hlv : Fin.last n ≠ v := fun e => hvl e.symm
    intro i
    by_cases hi1 : i = v
    · subst i
      simp [swapFun, hlv, hlv]
    · by_cases hi2 : i = Fin.last n
      · subst i
        simp [swapFun, hlv, hi1]
      · simp [swapFun, hi1, hi2]

def swapLast {n : Nat} (v : Fin (n + 1)) : Bijection (n + 1) where
  f := swapFun v
  g := swapFun v
  left := swapFun_involutive v
  right := swapFun_involutive v

theorem count_two_neighbors {m : Nat} {X : Graph (Fin m)} {v p q : Fin m}
    (hpq : p ≠ q) (hp : X.adj v p) (hq : X.adj v q) :
    2 ≤ count (X.adj v) := by
  have h := count_disjoint_le (S := fun x => x = p) (T := fun x => x = q)
    (U := X.adj v)
    (fun x hx => by rw [show x = p from hx]; exact hp)
    (fun x hx => by rw [show x = q from hx]; exact hq)
    (fun x hx hxq => hpq (hx.symm.trans hxq))
  rw [count_singleton (n := m) (v := p), count_singleton (n := m) (v := q)] at h
  omega

theorem degree_le_seven {m : Nat} {X : Graph (Fin m)} (hk : K4Free X)
    (hc : OrdinaryCap X) (v : Fin m) : count (X.adj v) ≤ 7 := by
  apply hc (X.adj v)
  intro a b c hva hvb hvc tri
  exact hk v a b c hva hvb hvc tri

theorem last_degree_ge_two {n : Nat} (hn : 2 ≤ n) {Z : Graph (Fin (n + 1))}
    (hs : Saturated Z) : 2 ≤ count (Z.adj (Fin.last n)) := by
  let z0 : Fin (n + 1) := ⟨0, by omega⟩
  let z1 : Fin (n + 1) := ⟨1, by omega⟩
  have h0ne : z0 ≠ z1 := by intro e; have := congrArg Fin.val e; simp [z0,z1] at this
  by_cases e0 : Z.adj (Fin.last n) z0
  · by_cases e1 : Z.adj (Fin.last n) z1
    · exact count_two_neighbors h0ne e0 e1
    · have hne : Fin.last n ≠ z1 := by intro e; have := congrArg Fin.val e; simp [z1] at this; omega
      obtain ⟨p, q, hlp, _, hlq, _, hpq⟩ := saturated_common hs hne e1
      have hpqne : p ≠ q := by intro e; subst q; exact Z.loopless p hpq
      exact count_two_neighbors hpqne hlp hlq
  · have hne : Fin.last n ≠ z0 := by intro e; have := congrArg Fin.val e; simp [z0] at this; omega
    obtain ⟨p, q, hlp, _, hlq, _, hpq⟩ := saturated_common hs hne e0
    have hpqne : p ≠ q := by intro e; subst q; exact Z.loopless p hpq
    exact count_two_neighbors hpqne hlp hlq

def maskOfList : List Nat → Nat
  | [] => 0
  | i :: l => maskOfList l ||| (2 ^ i)

theorem maskOfList_testBit (l : List Nat) (j : Nat) :
    (maskOfList l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [maskOfList]
  | cons i l ih =>
    rw [maskOfList, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons, ih]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

theorem maskOfList_lt {l : List Nat} {k : Nat} (h : ∀ i ∈ l, i < k) :
    maskOfList l < 2 ^ k := by
  induction l with
  | nil => simp [maskOfList]; exact Nat.two_pow_pos k
  | cons i l ih =>
    simp only [maskOfList]
    have hi : i < k := h i (by simp)
    have hprest : ∀ j ∈ l, j < k := fun j hj => h j (by simp [hj])
    have h1 : maskOfList l < 2 ^ k := ih hprest
    have h2 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by decide) hi
    exact Nat.or_lt_two_pow h1 h2

theorem filter_range_eq_range14 {N m : Nat} (hN : N ≤ 14) (hm : m < 2 ^ N) :
    ((List.range N).filter (fun j => m.testBit j)).length =
      ((List.range 14).filter (fun j => m.testBit j)).length := by
  have hdecomp : List.range 14 =
      List.range N ++ List.map (fun x => N + x) (List.range (14 - N)) := by
    have h := List.range_add (n := N) (m := 14 - N)
    have hsum : N + (14 - N) = 14 := by omega
    simpa [hsum] using h
  have hnil : (List.map (fun x => N + x) (List.range (14 - N))).filter
      (fun j => m.testBit j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj hbit
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    have hxlt := List.mem_range.mp hx
    have hle : N ≤ N + x := Nat.le_add_right N x
    have hpow : 2 ^ N ≤ 2 ^ (N + x) := Nat.pow_le_pow_right (by decide) hle
    have hlt : m < 2 ^ (N + x) := Nat.lt_of_lt_of_le hm hpow
    have hfalse : m.testBit (N + x) = false := Nat.testBit_lt_two_pow hlt
    rw [hbit] at hfalse
    exact Bool.false_ne_true hfalse.symm
  rw [hdecomp, List.filter_append, hnil, List.append_nil]

theorem count_castSucc {n : Nat} (T : Fin n → Prop) :
    count (fun v : Fin (n + 1) => ∃ h : v.val < n, T ⟨v.val,h⟩) = count T := by
  let A : Fin (n + 1) → Prop := fun v => ∃ h : v.val < n, T ⟨v.val,h⟩
  change count A = count T
  unfold count
  rw [List.finRange_succ_last, List.filter_append, List.filter_map,
    List.length_append, List.length_map]
  have hfilter : List.filter ((fun x : Fin (n + 1) =>
      @decide (A x) (Classical.propDecidable (A x))) ∘ Fin.castSucc)
      (List.finRange n) =
      List.filter (fun x : Fin n =>
        @decide (T x) (Classical.propDecidable (T x))) (List.finRange n) := by
    apply List.filter_congr
    intro x _
    rw [Function.comp_apply]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h, ht⟩
      simpa using ht
    · intro ht
      exact ⟨x.isLt, by simpa using ht⟩
  have hlast : (List.filter (fun x : Fin (n + 1) =>
      @decide (A x) (Classical.propDecidable (A x))) [Fin.last n]).length = 0 := by
    have hAnot : ¬ A (Fin.last n) := by
      rintro ⟨hlt, _⟩
      simp at hlt
    have hnil : List.filter (fun x : Fin (n + 1) =>
        @decide (A x) (Classical.propDecidable (A x))) [Fin.last n] = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx hbit
      rw [List.mem_singleton] at hx
      subst x
      exact hAnot (@of_decide_eq_true (A (Fin.last n)) (Classical.propDecidable _) hbit)
    rw [hnil]
    rfl
  simp only [hlast, Nat.add_zero]
  exact congrArg List.length hfilter

def restrictOld {n : Nat} (Z : Graph (Fin (n + 1))) : Graph (Fin n) where
  adj i j := Z.adj (Fin.castSucc i) (Fin.castSucc j)
  symm := by intro i j h; exact Z.symm h
  loopless := by intro i h; exact Z.loopless (Fin.castSucc i) h

theorem restrictOld_k4free {n : Nat} {Z : Graph (Fin (n + 1))} (hk : K4Free Z) :
    K4Free (restrictOld Z) := by
  intro v a b c hva hvb hvc t
  exact hk (Fin.castSucc v) (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c) hva hvb hvc t

theorem restrictOld_ordinary {n : Nat} {Z : Graph (Fin (n + 1))}
    (hc : OrdinaryCap Z) : OrdinaryCap (restrictOld Z) := by
  intro S tf
  have hT : count (fun v : Fin (n + 1) => ∃ h : v.val < n, S ⟨v.val,h⟩) ≤ 7 := by
    apply hc
    intro v a b hv ha hb tri
    obtain ⟨hvlt, hSv⟩ := hv
    obtain ⟨halt, hSa⟩ := ha
    obtain ⟨hblt, hSb⟩ := hb
    apply tf ⟨v.val,hvlt⟩ ⟨a.val,halt⟩ ⟨b.val,hblt⟩ hSv hSa hSb
    exact tri
  rw [count_castSucc S] at hT
  exact hT

noncomputable def neighborList {n : Nat} (Z : Graph (Fin (n + 1))) : List Nat :=
  ((List.finRange n).filter (fun i : Fin n =>
    @decide (Z.adj (Fin.castSucc i) (Fin.last n)) (Classical.propDecidable _))).map Fin.val

noncomputable def neighborMask {n : Nat} (Z : Graph (Fin (n + 1))) : Nat :=
  maskOfList (neighborList Z)

theorem neighborMask_lt {n : Nat} (Z : Graph (Fin (n + 1))) :
    neighborMask Z < 2 ^ n := by
  apply maskOfList_lt
  intro i hi
  unfold neighborList at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact j.isLt

theorem neighborMask_testBit {n : Nat} (Z : Graph (Fin (n + 1)))
    {i : Nat} (hi : i < n) :
    (neighborMask Z).testBit i = true ↔
      Z.adj (⟨i, by omega⟩ : Fin (n + 1)) (Fin.last n) := by
  unfold neighborMask neighborList
  rw [maskOfList_testBit, List.mem_map]
  constructor
  · rintro ⟨j, hj, hji⟩
    simp only [List.mem_filter, List.mem_finRange, true_and] at hj
    have hZ := @of_decide_eq_true (Z.adj (Fin.castSucc j) (Fin.last n))
      (Classical.propDecidable _) hj
    have hje : j = (⟨i, hi⟩ : Fin n) := Fin.ext hji
    rw [hje] at hZ
    simpa using hZ
  · intro hZ
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    simp only [List.mem_filter, List.mem_finRange, true_and]
    exact @decide_eq_true (Z.adj (Fin.castSucc ⟨i, hi⟩) (Fin.last n))
      (Classical.propDecidable _) (by simpa using hZ)

theorem popOf_neighborMask {n : Nat} (hn : n ≤ 13) (Z : Graph (Fin (n + 1))) :
    popOf (neighborMask Z) = count (Z.adj (Fin.last n)) := by
  have hlt := neighborMask_lt Z
  have hltn : neighborMask Z < 2 ^ n := hlt
  have hlt1 : neighborMask Z < 2 ^ (n + 1) := by
    have hp : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.lt_trans hltn hp
  have hcountEq : count (Z.adj (Fin.last n)) =
      count (fun i : Fin (n + 1) => (neighborMask Z).testBit i.val = true) := by
    apply congrArg count
    funext v
    apply propext
    by_cases hv : v.val = n
    · have hvl : v = Fin.last n := Fin.ext hv
      subst v
      constructor
      · intro h
        exact (Z.loopless (Fin.last n) h).elim
      · intro h
        have hfalse : (neighborMask Z).testBit (Fin.last n).val = false := by
          rw [Fin.val_last]
          exact Nat.testBit_lt_two_pow hltn
        rw [hfalse] at h
        exact (Bool.false_ne_true h).elim
    · have hvlt : v.val < n := by have := v.isLt; omega
      have hZ := neighborMask_testBit Z hvlt
      have hcast : (⟨v.val, by omega⟩ : Fin (n + 1)) = v := Fin.ext rfl
      rw [hcast] at hZ
      constructor
      · intro h
        exact hZ.mpr (Z.symm h)
      · intro h
        exact Z.symm (hZ.mp h)
  rw [hcountEq]
  rw [← count_maskSet_eq_popOf (N := n + 1) (m := neighborMask Z) (by omega) hlt1]

end Erdos151.Order67.Master.Region14
