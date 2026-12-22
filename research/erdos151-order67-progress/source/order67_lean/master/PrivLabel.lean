import order67_lean.private41.Density
import order67_lean.master.PrivMask

/-! Label a finite vertex set in nondecreasing order of an arbitrary key. -/
namespace Erdos151.Order67.Master.Priv
open Reduction Exterior41 Private41
open scoped Classical
variable {n : Nat} {S : Set67} {g : Nat → V}

structure Labels (S : Set67) (n : Nat) (g : Nat → V) : Prop where
  mem : ∀ i, i < n → S (g i)
  inj : ∀ i j, i < n → j < n → g i = g j → i = j

theorem labels (S : Set67) (n : Nat) (sz : count S = n) (key : V → Nat) :
    ∃ g, Labels S n g ∧ ∀ i j, i < j → j < n → key (g i) ≤ key (g j) := by
  let r := fun u v => decide (key u ≤ key v)
  let xs := (List.finRange 67).filter (fun v => decide (S v))
  let ys := xs.mergeSort r
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have len : ys.length = n := perm.length_eq.trans sz
  have sorted : ys.Pairwise (fun i j => r i j = true) := by
    apply List.pairwise_mergeSort
    · intro u v w hu hv
      simp only [r,decide_eq_true_eq] at *
      omega
    · intro u v
      simp only [r,Bool.or_eq_true,decide_eq_true_eq]
      omega
  have nd : ys.Nodup := perm.nodup_iff.mpr
    (List.Nodup.sublist List.filter_sublist (List.nodup_finRange _))
  let g := fun i : Nat => ys[i]?.getD 0
  have get (i : Nat) (h : i < n) : g i = ys[i]'(by omega) := by
    simp [g,List.getElem?_eq_getElem (show i < ys.length by omega)]
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [get i hi]
    have h : ys[i]'(by omega) ∈ xs := perm.mem_iff.mp (List.getElem_mem _)
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro i j hi hj eq
    rw [get i hi,get j hj] at eq
    have h := List.pairwise_iff_getElem.mp nd
    by_cases lt : i < j
    · exact (h i j (by omega) (by omega) lt eq).elim
    by_cases gt : j < i
    · exact (h j i (by omega) (by omega) gt eq.symm).elim
    omega
  · intro i j ij hj
    rw [get i (by omega),get j hj]
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp sorted i j (by omega) (by omega) ij)

def image (g : Nat → V) (l : List Nat) : Set67 := fun y => y ∈ l.map g

theorem Labels.card (l : Labels S n g) {is : List Nat} (nd : is.Nodup)
    (bd : ∀ i ∈ is, i < n) : count (image g is) = is.length := by
  have q : (is.map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne eq =>
      ne (l.inj i j (bd i hi) (bd j hj) eq)) nd
  exact (count_eq_length _ q (fun _ => Iff.rfl)).trans (List.length_map _)

theorem Labels.sub (l : Labels S n g) {is : List Nat} (bd : ∀ i ∈ is, i < n) {y}
    (h : image g is y) : S y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact l.mem i (bd i hi)

theorem Labels.complete (l : Labels S n g) (sz : count S = n) {v : V} (sv : S v) :
    ∃ i, i < n ∧ g i = v := by
  have h : image g (List.range n) v := by
    apply Classical.byContradiction
    intro no
    have := count_lt (S := image g (List.range n)) (T := S)
      (fun _ e => l.sub (fun _ a => List.mem_range.mp a) e) sv no
    rw [l.card List.nodup_range (fun _ a => List.mem_range.mp a),List.length_range] at this
    omega
  simpa only [image,List.mem_map,List.mem_range] using h

theorem Labels.measure (l : Labels S n g) (sz : count S = n) (B : V → Prop)
    {b : Nat → Bool} (bits : ∀ i, i < n → (b i = true ↔ B (g i))) :
    (List.range n).countP b = count (fun v => S v ∧ B v) := by
  let is := (List.range n).filter b
  have bd (i) (h : i ∈ is) : i < n := List.mem_range.mp (List.mem_filter.mp h).1
  have eq : (fun v => S v ∧ B v) = image g is := by
    funext v
    apply propext
    constructor
    · rintro ⟨h,vb⟩
      obtain ⟨i,hi,rfl⟩ := l.complete sz h
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨List.mem_range.mpr hi,(bits i hi).mpr vb⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact ⟨l.mem i (bd i hi),(bits i (bd i hi)).mp (List.mem_filter.mp hi).2⟩
  rw [eq,l.card (List.Nodup.sublist List.filter_sublist List.nodup_range) bd]
  exact List.countP_eq_length_filter

/-- The first k labels are precisely the small part of a sorted split. -/
theorem initial {b : Nat → Bool} {k i n : Nat} (c : (List.range n).countP b = k)
    (ord : ∀ a t, a < t → t < n → b t = true → b a = true)
    (hi : i < n) : b i = true ↔ i < k := by
  constructor
  · intro bi
    have m : (List.range (i+1)) ⊆ (List.range n).filter b := by
      intro j hj
      have : j < i+1 := List.mem_range.mp hj
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by
        by_cases e : j = i
        · rwa [e]
        exact ord _ _ (by omega) hi bi⟩
    have := List.nodup_range.length_le_of_subset m
    rw [List.length_range,← List.countP_eq_length_filter] at this
    omega
  · intro ik
    apply Classical.byContradiction
    intro no
    have m : (List.range n).filter b ⊆ List.range i := by
      intro j hj
      obtain ⟨h,t⟩ := List.mem_filter.mp hj
      apply List.mem_range.mpr
      by_cases e : j = i
      · exact (no (e ▸ t)).elim
      apply Nat.lt_of_not_ge
      intro le
      exact no (ord i j (by omega) (List.mem_range.mp h) t)
    have := (List.Nodup.sublist List.filter_sublist List.nodup_range).length_le_of_subset m
    rw [List.length_range,← List.countP_eq_length_filter] at this
    omega

end Erdos151.Order67.Master.Priv
