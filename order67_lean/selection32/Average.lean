import order67_lean.lower33.Lower33

/-! Uniform averaging without probability or rational arithmetic. For a fixed
local set S of highs, exchanging any two labels in S permutes the list of all
orders. In one order, ranks in S run once through 0,...,|S|-1. These two
identities suffice even though the local sets need not be disjoint. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical
noncomputable section

namespace Averaging

variable {α β : Type}

private theorem permSum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x p ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem sumCongr {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

private theorem sumConst (l : List α) (k : Int) :
    (l.map (fun _ => k)).sum = (l.length : Int) * k := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Int.add_mul, Int.add_comm]

private theorem interchange (a : List α) (b : List β) (f : α → β → Int) :
    (a.map (fun x => (b.map (f x)).sum)).sum =
      (b.map (fun y => (a.map (fun x => f x y)).sum)).sum := by
  induction a with
  | nil => simp only [List.map_nil, List.sum_nil, sumConst, Int.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction b with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem mapDistinct {l : List α} (nd : l.Nodup) {f : α → β}
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq)) nd

private theorem permMap {l : List α} (nd : l.Nodup) (f : α → α)
    (inv : ∀ a, f (f a) = a) (closed : ∀ a ∈ l, f a ∈ l) :
    (l.map f).Perm l := by
  apply (List.perm_ext_iff_of_nodup (mapDistinct nd
    (fun a _ b _ eq => (inv a).symm.trans ((congrArg f eq).trans (inv b)))) nd).mpr
  intro a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact closed x hx
  · intro ha
    exact List.mem_map.mpr ⟨f a,closed _ ha,inv a⟩

private def vertices (H : V → Prop) := (List.finRange 67).filter fun v => decide (H v)

@[simp] private theorem memVertices {H : V → Prop} {v : V} : v ∈ vertices H ↔ H v := by
  simp [vertices]

private theorem ndVertices (H : V → Prop) : (vertices H).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange _)

private def words : Nat → List (List V)
  | 0 => [[]]
  | n+1 => (List.finRange 67).flatMap fun v => (words n).map (v :: ·)

private theorem words_complete (l : List V) : l ∈ words l.length := by
  induction l with
  | nil => simp [words]
  | cons v l ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_map.mpr ⟨l,ih,rfl⟩⟩

private theorem ndWords (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => mapDistinct ih fun _ _ _ _ eq => (List.cons.inj eq).2, ?_⟩
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro x y ne a ha b hb eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact ne (List.cons.inj eq).1

private def orders (H : V → Prop) :=
  (words (count H)).filter fun l => decide (l.Nodup ∧ ∀ v, v ∈ l ↔ H v)

private theorem memOrders {H : V → Prop} {l : List V} :
    l ∈ orders H ↔ l.Nodup ∧ ∀ v, v ∈ l ↔ H v := by
  refine ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,fun h => ?_⟩
  have len : count H = l.length :=
    ((List.perm_ext_iff_of_nodup (ndVertices H) h.1).mpr fun v =>
      memVertices.trans (h.2 v).symm).length_eq
  exact List.mem_filter.mpr ⟨by rw [len]; exact words_complete l, decide_eq_true h⟩

private theorem ndOrders (H : V → Prop) : (orders H).Nodup :=
  List.Pairwise.filter _ (ndWords _)

private def exchange (x y z : V) := if z = x then y else if z = y then x else z

@[simp] private theorem exchangeLeft (x y : V) : exchange x y x = y := by simp [exchange]

private theorem exchangeInv (x y z : V) : exchange x y (exchange x y z) = z := by
  by_cases zx : z = x
  · subst z; by_cases xy : y = x <;> simp [exchange,xy]
  by_cases zy : z = y
  · subst z; simp [exchange,zx]
  simp [exchange,zx,zy]

private theorem exchangeClosed {S : V → Prop} {x y : V} (hx : S x) (hy : S y) :
    ∀ z ∈ vertices S, exchange x y z ∈ vertices S := by
  intro z hz
  rw [memVertices] at hz ⊢
  unfold exchange
  split
  · exact hy
  · split <;> assumption

private theorem orderSwap {H : V → Prop} {x y : V} (hx : H x) (hy : H y) :
    ((orders H).map (List.map (exchange x y))).Perm (orders H) := by
  apply permMap (ndOrders H)
  · intro a
    rw [List.map_map, show (exchange x y ∘ exchange x y) = id from
      funext (exchangeInv x y), List.map_id]
  intro l h
  obtain ⟨nd,mem⟩ := memOrders.mp h
  have perm : (l.map (exchange x y)).Perm l := by
    apply permMap nd _ (exchangeInv x y)
    intro z hz
    exact (mem _).mpr (memVertices.mp
      (exchangeClosed hx hy z (memVertices.mpr ((mem z).mp hz))))
  exact memOrders.mpr ⟨nd.perm perm.symm, fun z => perm.mem_iff.trans (mem z)⟩


private theorem swapIndex (x y z : V) (l : List V) :
    (l.map (exchange x y)).idxOf (exchange x y z) = l.idxOf z := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    by_cases wz : w = z
    · subst w; simp
    have ne : exchange x y w ≠ exchange x y z := fun eq =>
      wz ((exchangeInv x y w).symm.trans ((congrArg (exchange x y) eq).trans
        (exchangeInv x y z)))
    simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr ne, beq_eq_false_iff_ne.mpr wz, ih]

private def rank (l : List V) (S : V → Prop) (x : V) :=
  count fun z => S z ∧ l.idxOf z < l.idxOf x

private theorem rankSwap {S : V → Prop} {x y : V} (hx : S x) (hy : S y) (l : List V) :
    rank (l.map (exchange x y)) S (exchange x y x) = rank l S x := by
  let f := exchange x y
  have h := permMap (ndVertices S) f (exchangeInv x y) (exchangeClosed hx hy)
  have hr (a : List V) (w : V) :
      rank a S w = ((vertices S).filter fun z => decide (a.idxOf z < a.idxOf w)).length := by
    simp only [rank,count,vertices,List.filter_filter]
    have e : (fun z => @decide (S z ∧ a.idxOf z < a.idxOf w) (Classical.propDecidable _)) =
        (fun z => decide (a.idxOf z < a.idxOf w) && decide (S z)) := by
      funext z
      by_cases h : S z <;> by_cases j : a.idxOf z < a.idxOf w <;> simp [h,j]
    rw [e]
  rw [hr, hr, ← (h.filter (fun z => decide ((l.map f).idxOf z <
      (l.map f).idxOf (f x)))).length_eq, List.filter_map]
  simp only [Function.comp_def,f,swapIndex,List.length_map]

private theorem rankStrict {S : V → Prop} {l : List V} {x y : V}
    (hx : S x) (lt : l.idxOf x < l.idxOf y) : rank l S x < rank l S y :=
  count_lt (v := x) (fun _ h => ⟨h.1,Nat.lt_trans h.2 lt⟩)
    ⟨hx,lt⟩ (fun h => Nat.lt_irrefl _ h.2)

private theorem rankPerm {H S : V → Prop} {l : List V}
    (hl : l ∈ orders H) (sub : ∀ x, S x → H x) :
    ((vertices S).map (rank l S)).Perm (List.range (count S)) := by
  let a := (vertices S).map (rank l S)
  have nd : a.Nodup := by
    apply mapDistinct (ndVertices S)
    intro x hx y hy eq
    rw [memVertices] at hx hy
    have ix := List.idxOf_lt_length_iff.mpr ((memOrders.mp hl).2 x |>.mpr (sub x hx))
    have iy := List.idxOf_lt_length_iff.mpr ((memOrders.mp hl).2 y |>.mpr (sub y hy))
    have same : l.idxOf x = l.idxOf y := by
      rcases Nat.lt_trichotomy (l.idxOf x) (l.idxOf y) with lt | e | gt
      · exact False.elim (Nat.ne_of_lt (rankStrict hx lt) eq)
      · exact e
      · exact False.elim (Nat.ne_of_lt (rankStrict hy gt) eq.symm)
    have h := List.getElem_idxOf ix
    simp only [same, List.getElem_idxOf iy] at h
    exact h.symm
  have into : a ⊆ List.range (count S) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact List.mem_range.mpr (count_lt (v := x) (fun _ h => h.1)
      (memVertices.mp hx) fun h => Nat.lt_irrefl _ h.2)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro r
  refine ⟨fun hr => into hr, fun hr => ?_⟩
  apply Classical.byContradiction
  intro miss
  have extra := List.nodup_cons.mpr ⟨miss,nd⟩
  have too := extra.length_le_of_subset (l₂ := List.range (count S)) (by
    intro z hz
    rcases List.mem_cons.mp hz with e | h
    · exact e.symm ▸ hr
    · exact into h)
  rw [List.length_cons,List.length_range,show a.length = count S from List.length_map _] at too
  omega

private theorem localAverage {H S : V → Prop} {v : V}
    (sub : ∀ x, S x → H x) (hv : S v) (f : Nat → Int) :
    (count S : Int) * ((orders H).map (fun l => f (rank l S v))).sum =
      ((orders H).length : Int) * ((List.range (count S)).map f).sum := by
  have same (y : V) (hy : y ∈ vertices S) :
      ((orders H).map (fun l => f (rank l S v))).sum =
        ((orders H).map (fun l => f (rank l S y))).sum := by
    have sy := memVertices.mp hy
    have p := orderSwap (sub _ hv) (sub _ sy)
    rw [← permSum (p.map (fun l => f (rank l S y))), List.map_map]
    apply sumCongr
    intro l _
    have sw := rankSwap hv sy l
    rw [exchangeLeft] at sw
    exact congrArg f sw.symm
  rw [show count S = (vertices S).length from rfl, ← sumConst, ← sumConst (orders H)]
  refine (sumCongr same).trans ?_
  rw [interchange (vertices S) (orders H) (fun y l => f (rank l S y))]
  apply sumCongr
  intro l hl
  have p := permSum ((rankPerm hl sub).map f)
  rw [List.map_map] at p
  exact p


private theorem vertexBound {H N : V → Prop} {v : V} {f : Nat → Int} {b : Int}
    (hv : H v) (sub : ∀ u, N u → H u) (off : ¬ N v)
    (avg : ((count N + 1 : Nat) : Int) * b ≤ ((List.range (count N + 1)).map f).sum) :
    ((orders H).length : Int) * b ≤
      ((orders H).map fun l => f (count fun u => N u ∧ l.idxOf u < l.idxOf v)).sum := by
  let S := fun u => N u ∨ u = v
  have incl : ∀ u, S u → H u := fun u h => h.elim (sub u) (fun h => h.symm ▸ hv)
  have card : count S = count N + 1 := by
    have a := count_disjoint_le (S := N) (T := fun u => u = v) (U := S)
      (fun _ h => Or.inl h) (fun _ h => Or.inr h) (fun _ h e => off (e ▸ h))
    have b := count_cover_le (S := N) (T := fun u => u = v) (U := S) (fun _ h => h)
    rw [count_singleton] at a b
    omega
  have ranks (l : List V) :
      rank l S v = count fun u => N u ∧ l.idxOf u < l.idxOf v := by
    apply congrArg count
    funext u
    apply propext
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨Or.inl h.1,h.2⟩⟩
    rcases h.1 with hu | e
    · exact hu
    · subst u; exact (Nat.lt_irrefl _ h.2).elim
  have law := localAverage incl (show S v from Or.inr rfl) f
  simp only [ranks,card] at law
  apply Int.le_of_mul_le_mul_left (a := ((count N + 1 : Nat) : Int)) _ (by omega)
  rw [law, Int.mul_left_comm]
  exact Int.mul_le_mul_of_nonneg_left avg (by omega)

private theorem suitable {l : List α} {f : α → Int} {b : Int} (ne : l ≠ [])
    (avg : (l.length : Int) * b ≤ (l.map f).sum) : ∃ a ∈ l, b ≤ f a := by
  apply Classical.byContradiction
  intro bad
  have strict (x : α) (hx : x ∈ l) : f x < b := Int.lt_of_not_ge (fun h => bad ⟨x,hx,h⟩)
  have weak (r : List α) (low : ∀ x ∈ r, f x < b) :
      (r.map f).sum ≤ (r.map (fun _ => b)).sum := by
    induction r with
    | nil => exact Int.le_refl _
    | cons x r ih =>
      exact Int.add_le_add (Int.le_of_lt (low x (List.mem_cons_self ..)))
        (ih fun y hy => low _ (List.mem_cons_of_mem _ hy))
  rw [← sumConst] at avg
  cases l with
  | nil => exact ne rfl
  | cons x r =>
    exact Int.not_lt_of_ge avg (Int.add_lt_add_of_lt_of_le (strict _ (List.mem_cons_self ..))
      (weak r fun y hy => strict _ (List.mem_cons_of_mem _ hy)))

end Averaging

open Averaging in
/-- A single order attains the sum of the individual uniform-order guarantees.
Each local rank counts earlier neighbours only. The bound is signed and the
hypothesis is cross-multiplied, so a floor of the mean is allowed. -/
theorem uniform_order (H : V → Prop) (near : V → V → Prop)
    (sub : ∀ v, H v → ∀ u, near v u → H u) (off : ∀ v, H v → ¬ near v v)
    (value : V → Nat → Int) (bound : V → Int)
    (avg : ∀ v, H v → ((count (near v) + 1 : Nat) : Int) * bound v ≤
      ((List.range (count (near v) + 1)).map (value v)).sum) :
    ∃ l : List V, l.Nodup ∧ (∀ u, u ∈ l ↔ H u) ∧
      total (fun v => keep (H v) (bound v)) ≤ total (fun v =>
        keep (H v) (value v (count fun u => near v u ∧ l.idxOf u < l.idxOf v))) := by
  let score := fun (l : List V) (v : V) =>
    keep (H v) (value v (count fun u => near v u ∧ l.idxOf u < l.idxOf v))
  have ne : orders H ≠ [] := by
    have h : vertices H ∈ orders H := memOrders.mpr ⟨ndVertices _,fun _ => memVertices⟩
    intro eq
    rw [eq] at h
    cases h
  have allOrders : ((orders H).length : Int) * total (fun v => keep (H v) (bound v)) ≤
      ((orders H).map fun l => total (score l)).sum := by
    rw [← total_mul, show ((orders H).map fun l => total (score l)).sum =
      total (fun v => ((orders H).map fun l => score l v).sum) from
        interchange _ _ score]
    apply total_le
    intro v
    by_cases hv : H v
    · simp only [score,keep,if_pos hv]
      exact vertexBound hv (sub _ hv) (off _ hv) (avg _ hv)
    · simp only [score,keep,if_neg hv,sumConst,Int.mul_zero,Int.le_refl]
  obtain ⟨l,hl,good⟩ := suitable ne allOrders
  exact ⟨l,(memOrders.mp hl).1,(memOrders.mp hl).2,good⟩

end
end Erdos151.Order67.Selection32
