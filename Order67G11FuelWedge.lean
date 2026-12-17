import Order67G11FuelScalar

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v

noncomputable def reserve (G : SimpleGraph V) (X : Finset V) (ends : V → Finset V) (i : V) :=
  X.filter fun x => i ∉ ends x ∧ G.Adj i x

def Backed (G : SimpleGraph V) (v : V) (X : Finset V) (ends : V → Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ a ∈ G.neighborFinset v, x ∈ reserve G X ends a ∧ y ∈ reserve G X ends a

noncomputable def relief (G : SimpleGraph V) (v : V) (X : Finset V) (ends : V → Finset V) (i : V) :=
  ∑ x ∈ mates X ends i, ∑ y ∈ mates X ends i, if Backed G v X ends x y then 1 else 0

namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem backed_payment (hx : x ∈ mates X ends i) (hy : y ∈ mates X ends i)
    (diff : x ≠ y) (away : ¬Backed G v X ends x y)
    (apart : ¬G.Adj (p (opp ends i x)) (p (opp ends i y))) :
    G.Adj (p (opp ends i x)) y ∨ G.Adj (p (opp ends i y)) x := by
  by_contra! miss
  let j := opp ends i x
  let k := opp ends i y
  have xx := (mem_filter.mp hx).1
  have yy := (mem_filter.mp hy).1
  have hi := h.sub x xx (mem_filter.mp hx).2
  obtain ⟨ex,ij,hj⟩ := h.pair hx
  obtain ⟨ey,ik,hk⟩ := h.pair hy
  change j ∈ S at hj
  change k ∈ S at hk
  change i ≠ j at ij
  change i ≠ k at ik
  have jk : j ≠ k := fun a => diff (h.opposite_inj i hx hy a)
  let T := S \ {i,j,k}
  have sz : T.card = 10 := by
    unfold T
    rw [card_sdiff_of_subset (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))),
      h.cardS,card_insert_of_notMem (by simp [ij,ik]),card_eq_two.mpr ⟨j,k,jk,rfl⟩]
  have sx : T ⊆ S \ ends x := sdiff_subset_sdiff Subset.rfl (by rw [ex]; simp [j])
  have sy : T ⊆ S \ ends y := sdiff_subset_sdiff Subset.rfl (by rw [ey]; simp [k])
  have xT : Safe G (insert x T) := by
    have sub := insert_subset_insert x sx
    exact ⟨fun _ ha _ hb _ hc => (h.repair _ xx).1 _ (sub ha) _ (sub hb) _ (sub hc),
      fun _ ha _ hb => (h.repair _ xx).2 _ (sub ha) _ (sub hb)⟩
  have yT : Safe G (insert y (insert x T)) := by
    have m (a) (ha : a ∈ T) : a ∈ insert y (S \ ends y) := mem_insert_of_mem (sy ha)
    have forbid (e : G.Adj x y) (a) (ha : a ∈ T) (ax : G.Adj a x) (ay : G.Adj a y) : False :=
      away ⟨e,a,(mem_sdiff.mp ha).1,mem_filter.mpr ⟨xx,(mem_sdiff.mp (sx ha)).2,ax⟩,
        mem_filter.mpr ⟨yy,(mem_sdiff.mp (sy ha)).2,ay⟩⟩
    apply safe_insert xT
    · intro a ha e
      rcases mem_insert.mp ha with rfl | h'
      · exact e.2 ⟨i,(h.touch_adj yy (mem_filter.mp hy).2).symm,
          (h.touch_adj xx (mem_filter.mp hx).2).symm⟩
      · exact (h.repair _ yy).2 _ (mem_insert_self _ _) _ (m _ h') e
    · intro a ha b hb e
      rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hb with rfl | mb
      · exact e.2.2.ne rfl
      · exact forbid e.1.symm _ mb e.2.2.symm e.2.1.symm
      · exact forbid e.2.1.symm _ ma e.2.2 e.1.symm
      · exact (h.repair _ yy).1 _ (mem_insert_self _ _) _ (m _ ma) _ (m _ mb) e
  have jT : Safe G (insert (p j) (insert y (insert x T))) := by
    apply extend (h.priv_safe hj) yT
    intro a ha out
    simp only [mem_insert] at ha
    rcases ha with rfl|rfl|m
    · exact miss.1
    · exact h.priv_miss xx (h.both hx)
    · exact (out (mem_erase.mpr ⟨fun e => (mem_sdiff.mp m).2 (by simp [e]),
        (mem_sdiff.mp m).1⟩)).elim
  have kT : Safe G (insert (p k) (insert (p j) (insert y (insert x T)))) := by
    apply extend (h.priv_safe hk) jT
    intro a ha out
    simp only [mem_insert] at ha
    rcases ha with rfl|rfl|rfl|m
    · exact fun e => apart e.symm
    · exact h.priv_miss yy (h.both hy)
    · exact miss.2
    · exact (out (mem_erase.mpr ⟨fun e => (mem_sdiff.mp m).2 (by simp [e]),
        (mem_sdiff.mp m).1⟩)).elim
  have out {a} (ha : a ∉ S) : a ∉ T := fun z => ha (mem_sdiff.mp z).1
  have q := h.cap _ kT
  have n : p k ≠ p j := fun e => jk (h.priv_inj hj hk e.symm)
  rw [card_insert_of_notMem (by simp [n,h.priv_ne hk xx,h.priv_ne hk yy,out (h.priv_off hk)]),
    card_insert_of_notMem (by simp [h.priv_ne hj xx,h.priv_ne hj yy,out (h.priv_off hj)]),
    card_insert_of_notMem (by simp [diff.symm,out (h.rest_off yy)]),
    card_insert_of_notMem (out (h.rest_off xx)),sz] at q
  omega

end Assignment
end Erdos151.Order67.G11.PrivatePath
