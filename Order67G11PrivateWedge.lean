import Order67G11PrivateSafety

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v
namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem unique_payment (hx : x ∈ X) (ix : i ∈ ends x) (jx : j ∈ ends x) (ne : i ≠ j)
    (e : shared G v p i j = {k}) : k ∈ S ∧ G.Adj (p k) x ∧
      ¬G.Adj (p k) (p i) ∧ ¬G.Adj (p k) (p j) := by
  obtain ⟨ki,kj⟩ := mem_inter.mp (show k ∈ shared G v p i j by simp [e])
  obtain ⟨hk,_,ui,ni⟩ := mem_filter.mp ki
  obtain ⟨_,_,uj,nj⟩ := mem_filter.mp kj
  have hi := h.sub x hx ix
  have hj := h.sub x hx jx
  have no (a) (u : G.Adj k a) : ¬G.Adj (p k) a :=
    fun z => (h.priv k hk).2.2 ⟨a,z.symm,u.symm⟩
  refine ⟨hk,?_,no _ ui,no _ uj⟩
  by_contra miss
  have eq : ends x = {i,j} := (eq_of_subset_of_card_le
    (insert_subset ix (singleton_subset_iff.mpr jx))
    (by rw [card_eq_two.mpr ⟨i,j,ne,rfl⟩,h.two x hx])).symm
  let T := (S \ ends x).erase k
  have sz : T.card = 10 := by
    unfold T
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hk,by simp [eq,ni,nj]⟩),
      card_sdiff_of_subset (h.sub x hx),h.cardS,h.two x hx]
  have base := (h.edge_support hx ix jx T (erase_subset _ _) (fun t a ha m => by
    have h' := h.support_of_triangle hi hj t (mem_sdiff.mp (mem_of_mem_erase ha)).1 m.1 m.2
    exact (mem_erase.mp ha).1 (mem_singleton.mp (e ▸ h')))).resolve_right
    (fun b => b.2 ⟨k,ui,uj⟩)
  have sat : Safe G (insert (p k) (insert (p j) (insert (p i) (insert x T)))) := by
    apply extend (h.priv_safe hk) base
    intro a ha outside
    simp only [mem_insert] at ha
    rcases ha with rfl|rfl|rfl|m
    · exact no _ uj
    · exact no _ ui
    · exact miss
    · exact (outside (mem_erase.mpr ⟨(mem_erase.mp m).1,
        (mem_sdiff.mp (mem_of_mem_erase m)).1⟩)).elim
  have out {a} (ha : a ∉ S) : a ∉ T := fun z => ha (mem_sdiff.mp (mem_of_mem_erase z)).1
  have q := h.cap _ sat
  have dis {a b} (x : a ∈ S) (y : b ∈ S) (ab : a ≠ b) : p a ≠ p b :=
    fun h' => ab (h.priv_inj x y h')
  rw [card_insert_of_notMem (by simp [dis hk hj nj,dis hk hi ni,h.priv_ne hk hx,out (h.priv_off hk)]),
    card_insert_of_notMem (by simp [dis hj hi ne.symm,h.priv_ne hj hx,out (h.priv_off hj)]),
    card_insert_of_notMem (by simp [h.priv_ne hi hx,out (h.priv_off hi)]),
    card_insert_of_notMem (out (h.rest_off hx)),sz] at q
  omega

theorem path_payment (hx : x ∈ mates X ends i) (hy : y ∈ mates X ends i)
    (diff : x ≠ y) (away : ¬G.Adj x y)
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
    apply extend (h.repair _ yy) xT
    intro a ha out
    rcases mem_insert.mp ha with rfl|m
    · exact fun e => away e.symm
    · exact (out (sy m)).elim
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
