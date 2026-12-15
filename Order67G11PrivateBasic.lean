import Order67G11PrivateAssignment

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v

noncomputable def mates (X : Finset V) (ends : V → Finset V) (i : V) :=
  X.filter fun x => i ∈ ends x

noncomputable def hid (G : SimpleGraph V) (v : V) (p : V → V) (i : V) :=
  (G.neighborFinset v).filter fun a => Bare G v a ∧ G.Adj a (p i) ∧ a ≠ i

noncomputable def shared (G : SimpleGraph V) (v : V) (p : V → V) (i j : V) :=
  hid G v p i ∩ hid G v p j

noncomputable def opp (ends : V → Finset V) (i x : V) : V :=
  if h : ((ends x).erase i).Nonempty then h.choose else 0

namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem priv_out (hi : i ∈ S) : p i ∈ coverOutsiders G v :=
  (mem_repairGroup.mp (h.priv i hi).1).1

theorem priv_safe (hi : i ∈ S) : Safe G (insert (p i) ((S).erase i)) :=
  (mem_repairGroup.mp (h.priv i hi).1).2.2

theorem priv_off (hi : i ∈ S) : p i ∉ S := fun e =>
  (mem_coverOutsiders.mp (h.priv_out hi)).2 ((G.mem_neighborFinset _ _).mp e)

theorem priv_inj : Set.InjOn p S := by
  intro i hi j hj eq
  by_contra ne
  have h₁ := h.priv_safe hi
  exact h₁.2 _ (mem_insert_self _ _) j (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ne,hj⟩))
    (eq.symm ▸ (h.priv j hj).2 : Bare G (p i) j)

theorem priv_image : (S).image p ⊆ coverOutsiders G v :=
  image_subset_iff.mpr (fun _ hi => h.priv_out hi)

theorem rest_out (hx : x ∈ X) : x ∈ coverOutsiders G v :=
  (mem_sdiff.mp (h.rest hx)).1

theorem rest_off (hx : x ∈ X) : x ∉ S := fun e =>
  (mem_coverOutsiders.mp (h.rest_out hx)).2 ((G.mem_neighborFinset _ _).mp e)

theorem priv_ne (hi : i ∈ S) (hx : x ∈ X) : p i ≠ x := by
  rintro rfl
  exact (mem_sdiff.mp (h.rest hx)).2 (mem_image_of_mem _ hi)

theorem priv_clean (hi : i ∈ S) : k ∉ contactUTarget G v (p i) := by
  intro e
  obtain ⟨a,b,hb,ab⟩ := mem_filter.mp e
  obtain ⟨vk,ik⟩ := (mem_filter.mp a).2
  obtain ⟨vb,ib⟩ := (mem_filter.mp hb).2
  have b₀ := (h.priv i hi).2
  have nk : k ≠ i := by
    rintro rfl
    exact b₀.2 ⟨b,ib.symm,ab.symm⟩
  have nb : b ≠ i := by
    rintro rfl
    exact b₀.2 ⟨k,ik.symm,ab⟩
  exact (h.priv_safe hi).1 _ (mem_insert_self _ _)
    k (mem_insert_of_mem (mem_erase.mpr ⟨nk,(G.mem_neighborFinset _ _).mpr vk⟩))
    b (mem_insert_of_mem (mem_erase.mpr ⟨nb,(G.mem_neighborFinset _ _).mpr vb⟩)) ⟨ik,ib,ab⟩

theorem touch_adj (hx : x ∈ X) (ix : i ∈ ends x) : G.Adj x i :=
  (h.touch x hx i ix).elim (·.1) (fun m => (mem_filter.mp (mem_filter.mp m).1).2.2)

theorem priv_miss (hx : x ∈ X) (ix : i ∈ ends x) : ¬G.Adj (p i) x :=
  fun e => (h.priv i (h.sub x hx ix)).2.2 ⟨x,e.symm,h.touch_adj hx ix⟩

theorem pair (hx : x ∈ mates X ends i) :
    ends x = {i,opp ends i x} ∧ i ≠ opp ends i x ∧ opp ends i x ∈ S := by
  obtain ⟨mx,ix⟩ := mem_filter.mp hx
  obtain ⟨a,e⟩ := card_eq_one.mp (show ((ends x).erase i).card=1 by
    rw [card_erase_of_mem ix,h.two x mx])
  have mem : opp ends i x ∈ (ends x).erase i := by
    have pos : ((ends x).erase i).Nonempty := by rw [e]; simp
    rw [opp,dif_pos pos]
    exact pos.choose_spec
  have eq := mem_singleton.mp (e ▸ mem : opp ends i x ∈ ({a} : Finset V))
  refine ⟨?_,(mem_erase.mp mem).1.symm,h.sub _ mx (mem_of_mem_erase mem)⟩
  exact (insert_erase ix).symm.trans (by rw [e,eq])

theorem opposite_inj (i) : Set.InjOn (opp ends i) (mates X ends i) := by
  intro x hx y hy e
  apply h.unique (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [(h.pair hx).1,(h.pair hy).1,e]

theorem both (hx : x ∈ mates X ends i) : opp ends i x ∈ ends x := by
  rw [(h.pair hx).1]; simp

end Assignment
end Erdos151.Order67.G11.PrivatePath
