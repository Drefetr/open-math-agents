import Order67G11PrivateBasic

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v

theorem extend {R T : Finset V} (u : Safe G (insert x R)) (t : Safe G T)
    (off : ∀ a ∈ T, a ∉ R → ¬G.Adj x a) : Safe G (insert x T) := by
  have ins {a} (ha : a ∈ T) (e : G.Adj x a) : a ∈ insert x R :=
    mem_insert_of_mem (by_contra fun m => off a ha m e)
  apply safe_insert t
  · intro a ha e
    exact u.2 _ (mem_insert_self _ _) a (ins ha e.1) e
  · intro a ha b hb e
    exact u.1 _ (mem_insert_self _ _) a (ins ha e.1) b (ins hb e.2.1) e

namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem cardS : (S).card = 13 := (G.card_neighborFinset_eq_degree _).trans h.size

theorem edge_support (hx : x ∈ X) (ix : i ∈ ends x) (jx : j ∈ ends x)
    (T : Finset V) (small : T ⊆ S \ ends x)
    (free : G.Adj (p i) (p j) → ∀ a ∈ T, ¬(G.Adj a (p i) ∧ G.Adj a (p j))) :
    Safe G (insert (p j) (insert (p i) (insert x T))) ∨ Bare G (p i) (p j) := by
  have hi := h.sub x hx ix
  have hj := h.sub x hx jx
  have t : Safe G T := by
    have sub : T ⊆ insert x (S \ ends x) := small.trans (subset_insert _ _)
    exact ⟨fun _ ha _ hb _ hc => (h.repair _ hx).1 _ (sub ha) _ (sub hb) _ (sub hc),
      fun _ ha _ hb => (h.repair _ hx).2 _ (sub ha) _ (sub hb)⟩
  have step := extend (h.repair x hx) t (fun a ha e => (e (small ha)).elim)
  have cut (k) (hk : k ∈ ends x) (a) (ha : a ∈ T) : a ∈ (S).erase k :=
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp (small ha)).2 (h.symm ▸ hk),(mem_sdiff.mp (small ha)).1⟩
  have left (k) (hk : k ∈ ends x) : Safe G (insert (p k) (insert x T)) := by
    apply extend (h.priv_safe (h.sub _ hx hk)) step
    intro a ha e
    rcases mem_insert.mp ha with rfl|m
    · exact h.priv_miss hx hk
    · exact (e (cut k hk a m)).elim
  by_cases bare : Bare G (p i) (p j)
  · exact Or.inr bare
  apply Or.inl
  have f (u : G.Adj (p i) (p j)) (a) (ha : a ∈ insert x T) (e : G.Adj (p j) a) : ¬ G.Adj (p i) a := by
    rcases mem_insert.mp ha with rfl|m
    · exact (h.priv_miss hx jx e).elim
    · exact fun w => free u _ m ⟨w.symm,e.symm⟩
  apply safe_insert (left i ix)
  · intro a ha e
    rcases mem_insert.mp ha with rfl|m
    · exact bare ⟨e.1.symm,fun ⟨w,u,v⟩ => e.2 ⟨w,v,u⟩⟩
    · exact (left j jx).2 _ (mem_insert_self _ _) _ (mem_insert_of_mem m) e
  · rintro a ha b hb ⟨ja,jb,ab⟩
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|w
    · exact ab.ne rfl
    · exact f ja.symm _ w jb ab
    · exact f jb.symm _ u ja ab.symm
    · exact (left j jx).1 _ (mem_insert_self _ _) _ (mem_insert_of_mem u) _
        (mem_insert_of_mem w) ⟨ja,jb,ab⟩

theorem support_of_triangle (hi : i ∈ S) (hj : j ∈ S)
    (e : G.Adj (p i) (p j)) (hk : k ∈ S) (ki : G.Adj k (p i)) (kj : G.Adj k (p j)) :
    k ∈ shared G v p i j := by
  have b := h.clean hk (h.priv_out hi) (h.priv_out hj) ki kj e
    (h.priv_clean hi) (h.priv_clean hj)
  have a : k ≠ i := by
    rintro rfl
    exact (h.priv k hi).2.2 ⟨p j,e.symm,kj.symm⟩
  have c : k ≠ j := by
    rintro rfl
    exact (h.priv k hj).2.2 ⟨p i,e,ki.symm⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hk,b,ki,a⟩,mem_filter.mpr ⟨hk,b,kj,c⟩⟩

theorem forced (hx : x ∈ X) (ix : i ∈ ends x) (jx : j ∈ ends x) (ne : i ≠ j) :
    Bare G (p i) (p j) ∨ (G.Adj (p i) (p j) ∧ (shared G v p i j).Nonempty) := by
  have hi := h.sub x hx ix
  have hj := h.sub x hx jx
  let T := S \ ends x
  have cnt : T.card=11 := by unfold T; rw [card_sdiff_of_subset (h.sub x hx),h.cardS,h.two x hx]
  have px : p i ≠ x := h.priv_ne hi hx
  have qx : p j ≠ x := h.priv_ne hj hx
  have qp : p j ≠ p i := fun e => ne (h.priv_inj hi hj e.symm)
  have no : ¬ Safe G (insert (p j) (insert (p i) (insert x T))) := by
    intro good
    have le := h.cap _ good
    have out {a} (ha : a ∉ S) : a ∉ T := fun z => ha (mem_sdiff.mp z).1
    rw [card_insert_of_notMem (by simp [qp,qx,out (h.priv_off hj)]),
      card_insert_of_notMem (by simp [px,out (h.priv_off hi)]),
      card_insert_of_notMem (out (h.rest_off hx)),cnt] at le
    omega
  by_cases m : G.Adj (p i) (p j) ∧ (shared G v p i j).Nonempty
  · exact .inr m
  apply Or.inl
  exact (h.edge_support hx ix jx T Subset.rfl
    (fun e a ha t => m ⟨e,a,h.support_of_triangle hi hj e (mem_sdiff.mp ha).1 t.1 t.2⟩)).resolve_left no

theorem forced_adj (hx : x ∈ mates X ends i) : G.Adj (p i) (p (opp ends i x)) :=
  (h.forced (mem_filter.mp hx).1 (mem_filter.mp hx).2 (h.both hx)
    (h.pair hx).2.1).elim (·.1) (·.1)

end Assignment
end Erdos151.Order67.G11.PrivatePath
