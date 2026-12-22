import Order67G11PrivateChoices
import Order67G11PrivateHall
import Order67G11ThreeSwap

/-! A pair used by two outsiders forces them to be adjacent. A common
bare contact rules this out, and a third user would give a four-clique.
These facts supply Hall's inequalities for all remaining outsiders. -/
namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v x y z i j : V} {P : Finset V}

variable {p : V → V} {X : Finset V}
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13) (d : G.degree v = 13)
    (priv : ∀ i ∈ G.neighborFinset v, p i ∈ repairGroup G v i ∧ Bare G (p i) i)
    (rest : X ⊆ coverOutsiders G v \ (G.neighborFinset v).image p)

include rest in
theorem outside_rest (hx : x ∈ X) : x ∈ coverOutsiders G v := by
  exact (mem_sdiff.mp (rest hx)).1

include rest in
theorem apart_rest (hx : x ∈ X) (hi : i ∈ G.neighborFinset v) : x ≠ p i := by
  exact fun e => (mem_sdiff.mp (rest hx)).2 (e.symm ▸ mem_image_of_mem p hi)

include h4 cap d priv rest

theorem no_private (hx : x ∈ X) (i) (hi : i ∈ G.neighborFinset v) :
    x ∉ repairGroup G v i := by
  intro h
  have xi := meets_of_mem_repairGroup G v i x
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v) hi h
  have ne := apart_rest rest hx hi
  obtain ⟨hp,b⟩ := priv i hi
  have no : ¬G.Adj x (p i) := fun e => b.2 ⟨x,e,xi⟩
  have rev : ¬G.Adj (p i) x := fun e => no e.symm
  have lim := Three.Assignment.swap_safe h4 cap d {x,p i} {i}
    (insert_subset (outside_rest rest hx) (singleton_subset_iff.mpr (mem_repairGroup.mp hp).1))
    (by simp [sdiff_singleton_eq_erase,(mem_repairGroup.mp h).2.2,(mem_repairGroup.mp hp).2.2])
    (by simp [no,rev])
  rw [card_pair ne,card_singleton] at lim
  omega

theorem shared_pair (hx : x ∈ X) (hy : y ∈ X)
    (a : OptionPair G v x P) (b : OptionPair G v y P) (ne : x ≠ y) : G.Adj x y := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [a.two]; decide)
  obtain ⟨hp,bi⟩ := priv i (a.sub hi)
  have nep := apart_rest rest hx (a.sub hi)
  have nfp := apart_rest rest hy (a.sub hi)
  have xp : ¬G.Adj x (p i) := fun e => bi.2 ⟨x,e,a.adj hi⟩
  have yp : ¬G.Adj y (p i) := fun e => bi.2 ⟨y,e,b.adj hi⟩
  have px : ¬G.Adj (p i) x := fun e => xp e.symm
  have py : ¬G.Adj (p i) y := fun e => yp e.symm
  have ok : Safe G (insert (p i) (G.neighborFinset v \ P)) := by
    refine safe_subset (mem_repairGroup.mp hp).2.2 (insert_subset_insert _ ?_)
    exact fun j hj => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hi),(mem_sdiff.mp hj).1⟩
  by_contra no
  have rev : ¬G.Adj y x := fun e => no e.symm
  have lim := Three.Assignment.swap_safe h4 cap d {x,y,p i} P
    (insert_subset (outside_rest rest hx) (insert_subset (outside_rest rest hy)
      (singleton_subset_iff.mpr (mem_repairGroup.mp hp).1)))
    (by simp [a.safe,b.safe,ok]) (by simp [no,rev,xp,px,yp,py])
  rw [card_insert_of_notMem (by simp [ne,nep]),card_pair nfp,a.two] at lim
  omega

theorem distinct_representatives
    (cost : ∀ x ∈ X, 2*contactB G v x + contactU G v x = 4) :
    ∃ ends, Set.InjOn ends X ∧ ∀ x ∈ X, OptionPair G v x (ends x) := by
  obtain ⟨ends,inj,ok⟩ := match_pairs X (options G v)
    (fun x hx => has_option h4 (cost x hx))
    (fun x hx y hy P a b ne => by
      have A := option_mem.mp a
      have B := option_mem.mp b
      have xy := shared_pair h4 cap d priv rest hx hy A B ne
      have zero : contactB G v x = 0 := by
        refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
        intro j hj
        exact (mem_filter.mp hj).2.2 ⟨y,xy.symm,B.adj (A.required hj)⟩
      have e := cost x hx
      rw [contactU_eq_target_card] at e
      exact two_choices h4 zero (by omega))
    (fun x hx y hy z hz P a b c xy xz yz => by
      have A := option_mem.mp a
      have B := option_mem.mp b
      have C := option_mem.mp c
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [A.two]; decide)
      exact no_triangle_in_neighborSet G i h4
        ((G.mem_neighborFinset _ _).mpr (A.adj hi).symm)
        ((G.mem_neighborFinset _ _).mpr (B.adj hi).symm)
        ((G.mem_neighborFinset _ _).mpr (C.adj hi).symm)
        ⟨shared_pair h4 cap d priv rest hx hy A B xy,
          shared_pair h4 cap d priv rest hx hz A C xz,
          shared_pair h4 cap d priv rest hy hz B C yz⟩)
  exact ⟨ends,inj,fun x hx => option_mem.mp (ok x hx)⟩

#print axioms no_private
#print axioms distinct_representatives
end Erdos151.Order67.G11.PrivatePath
