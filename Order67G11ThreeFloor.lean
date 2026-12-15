import Order67G11ThreePaths
import Order67G11ThreeFour
import Order67G11FrontierTrianglePath

/-! With eleven singletons, each double avoiding all singletons has the
same pair of endpoints. There are at most two such doubles. For each
private representative, the other doubles force adjacency to a sufficient
number of the exceptional doubles. -/
namespace Erdos151.Order67.G11.Three
open Finset SimpleGraph G12
open scoped Classical

namespace Repairs
variable {G : SimpleGraph (Fin 67)} {v : Fin 67} {ends : Fin 67 → Finset (Fin 67)}
    {A X : Finset (Fin 67)} {p : Fin 67 → Fin 67} (R : Repairs G v ends A X p)
include R

theorem budget (hd : ∀ i, G.degree i ≤ 13) : X.card + 2*A.card ≤ 63 := by
  let S := G.neighborFinset v
  let M := S \ A
  let B := X.filter (fun x => ends x ⊆ M)
  let Y := X \ B
  have size : S.card = 13 := by unfold S; rw [card_neighborFinset_eq_degree,R.degree]
  have big := R.large
  have number : M.card + A.card = 13 := (card_sdiff_add_card_eq_card (show A ⊆ S from R.inside)).trans size
  have m : M.card ≤ 2 := by omega
  have sub : B ⊆ X := filter_subset _ _
  have sy : Y ⊆ X := sdiff_subset
  have hit (x) (hx : x ∈ Y) : ∃ i ∈ ends x, i ∈ A := by
    by_contra! bad
    apply (mem_sdiff.mp hx).2
    exact mem_filter.mpr ⟨sy hx,fun i hi => mem_sdiff.mpr ⟨R.sub x (sy hx) hi,bad i hi⟩⟩
  have all (x) (hx : x ∈ B) : ends x = M :=
    eq_of_subset_of_card_le (mem_filter.mp hx).2 (by rw [R.two x (sub hx)]; exact m)
  have eq (x) (hx : x ∈ B) : M.card = 2 := by rw [← all x hx,R.two x (sub hx)]
  have none : 12 ≤ A.card → B.card = 0 := by
    intro many
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    have := eq x hx
    omega
  have apart {x y} (hx : x ∈ B) (hy : y ∈ B) : ¬ G.Adj x y := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < M.card by rw [eq x hx]; decide)
    exact R.double_apart (sub hx) (sub hy) (i:=i) (by rwa [all x hx]) (by rwa [all y hy])
  have b2 : B.card ≤ 2 := by
    by_contra! large
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp large
    exact R.data.triple R.four R.cap R.degree m (R.out (sub hx)) (R.out (sub hy)) (R.out (sub hz))
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2 xy xz yz
      (apart hx hy) (apart hx hz) (apart hy hz)
  have db : Disjoint B Y := disjoint_left.mpr fun _ hb hy => (mem_sdiff.mp hy).2 hb
  have enough := Frontier.path_bound R.four hd S Y size A R.inside big p R.private_inj
    R.private_disjoint (R.double_disjoint.mono_left sy)
    (not_anchor _ (sy.trans R.out)) R.private_adj ends (fun x hx => R.sub x (sy hx))
    (fun x hx => R.two x (sy hx)) (R.unique sy hit)
    (fun x hx i ix j jx => R.private_edge (sy hx) ix jx)
    (fun x hx y hy i j k => R.path (sy hx) (sy hy) (i:=i) (j:=j) (k:=k))
    (fun x hx y hy z hz i j k => R.triangle (sy hx) (sy hy) (sy hz) (i:=i) (j:=j) (k:=k))
    B b2 none (not_anchor _ (sub.trans R.out)) (R.double_disjoint.mono_left sub) db hit
  rw [← card_sdiff_add_card_eq_card sub]
  apply enough
  intro j hj
  let I := M.filter fun i => ∃ x ∈ Y, ends x = {i,j}
  change I.card + B.card ≤ 2 + (B.filter (G.Adj (p j))).card
  have i2 : I.card ≤ 2 := (card_le_card (filter_subset _ _)).trans m
  by_cases empty : B.card = 0
  · omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  have m := eq a ha
  by_cases many : I.card = 2
  · have eq : I = M := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    obtain ⟨i,k,ik,em⟩ := card_eq_two.mp m
    have hi : i ∈ I := by simp [eq,em]
    have hk : k ∈ I := by simp [eq,em]
    obtain ⟨x,hx,u⟩ := (mem_filter.mp hi).2
    obtain ⟨z,hz,w⟩ := (mem_filter.mp hk).2
    have jk : j ≠ k := fun h => (mem_sdiff.mp (mem_filter.mp hk).1).2 (h ▸ hj)
    have all' : B.filter (G.Adj (p j)) = B := by
      refine filter_eq_self.mpr ?_
      intro y hy
      exact R.triangle (sy hx) (sub hy) (sy hz) u ((all y hy).trans em) (w.trans (pair_comm _ _)) hj jk
    rw [all']
    omega
  by_contra! bad
  have bb : B.card = 2 := by omega
  have no : ∀ y ∈ B, ¬G.Adj (p j) y := by
    intro y hy yes
    have := card_pos.mpr (show (B.filter (G.Adj (p j))).Nonempty from ⟨y,mem_filter.mpr ⟨hy,yes⟩⟩)
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨im,x,hx,u⟩ := mem_filter.mp hi
  obtain ⟨y,z,yz,eb⟩ := card_eq_two.mp bb
  have hy : y ∈ B := by simp [eb]
  have hz : z ∈ B := by simp [eb]
  have size3 : (insert j M).card ≤ 3 := by have := card_insert_le j M; omega
  refine R.data.quad R.four R.cap R.degree size3
    (R.out (sy hx)) (R.out (sub hy)) (R.out (sub hz)) (R.priv j hj).1 ?_
    ((mem_filter.mp hy).2.trans (subset_insert _ _)) ((mem_filter.mp hz).2.trans (subset_insert _ _)) ?_
    (fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hy)) (fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hz)) (R.private_ne (sy hx) hj)
    yz (R.private_ne (sub hy) hj) (R.private_ne (sub hz) hj)
    (R.double_apart (sy hx) (sub hy) (i:=i) (by simp [u]) (by rwa [all y hy]))
    (R.double_apart (sy hx) (sub hz) (i:=i) (by simp [u]) (by rwa [all z hz]))
    (R.private_apart (sy hx) hj (by simp [u])) (apart hy hz)
    (fun a => no y hy a.symm) (fun a => no z hz a.symm)
  · intro a ha
    rw [u,mem_insert,mem_singleton] at ha
    exact ha.elim (fun e => mem_insert_of_mem (e.symm ▸ im)) (fun e => mem_insert.mpr (.inl e))
  · simp [(R.priv j hj).2]

end Repairs

theorem next_floor (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (d : G.degree v = 13) (b : 9 ≤ bareDegree G v) :
    192 ≤ ∑ x ∈ coverOutsiders G v, (2*contactB G v x + contactU G v x) := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  obtain ⟨ends,F⟩ := exists_assignment_four G v h4 cap d b
  by_contra! bad
  obtain ⟨A,X,p,count,R⟩ := F.of_next h4 cap d (by omega)
  have := R.budget hd
  omega

/-- Backward-compatible bound for the earlier ledger. -/
theorem contact_floor (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (d : G.degree v = 13) (b : 9 ≤ bareDegree G v) :
    190 ≤ ∑ x ∈ coverOutsiders G v, (2*contactB G v x + contactU G v x) :=
  (by decide : 190 ≤ 192).trans (next_floor G v h4 cap d b)

#print axioms next_floor
#print axioms contact_floor
end Erdos151.Order67.G11.Three
