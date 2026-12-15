import Order67G11ThreePairs

/-! Count edges to private representatives forced by two or three
outsiders with overlapping pairs of endpoints. -/
namespace Erdos151.Order67.G11.Three.Repairs
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67} {ends : Fin 67 → Finset (Fin 67)}
    {A X : Finset (Fin 67)} {p : Fin 67 → Fin 67} (R : Repairs G v ends A X p)
    {i j k x y z : Fin 67}

private theorem three_size (i j k : Fin 67) : ({i,j,k} : Finset _).card ≤ 3 := by
  have := card_insert_le i ({j,k} : Finset _)
  have := card_insert_le j ({k} : Finset _)
  rw [card_singleton] at this
  omega

private theorem distinct (jk : j ≠ k) (u : ends x = {i,j}) (w : ends y = {i,k}) : x ≠ y := by
  rintro rfl
  have hj : j ∈ ends x := by simp [u]
  have hk : k ∈ ends x := by simp [w]
  rw [w] at hj
  rw [u] at hk
  simp only [mem_insert,mem_singleton] at hj hk
  grind

include R

theorem path (hx : x ∈ X) (hy : y ∈ X)
    (u : ends x = {i,j}) (w : ends y = {i,k}) (hj : j ∈ A) (hk : k ∈ A)
    (jk : j ≠ k) (no : ¬G.Adj (p j) (p k)) :
    G.Adj (p j) y ∨ G.Adj (p k) x := by
  by_contra! bad
  refine R.data.quad R.four R.cap R.degree (three_size i j k) (R.out hx) (R.out hy)
    (R.priv j hj).1 (R.priv k hk).1 ?_ ?_ ?_ ?_
    (distinct jk u w) (R.private_ne hx hj) (R.private_ne hx hk) (R.private_ne hy hj)
    (R.private_ne hy hk) (fun e => jk (R.private_inj hj hk e))
    (R.double_apart hx hy (i:=i) (by simp [u]) (by simp [w]))
    (R.private_apart hx hj (by simp [u])) (fun a => bad.2 a.symm)
    (fun a => bad.1 a.symm) (R.private_apart hy hk (by simp [w])) no
  · rw [u]; simp
  · rw [w]; grind
  · simp [(R.priv j hj).2]
  · simp [(R.priv k hk).2]

theorem triangle (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (u : ends x = {i,j}) (w : ends y = {i,k}) (q : ends z = {j,k})
    (hj : j ∈ A) (jk : j ≠ k) : G.Adj (p j) y := by
  by_contra bad
  have ij : i ≠ j := by
    rintro rfl
    have := R.two x hx
    simp [u] at this
  have ik : i ≠ k := by
    rintro rfl
    have := R.two y hy
    simp [w] at this
  have xz : x ≠ z := distinct ik (i:=j) (by rw [u,pair_comm]) q
  have yz : y ≠ z := distinct ij (i:=k) (ends:=ends) (by rw [w,pair_comm]) (by rw [q,pair_comm])
  refine R.data.quad R.four R.cap R.degree (three_size i j k) (R.out hx) (R.out hy)
    (R.out hz) (R.priv j hj).1 ?_ ?_ ?_ ?_
    (distinct jk u w) xz (R.private_ne hx hj) yz (R.private_ne hy hj) (R.private_ne hz hj)
    (R.double_apart hx hy (i:=i) (by simp [u]) (by simp [w]))
    (R.double_apart hx hz (i:=j) (by simp [u]) (by simp [q]))
    (R.private_apart hx hj (by simp [u]))
    (R.double_apart hy hz (i:=k) (by simp [w]) (by simp [q]))
    (fun a => bad a.symm) (R.private_apart hz hj (by simp [q]))
  · rw [u]; simp
  · rw [w]; grind
  · rw [q]; simp
  · simp [(R.priv j hj).2]

#print axioms path
#print axioms triangle
end Erdos151.Order67.G11.Three.Repairs
