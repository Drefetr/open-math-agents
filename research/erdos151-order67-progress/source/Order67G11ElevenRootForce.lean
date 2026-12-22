import Order67G11ElevenRootFiniteBase
import Order67G11ElevenRootProtect
import Order67G11ZeroPhysical
import Order67G11PureSmall

/-! Give a concrete private neighbour for each certified obligation.
The witness also records what prevents the extra vertex from being safe. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G11Core G12 ZeroCover Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical

variable {n : Nat}

structure View (G : SimpleGraph (Fin 67)) (x : Fin 67) (p : Fin n ↪ Fin 67) : Prop where
  h4 : G.CliqueFree 4
  pure : G.degree x = bareDegree G x
  cap : ∀ U, Safe G U → U.card ≤ 13
  d : G.degree x = 11
  hz : ∀ i, p i ∈ Z G x

variable {G : SimpleGraph (Fin 67)} {x y : Fin 67} {p : Fin n ↪ Fin 67}

noncomputable def debit (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (p : Fin n ↪ Fin 67) (y : Fin 67) := ∑ i, hits G x y (p i)

private theorem edge_unique {U : List (Fin n)} (hy : y ∈ S G x)
    (sub : U ⊆ (physical G x p).nodes y)
    (one : ∀ e ∈ edges (drawn G p), within U e = true →
      ((physical G x p).supports e).card ≤ 1)
    {a : Fin 67} (ha : a ∈ (S G x).erase y) {i j : Fin n} (hi : i ∈ U)
    (hj : j ∈ U) (lt : i < j) (ij : G.Adj (p i) (p j))
    (ai : p i ∈ J G x a) (aj : p j ∈ J G x a) : False := by
  have edge : (i,j) ∈ edges (drawn G p) := by
    simp only [edges,Excess.pairs,List.mem_filter,List.mem_flatMap,List.mem_map,drawn_iff]
    exact ⟨⟨j,List.mem_finRange _,i,⟨List.mem_finRange _,decide_eq_true lt⟩,rfl⟩,ij⟩
  have hy' : y ∈ (physical G x p).supports (i,j) :=
    (Data.supports_iff _ _ _).mpr
      ⟨hy,(Data.nodes_iff _ _ _).mp (sub hi),(Data.nodes_iff _ _ _).mp (sub hj)⟩
  have ha' : a ∈ (physical G x p).supports (i,j) :=
    (Data.supports_iff _ _ _).mpr ⟨(mem_erase.mp ha).2,decide_eq_true ai,decide_eq_true aj⟩
  have le := one (i,j) edge (by simp [within,hi,hj])
  exact (mem_erase.mp ha).1 (card_le_one.mp le a ha' y hy')

namespace View
variable (H : View G x p)
include H

theorem forced_contact (hy : y ∈ S G x) {z : Fin n}
    (force : Forced (physical G x p) (drawn G p) y z) :
    ∃ q ∈ P G x y, G.Adj (p z) q ∧ (Bare G (p z) q ∨
      ∃ a ∈ (S G x).erase y, G.Adj (p z) a ∧ G.Adj q a) := by
  obtain ⟨U,nd,sub,sz,one,out,away⟩ := force
  let C := U.toFinset.map p
  have sc : C ⊆ J G x y := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    exact of_decide_eq_true ((Data.nodes_iff _ _ _).mp (sub (List.mem_toFinset.mp hi)))
  have count : C.card = m G x y := by
    rw [show C.card = U.length by simp [C,List.toFinset_card_of_nodup nd]]
    exact sz
  refine protect_with H.h4 H.pure H.cap hy (H.hz z) sc count ?_ ?_ ?_
  · intro u hu v hv uv a ha au av
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    have h := List.mem_toFinset.mp hi
    have g := List.mem_toFinset.mp hj
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => uv.ne (congrArg p e)) with lt | gt
    · exact edge_unique hy sub one ha h g lt uv au av
    · exact edge_unique hy sub one ha g h gt uv.symm av au
  · intro h
    have b : (physical G x p).belongs y z = true := decide_eq_true (sc h)
    rw [out] at b
    contradiction
  · intro v hv e
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    have a := (drawn_iff _ _ _ _).mpr e
    rw [away i (List.mem_toFinset.mp hi)] at a
    contradiction

theorem forced_le (hy : y ∈ S G x) :
    (univ.filter (Forced (physical G x p) (drawn G p) y)).card ≤ debit G x p y := by
  rw [card_filter]
  apply sum_le_sum
  intro z _
  split
  next f =>
    obtain ⟨q,hq,e,_⟩ := H.forced_contact hy f
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩⟩
  next => exact Nat.zero_le _

#print axioms forced_le
end View
end Erdos151.Order67.G11.PureAnchor.Eleven
