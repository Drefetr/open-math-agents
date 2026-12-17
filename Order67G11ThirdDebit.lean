import Order67G11ThirdData
import Order67G11ThirdSpoke
import Order67G11SurgeSmall

namespace Erdos151.Order67.G11.Frontier.Transfer.Third
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core Pair
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

def rich (G : SimpleGraph (Fin 67)) (x v : Fin 67) := Bare G x v ∧ 12 ≤ bareDegree G v

noncomputable def cost (G : SimpleGraph (Fin 67)) (x v : Fin 67) : Nat :=
  (if G.Adj x v ∧ v ∉ live G univ then 3 else 0) + (if rich G x v then 2 else 0)

def charge (d b : Nat) : Nat :=
  Shape.square.weight b + if b = 10 ∧ (d = 12 ∨ d = 13) then 3 else 0

theorem price_at (h3 : IncludesThree G) (hd : ∀ v, G.degree v ≤ 13)
    (x : Fin 67) {R : Finset (Fin 67)} (eq : R = univ.erase x)
    {c : R → R → Bool} (P : LeafPlan G (Function.Embedding.subtype (· ∈ R)) c)
    (b : Bool) (sym : ∀ x y, c x y = c y x) (v : R) :
    charge (G.degree v.val) (bareDegree G v.val) ≤
      Shape.square.weight ((P.comparison b sym).degree v) + cost G x v.val +
        (if v ∈ lost P b then 3 else 0) := by
  let J := P.comparison b sym
  have inh : bareContacts G R v.val ≤ J.degree v := by
    apply degree_inherit
    exact fun i j a => Or.inl ⟨a.1,fun ⟨z,vz,uz⟩ => a.2 ⟨z,vz.symm,uz.symm⟩⟩
  have sub : bareContacts G R v.val + (if Bare G x v.val then 1 else 0) = bareDegree G v.val := by
    have a := bareContacts_partition (G := G) (I := univ) (H := R) v.val
    have flip : Bare G v.val x ↔ Bare G x v.val :=
      ⟨fun e => ⟨e.1.symm,fun ⟨y,p,q⟩ => e.2 ⟨y,q,p⟩⟩,
       fun e => ⟨e.1.symm,fun ⟨y,p,q⟩ => e.2 ⟨y,q,p⟩⟩⟩
    rw [univ_inter,show univ \ R = {x} by ext; simp [eq],add_comm] at a
    rw [show bareContacts G {x} v.val = if Bare G x v.val then 1 else 0 by
          simp only [bareContacts,card_filter,sum_singleton,flip]] at a
    exact a
  by_cases low : bareDegree G v.val ≤ 5
  · have le : ∀ j : Fin 6, Shape.square.weight j.val = 0 := by decide +kernel
    unfold charge
    rw [le ⟨_,Nat.lt_succ_of_le low⟩,if_neg (by omega)]
    exact Nat.zero_le _
  have out : v.val ∉ live G univ := fun h => low (live_low hd h)
  have z := Surge.bare_bound hd v.val
  have plus : bareDegree G v.val = 10 ∧ (G.degree v.val = 12 ∨ G.degree v.val = 13) →
      v ∉ lost P b → ¬ (G.Adj x v.val ∧ ¬Bare G x v.val) → bareContacts G R v.val + 1 ≤ J.degree v := by
    intro d ok gone
    refine degree_bonus P b sym v h3 (by omega) ?_ ok
    intro y hy
    rw [eq]
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    obtain ⟨adj,n⟩ := (mem_filter.mp hy).2
    exact gone ⟨adj.symm,fun a => n ⟨a.1.symm,fun ⟨w,p,q⟩ => a.2 ⟨w,q,p⟩⟩⟩
  have inc : ∀ i : Fin 14, Shape.square.weight i.val ≤
      Shape.square.weight (i.val-1) + 3 + (if 12 ≤ i.val then 2 else 0) := by decide +kernel
  have loss := inc ⟨_,Nat.lt_succ_of_le z⟩
  dsimp only at loss
  change _ ≤ Shape.square.weight (J.degree v) + _ + _
  unfold charge cost rich
  simp only [out,not_false_eq_true,and_true]
  split
  next extra =>
    rw [extra.1]
    have bonus : Shape.square.weight 10 + 3 = Shape.square.weight 11 := by decide
    rw [bonus]
    by_cases clear : ¬ (G.Adj x v.val ∧ ¬Bare G x v.val)
    · by_cases ok : v ∉ lost P b
      · have a := plus extra ok clear
        by_cases p : Bare G x v.val
        · have hh := Shape.square.mono (show 10 ≤ J.degree v by rw [if_pos p] at sub;omega)
          rw [if_pos p.1,← bonus]
          omega
        rw [if_neg p] at sub
        exact le_trans (Shape.square.mono (show 11 ≤ J.degree v by omega)) (by omega)
      rw [if_pos (not_not.mp ok)]
      have hh := Shape.square.mono (show 9 ≤ J.degree v by split at sub <;> omega)
      by_cases p : G.Adj x v.val
      · rw [if_pos p,← bonus]
        have : Shape.square.weight 10 = 1 := by decide
        omega
      rw [if_neg (fun hb => p hb.1)] at sub
      have ff := Shape.square.mono (show 10 ≤ J.degree v by omega)
      rw [← bonus];omega
    obtain ⟨a,hb⟩ := not_not.mp clear
    rw [if_neg hb] at sub
    rw [if_pos a,← bonus]
    have hh := Shape.square.mono (show 10 ≤ J.degree v by omega)
    omega
  by_cases adj : Bare G x v.val
  · rw [if_pos adj] at sub
    have h := Shape.square.mono (show bareDegree G v.val - 1 ≤ J.degree v by omega)
    rw [if_pos adj.1]
    simp only [adj,true_and]
    omega
  rw [if_neg adj] at sub
  have h := Shape.square.mono (show bareDegree G v.val ≤ J.degree v by omega)
  omega

theorem price_full (h3 : IncludesThree G)
    {R : Finset (Fin 67)} (eq : R = univ)
    {c : R → R → Bool} (P : LeafPlan G (Function.Embedding.subtype (· ∈ R)) c)
    (b : Bool) (sym : ∀ x y, c x y = c y x) (v : R) :
    charge (G.degree v.val) (bareDegree G v.val) ≤
      Shape.square.weight ((P.comparison b sym).degree v) + 0 +
        (if v ∈ lost P b then 3 else 0) := by
  subst R
  let J := P.comparison b sym
  have inh : bareDegree G v.val ≤ J.degree v := by
    apply degree_inherit G univ
    exact fun i j a => Or.inl ⟨a.1,fun ⟨z,vz,uz⟩ => a.2 ⟨z,vz.symm,uz.symm⟩⟩
  have le := Shape.square.mono inh
  change _ ≤ Shape.square.weight (J.degree v) + _ + _
  unfold charge
  split
  next hh =>
    by_cases ok : v ∈ lost P b
    · rw [if_pos ok];omega
    have big : bareDegree G v.val + 1 ≤ J.degree v :=
      degree_bonus P b sym v h3 (by omega) (subset_univ _) ok
    have e : Shape.square.weight 10 + 3 = Shape.square.weight 11 := by decide
    rw [hh.1,e]
    exact le_trans (Shape.square.mono (show 11 ≤ J.degree v by omega)) (by omega)
  omega

#print axioms price_at
end Erdos151.Order67.G11.Frontier.Transfer.Third
