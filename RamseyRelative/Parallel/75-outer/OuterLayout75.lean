import R6Contracts
import Mathlib.Data.Fintype.EquivFin

/-! Fixed offsets and repeated prescriptions. Different copies reuse the
same prescription at a class point, including at coincident homes. -/

namespace Price58.R6.Outer75
open Finset Sum Walk Contracts
noncomputable section

structure Plan (V : Type) [DecidableEq V] (h : ℕ) where
  D : Design V h
  C : CoreKit h
  L : LayerKit C

namespace Plan
variable {V : Type} [DecidableEq V] {h : ℕ} (p : Plan V h)

abbrev Q := p.C.M ⊕ Fin 3
abbrev Y := ↥p.L.Y
abbrev Copies := ↥p.D.S × p.Y

/-- A nonroot sees at most all core and private vertices, plus one marker.
The last summand leaves room to extend maps from a nonexhaustive layer. -/
def bonus := Fintype.card p.C.M + Fintype.card p.Copies + 4 +
  3 * (Fintype.card p.C.M + 3) + 1 + Fintype.card p.L.U
abbrev Marker := p.Q ⊕ (Fin 3 × Fin p.bonus)
abbrev Fixed := p.C.M ⊕ p.Marker ⊕ p.Copies
def e := Fintype.card p.Fixed
def w := Fintype.card p.Marker

def debit (j : V) : ℕ :=
  if j = p.D.zero then p.w + 1 else (p.D.S.filter (fun i => p.D.home i = j)).card * p.L.k

def threshold :=
  (p.w + 1 + p.D.S.card * p.L.k) + (p.e + p.D.S.card + 5 + Fintype.card p.Y * (p.e + 3))

variable (m : ℕ)
def n (j : V) := m - p.debit j
abbrev Point := {a : V × Fin m // a.2.val < p.n m a.1}
abbrev U := p.C.M ⊕ p.Marker ⊕ p.Copies ⊕ p.Point m
instance : DecidableEq (p.U m) := Classical.typeDecidableEq _

def f : p.C.M ↪ p.U m := .inl
def mark : p.Marker ↪ p.U m := Function.Embedding.inl.trans .inr
def priv : p.Copies ↪ p.U m := Function.Embedding.inl.trans (Function.Embedding.inr.trans .inr)
def point : p.Point m ↪ p.U m := Function.Embedding.inr.trans (Function.Embedding.inr.trans .inr)
def fixed : p.Fixed ↪ p.U m :=
  .sumMap (.refl _) (.sumMap (.refl _) .inl)
def put (i : ↥p.D.S) : p.Y ↪ p.U m :=
  (⟨fun y => (i,y), fun _ _ h => congrArg Prod.snd h⟩ : p.Y ↪ p.Copies).trans (p.priv m)

def slot (j : V) : Fin (p.n m j) ↪ p.Point m where
  toFun t := ⟨(j,⟨t.val,lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩),t.isLt⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (fun a : p.Point m => a.val.2.val) eq)

def tag : p.U m → V
  | inl _ | inr (inl _) => p.D.zero
  | inr (inr (inl a)) => p.D.home a.1
  | inr (inr (inr a)) => a.val.1

def M := univ.map (p.f m)
def W := univ.map (p.mark m)
def extra := univ.map (p.fixed m)
def cls (j : V) := univ.map ((p.slot m j).trans (p.point m))
def layer (i : V) := if hi : i ∈ p.D.S then univ.map (p.put m ⟨i,hi⟩) else ∅

theorem layer_eq (i : ↥p.D.S) : p.layer m i = univ.map (p.put m i) := by
  simp [layer, i.property]

theorem layer_mem {i : V} (hi : i ∈ p.D.S) {x : p.U m} (hx : x ∈ p.layer m i) :
    ∃ y, p.put m ⟨i,hi⟩ y = x := by
  rw [p.layer_eq m ⟨i,hi⟩] at hx
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact ⟨y,rfl⟩

theorem cls_mem {j : V} {x : p.U m} (hx : x ∈ p.cls m j) :
    ∃ t, p.point m (p.slot m j t) = x := by
  obtain ⟨t,_,rfl⟩ := mem_map.mp hx
  exact ⟨t,rfl⟩

theorem cls_card (j : V) : (p.cls m j).card = p.n m j := by simp [cls]
theorem extra_card : (p.extra m).card = p.e := by simp [extra,e]

private theorem debit_le (j : V) : p.debit j ≤ p.w + 1 + p.D.S.card * p.L.k := by
  unfold debit
  split
  · omega
  · exact le_trans (Nat.mul_le_mul_right _ (card_filter_le _ _)) (Nat.le_add_left _ _)

theorem room (hm : p.threshold ≤ m) (j : V) :
    p.debit j ≤ m ∧ h ≤ p.n m j ∧ Fintype.card p.Y * (p.e + 3) ≤ p.n m j := by
  have := p.debit_le j
  have := p.D.large
  unfold threshold at hm
  unfold n
  omega

theorem cover (x : p.U m) (hx : ∀ j, x ∉ p.cls m j) : x ∈ p.extra m := by
  rcases x with x | w | a | ⟨⟨v,t⟩,ht⟩
  · exact mem_map.mpr ⟨inl x,mem_univ _,rfl⟩
  · exact mem_map.mpr ⟨inr (inl w),mem_univ _,rfl⟩
  · exact mem_map.mpr ⟨inr (inr a),mem_univ _,rfl⟩
  · exact False.elim (hx v (mem_map.mpr ⟨⟨t.val,ht⟩,mem_univ _,rfl⟩))

theorem parts : p.extra m ⊆ p.M m ∪ p.W m ∪ p.D.S.biUnion (p.layer m) := by
  intro x hx
  obtain ⟨x | w | ⟨i,y⟩,_,rfl⟩ := mem_map.mp hx
  · exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨x,mem_univ _,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨w,mem_univ _,rfl⟩))
  · refine mem_union_right _ (mem_biUnion.mpr ⟨i.val,i.property,?_⟩)
    rw [p.layer_eq]
    exact mem_map.mpr ⟨y,mem_univ _,rfl⟩

private theorem exists_private : Nonempty p.Y := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (p.L.Y.disjSum (∅ : Finset (Fin 3))).card from by
    have above := p.L.surplus 0 p.C.signals.u
    exact lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le above (card_filter_le _ _)))
  cases x with
  | inl y => exact ⟨⟨y,inl_mem_disjSum.mp hx⟩⟩
  | inr _ => simp at hx

/-- One injection per class, with an arbitrary private label on padding. -/
def tickets (hm : p.threshold ≤ m) (j : V) :
    p.Y × Fin (p.e + 3) ↪ Fin (p.n m j) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (p.room m hm j).2.2))

def pick (hm : p.threshold ≤ m) (a : p.Point m) : p.Y :=
  Function.extend (p.tickets m hm a.val.1) Prod.fst (fun _ => Classical.choice p.exists_private)
    ⟨a.val.2.val,a.property⟩

theorem pick_slot (hm : p.threshold ≤ m) (j : V) (y : p.Y) (t : Fin (p.e + 3)) :
    p.pick m hm (p.slot m j (p.tickets m hm j (y,t))) = y :=
  (p.tickets m hm j).injective.extend_apply Prod.fst (fun _ => Classical.choice p.exists_private) (y,t)

def pool (y : p.Y) : Finset p.L.U := Classical.choose (p.L.cover y y.property)

theorem pool_spec (y : p.Y) : p.pool y ⊆ p.L.Y ∧ y.val ∈ p.pool y ∧
    (p.pool y).card = p.L.k ∧ p.L.G.oldPart.Free (p.pool y) :=
  Classical.choose_spec (p.L.cover y y.property)

end Plan
end
end Price58.R6.Outer75
