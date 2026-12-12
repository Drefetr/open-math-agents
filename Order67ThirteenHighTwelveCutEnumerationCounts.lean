import Order67ThirteenHighTwelveCutEnumeration

/-! Enumerate sorted rows using a checked menu and five running column counts. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

structure ColumnTally where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def ColumnTally.get (t : ColumnTally) : Nat → Nat
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c
  | 3 => t.d
  | _ => t.e

def ColumnTally.add (t u : ColumnTally) : ColumnTally :=
  ⟨t.a+u.a,t.b+u.b,t.c+u.c,t.d+u.d,t.e+u.e⟩

theorem ColumnTally.get_add (t u : ColumnTally) (j : Nat) :
    (t.add u).get j = t.get j + u.get j := by
  cases j with
  | zero => rfl
  | succ j => cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl

structure MenuRow where
  mask : Nat
  cost : Nat
  leaf : Nat
  tally : ColumnTally
  deriving DecidableEq, Repr

def MenuRow.Valid (v : Nat) (o : MenuRow) : Prop :=
  o.mask = v ∧ o.cost = rowWeight v ∧ o.leaf = (if isLeafRow v then 1 else 0) ∧
    ∀ j : Fin 5, o.tally.get j = (if v.testBit j.val then 1 else 0)
instance (v : Nat) (o : MenuRow) : Decidable (MenuRow.Valid v o) := by
  unfold MenuRow.Valid
  infer_instance

def completeMenu (r core : Nat) (menu : List MenuRow) : Prop :=
  ∀ v : Fin (2^r), maskAllowed r core v.val = true → ∃ o ∈ menu, o.Valid v.val

instance (r core : Nat) (menu : List MenuRow) : Decidable (completeMenu r core menu) := by
  unfold completeMenu
  infer_instance

def tallyRows (r core : Nat) (found : Nat → Bool) (menu : List MenuRow) :
    Nat → Nat → Nat → Nat → ColumnTally → List Nat → Bool
  | 0, _, budget, leaves, t, rev =>
    if 4 ≤ leaves ∧ sumBelow (fun j => 2-t.get j) r ≤ budget ∧
      anyBelow (fun j => decide (5 ≤ pop13 (packedMask core j) + t.get j)) r = true
    then found (packMasks rev.reverse) else true
  | n+1, first, budget, leaves, t, rev =>
    if leaves+(n+1) < 4 then true else
    menu.all (fun o => if first ≤ o.mask ∧ o.cost ≤ budget then
      tallyRows r core found menu n o.mask (budget-o.cost) (leaves+o.leaf) (t.add o.tally) (o.mask::rev)
      else true)

private theorem sumBelow_congr (n : Nat) {a b : Nat → Nat} (h : ∀ j < n, a j = b j) :
    sumBelow a n = sumBelow b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow,sumBelow,ih (fun j hj => h j (by omega)),h n (by omega)]

private theorem anyBelow_congr (n : Nat) {a b : Nat → Bool} (h : ∀ j < n, a j = b j) :
    anyBelow a n = anyBelow b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [anyBelow,anyBelow,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem tallyRows_covers {r core : Nat} (hr : r ≤ 5) {found : Nat → Bool}
    {menu : List MenuRow} (hMenu : completeMenu r core menu) (rows : List Nat)
    (first budget leaves : Nat) (t : ColumnTally) (rev : List Nat)
    (ht : ∀ j < r, t.get j = columnCount rev.reverse j)
    (hOrder : rows.Pairwise (· ≤ ·)) (hFirst : ∀ v ∈ rows, first ≤ v)
    (hValid : ∀ v ∈ rows, v < 2^r ∧ maskAllowed r core v = true)
    (hLeaves : 4 ≤ leaves + rows.countP isLeafRow)
    (hCost : (rows.map rowWeight).sum + columnShortage r (rev.reverse++rows) ≤ budget)
    (hTen : tenCore r core (rev.reverse++rows) = true)
    (hCheck : tallyRows r core found menu rows.length first budget leaves t rev = true) :
    found (packMasks (rev.reverse++rows)) = true := by
  induction rows generalizing first budget leaves t rev with
  | nil =>
    simp only [List.countP_nil,Nat.add_zero] at hLeaves
    simp only [List.map_nil,List.sum_nil,Nat.zero_add,List.append_nil] at hCost
    simp only [List.append_nil] at hTen ⊢
    have hS : sumBelow (fun j => 2-t.get j) r = columnShortage r rev.reverse :=
      sumBelow_congr _ (fun j hj => by rw [ht j hj])
    have hT : anyBelow (fun j => decide (5 ≤ pop13 (packedMask core j) + t.get j)) r =
        tenCore r core rev.reverse := anyBelow_congr _ (fun j hj => by rw [ht j hj])
    simpa [tallyRows,hS,hT,hLeaves,hCost,hTen] using hCheck
  | cons z zs ih =>
    obtain ⟨hzNext,hTail⟩ := List.pairwise_cons.mp hOrder
    obtain ⟨hzBound,hzOK⟩ := hValid z (by simp)
    obtain ⟨o,ho,hm,hc,hl,hd⟩ := hMenu ⟨z,hzBound⟩ hzOK
    have hzFirst := hFirst z (by simp)
    have hzCost : rowWeight z ≤ budget := by simp only [List.map_cons,List.sum_cons] at hCost; omega
    have hLen := List.countP_le_length (p := isLeafRow) (l := z::zs)
    have hEnough : ¬leaves+(zs.length+1) < 4 := by simp only [List.length_cons] at hLen; omega
    simp only [List.length_cons,tallyRows,if_neg hEnough] at hCheck
    have hn := List.all_eq_true.mp hCheck o ho
    change o.mask = z at hm
    change o.cost = rowWeight z at hc
    change o.leaf = _ at hl
    simp only [hm,hc,hl,if_pos (And.intro hzFirst hzCost)] at hn
    have hAll : (z::rev).reverse++zs = rev.reverse++z::zs := by simp
    rw [← hAll]
    apply ih z (budget-rowWeight z) _ (t.add o.tally) (z::rev) _ hTail hzNext
      (fun v hv => hValid v (by simp [hv])) _ _ (hAll ▸ hTen) hn
    · intro j hj
      have he := hd (⟨j,by omega⟩ : Fin 5)
      change o.tally.get j = (if z.testBit j then 1 else 0) at he
      simp [ColumnTally.get_add,ht j hj,he,columnCount,List.countP_append]
    · simp only [List.countP_cons] at hLeaves
      omega
    · rw [hAll]
      simp only [List.map_cons,List.sum_cons] at hCost
      omega

def tallyCovers (r core : Nat) (found : Nat → Bool) (menu : List MenuRow) : Bool :=
  tallyRows r core found menu (13-r) 0 2 0 ⟨0,0,0,0,0⟩ []

theorem tallyCovers_sound {r core : Nat} (hr : r ≤ 5) {found : Nat → Bool}
    {menu : List MenuRow} (hm : completeMenu r core menu) (hc : tallyCovers r core found menu = true)
    {rows : List Nat} (h : CandidateRows r core rows) : found (packMasks rows) = true := by
  obtain ⟨hn,ho,hv,hl,hcst,ht⟩ := h
  have hz (j : Nat) (_ : j < r) : (ColumnTally.mk 0 0 0 0 0).get j = columnCount [].reverse j := by
    cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => rfl
        | succ j => cases j <;> rfl
  apply tallyRows_covers hr hm rows 0 2 0 ⟨0,0,0,0,0⟩ [] hz ho (fun _ _ => Nat.zero_le _) hv
    (by simpa using hl) (by simpa using hcst) (by simpa using ht)
  rwa [hn]

#print axioms tallyCovers_sound
end Erdos151.Order67.RankTwelveSupport
