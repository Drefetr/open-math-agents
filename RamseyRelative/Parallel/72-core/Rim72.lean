import HostPrice

/-!
The old skeleton uses nine common labels and a separate reference edge.
All three roots are added *after* attaching the senders.  For this last
step only the induced graph on the nine labels is needed.
-/

namespace Price58.R6.Rim72
open FiveIndex Sum Walk Finset

abbrev Base := Fin 9 ⊕ Bool

private def edge : Base → Base → Prop
  | inl x, inl y => ∃ i, SamePair x y (left i) (right i)
  | inr x, inr y => x ≠ y
  | _, _ => False

def base : Graph Base where
  adj := edge
  symm := by
    rintro (x|x) (y|y) h
    · obtain ⟨i,⟨a,b⟩ | ⟨a,b⟩⟩ := h
      · exact ⟨i,.inr ⟨b,a⟩⟩
      · exact ⟨i,.inl ⟨b,a⟩⟩
    · exact h.elim
    · exact h.elim
    · exact Ne.symm h
  loop := by
    rintro (x|x) h
    · obtain ⟨i,⟨a,b⟩ | ⟨a,b⟩⟩ := h
      · exact simple i (a.symm.trans b)
      · exact simple i (b.symm.trans a)
    · exact h rfl

/- No rim edge has a common neighbour among the nine labels. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem no_common : ∀ (i : Fin 10) (z : Fin 9),
    (∃ j, SamePair (left i) z (left j) (right j)) →
    ¬ (∃ j, SamePair (right i) z (left j) (right j)) := by
  unfold SamePair
  decide

theorem base_tri : base.TriangleFree := by
  rintro (x|x) (y|y) (z|z) xy xz yz
  · obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := xy
    · exact no_common i z xz yz
    · exact no_common i z yz xz
  all_goals
    first
    | exact xy | exact xz
    | exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → ¬ b ≠ c) x y z xy xz yz

/-- Only the ten rim colours and the colour of the reference edge are read. -/
def colour : Base → Base → Bool
  | inl x, inl y => decide (∃ i, ((x = left i ∧ y = right i) ∨
      (x = right i ∧ y = left i)) ∧ present false i = true)
  | inr _, inr _ => true
  | _, _ => false

theorem colour_sym (x y : Base) : colour x y = colour y x := by
  cases x <;> cases y <;> try rfl
  simp only [colour]
  congr 1
  apply propext
  exact exists_congr fun _ => and_congr
    ⟨fun h => h.elim (fun p => .inr p.symm) (fun p => .inl p.symm),
     fun h => h.elim (fun p => .inr p.symm) (fun p => .inl p.symm)⟩ Iff.rfl

theorem colour_rim : ∀ i : Fin 10, colour (inl (left i)) (inl (right i)) = present false i := by
  decide

variable {U : Type} (H : Graph U) (f : Fin 9 → U)

private def spokeEdge : U ⊕ Fin 3 → U ⊕ Fin 3 → Prop
  | inl x, inl y => H.adj x y
  | inl x, inr _ => ∃ i, x = f i
  | inr _, inl y => ∃ i, y = f i
  | inr _, inr _ => False

def adjoin : Graph (U ⊕ Fin 3) where
  adj := spokeEdge H f
  symm := by rintro (x|x) (y|y) h <;> first | exact h | exact H.symm h
  loop := by rintro (x|x) h <;> first | exact h | exact H.loop x h

theorem free : (adjoin H f).Free (roots U) := by
  rintro (x|x) hx (y|y) hy e <;> first | exact left_old x hx | exact left_old y hy | exact e

variable (induced : ∀ x y, H.adj (f x) (f y) ↔ base.adj (inl x) (inl y))
include induced

theorem four [Fintype U] (k : FourFreeOn H univ) : FourFreeOn (adjoin H f) univ := by
  have cone (x y z : U) (hx : ∃ i, x = f i) (hy : ∃ i, y = f i) (hz : ∃ i, z = f i)
      (xy : H.adj x y) (xz : H.adj x z) (yz : H.adj y z) : False := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    obtain ⟨l,rfl⟩ := hz
    exact base_tri ((induced i j).mp xy) ((induced i l).mp xz) ((induced j l).mp yz)
  rintro (x|x) _ (y|y) _ (z|z) _ (w|w) _ xy xz xw yz yw zw
  all_goals
    first
    | exact xy | exact xz | exact xw | exact yz | exact yw | exact zw
    | exact k x (mem_univ _) y (mem_univ _) z (mem_univ _) w (mem_univ _) xy xz xw yz yw zw
    | exact cone y z w xy xz xw yz yw zw
    | exact cone x z w xy yz yw xz xw zw
    | exact cone x y w xz yz zw xy xw yw
    | exact cone x y z xw yw zw xy xz yz

theorem exact_rim (a : Fin 3) (x y : U) :
    rim (adjoin H f) a x y ↔ ∃ i, SamePair x y (f (left i)) (f (right i)) := by
  constructor
  · rintro ⟨⟨j,rfl⟩,⟨l,rfl⟩,e⟩
    obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (induced j l).mp e
    · exact ⟨i,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,(induced _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,(induced _ _).mpr ⟨i,.inr ⟨rfl,rfl⟩⟩⟩

end Price58.R6.Rim72
