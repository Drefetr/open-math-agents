import Init

/-! Ambient simultaneous returns, Pairs.md §2. No finiteness needed for safety. -/
namespace Erdos151.Pairs103

variable {V I : Type} (adj marked : V → V → Prop)

def Safe (s : V → Prop) : Prop :=
  (∀ a b, s a → s b → adj a b → marked a b) ∧
  (∀ a b c, s a → s b → s c → adj a b → adj a c → adj b c → False)

variable (root row : I → V → Prop)

def Outside (a : V) : Prop := ∀ i, ¬ row i a

def Roots (a : V) : Prop := ∃ i, root i a

def CrossTip (z : V) : Prop :=
  ∃ i j u v, i ≠ j ∧ root i u ∧ root j v ∧ adj u v ∧ adj u z ∧ adj v z

def Lifts : Prop :=
  ∀ (i : I) (s : V → Prop), (∀ z, s z → ¬ row i z) → Safe adj marked s →
    Safe adj marked (fun z => s z ∨ root i z)

theorem active_paid
    (free : ∀ a, ¬ adj a a) (mark : ∀ a b c, adj a b → adj c a → adj c b → marked a b)
    (lift : Lifts adj marked root row)
    {i : I} {u v z : V} (hu : root i u) (hz : Outside row z)
    (uv : adj u v) (uz : adj u z) (vz : adj v z) : row i v := by
  apply Classical.byContradiction
  intro h
  let s := fun a => a = v ∨ a = z
  have off : ∀ a, s a → ¬ row i a := by
    intro a ha
    rcases ha with rfl | rfl
    · exact h
    · exact hz i
  have ok : Safe adj marked s := by
    constructor
    · intro a b ha hb ab
      apply mark a b u ab
      · rcases ha with rfl | rfl <;> assumption
      · rcases hb with rfl | rfl <;> assumption
    · intro a b c ha hb hc ab ac bc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> exact free _ (by assumption)
  exact (lift i s off ok).2 u v z (.inr hu) (.inl (.inl rfl)) (.inl (.inr rfl)) uv uz vz

theorem simultaneous (sym : ∀ a b, adj a b → adj b a)
    (lift : Lifts adj marked root row) (rs : Safe adj marked (Roots root))
    (s : V → Prop) (ok : Safe adj marked s) (off : ∀ z, s z → Outside row z)
    (hit : ∀ z, s z → ¬ CrossTip adj root z) :
    Safe adj marked (fun z => s z ∨ Roots root z) := by
  have one := fun i => lift i s (fun z hz => off z hz i) ok
  have two : ∀ a b c, Roots root a → Roots root b → s c →
      adj a b → adj a c → adj b c → False := by
    rintro a b c ⟨i, hi⟩ ⟨j, hj⟩ hc ab ac bc
    by_cases h : i = j
    · subst j
      exact (one i).2 a b c (.inr hi) (.inr hj) (.inl hc) ab ac bc
    · exact hit c hc ⟨i,j,a,b,h,hi,hj,ab,ac,bc⟩
  constructor
  · intro a b ha hb ab
    rcases ha with ha | ⟨i,ha⟩ <;> rcases hb with hb | ⟨j,hb⟩
    · exact ok.1 a b ha hb ab
    · exact (one j).1 a b (.inl ha) (.inr hb) ab
    · exact (one i).1 a b (.inr ha) (.inl hb) ab
    · exact rs.1 a b ⟨i,ha⟩ ⟨j,hb⟩ ab
  · intro a b c ha hb hc ab ac bc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact ok.2 a b c ha hb hc ab ac bc
    · obtain ⟨i,hc⟩ := hc
      exact (one i).2 a b c (.inl ha) (.inl hb) (.inr hc) ab ac bc
    · obtain ⟨i,hb⟩ := hb
      exact (one i).2 a b c (.inl ha) (.inr hb) (.inl hc) ab ac bc
    · exact two b c a hb hc ha bc (sym _ _ ab) (sym _ _ ac)
    · obtain ⟨i,ha⟩ := ha
      exact (one i).2 a b c (.inr ha) (.inl hb) (.inl hc) ab ac bc
    · exact two a c b ha hc hb ac ab (sym _ _ bc)
    · exact two a b c ha hb hc ab ac bc
    · exact rs.2 a b c ha hb hc ab ac bc

#print axioms active_paid
#print axioms simultaneous
end Erdos151.Pairs103
