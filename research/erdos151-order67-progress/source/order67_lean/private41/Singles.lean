import order67_lean.private41.Choose
import order67_lean.private41.Family

/-! Ambient singles on an arbitrary anchor set and exterior. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

def bareGroup (G : Host) (A Y : Set67) (x y : V) : Prop :=
  Y y ∧ into G A y = 1 ∧ Bare G x y

def markGroup (G : Host) (A Y : Set67) (x y : V) : Prop :=
  Y y ∧ into G A y = 1 ∧ (marked G).adj x y

def gather (A : Set67) (J : V → Set67) (y : V) : Prop := ∃ x, A x ∧ J x y

def five (G : Host) (A Y : Set67) (x : V) : Prop :=
  A x ∧ count (markGroup G A Y x) = 5

def baseSet (G : Host) (A Y : Set67) (J : V → Set67) (y : V) : Prop :=
  (Y y ∧ into G A y = 0) ∨ gather A J y

structure Pick (G : Host) (A Y : Set67) (J : V → Set67) : Prop where
  sub : ∀ x, A x → ∀ y, J x y → markGroup G A Y x y
  ind : ∀ x, A x → Independent G (J x)
  half : ∀ x, A x → count (markGroup G A Y x) ≤
    2 * count (J x) + (if count (markGroup G A Y x) = 5 then 1 else 0)
  best : ∀ x, A x → ∀ C : Set67, (∀ y, C y → markGroup G A Y x y) →
    Independent G C → count C ≤ count (J x)

variable {G F : Host} {A Y : Set67} {J : V → Set67}

theorem group_counts (G : Host) (A Y : Set67) (x : V) :
    count (bareGroup G A Y x) + count (markGroup G A Y x) ≤ into G Y x :=
  count_disjoint_le (fun _ h => ⟨h.1,h.2.2.1⟩) (fun _ h => ⟨h.1,h.2.2.1⟩)
    (fun _ h k => h.2.2.2 k.2.2.2)

theorem hit_pos {x y : V} (a : A x) (e : G.adj x y) : 0 < into G A y := by
  have h : count (fun t => t = x) ≤ into G A y :=
    count_mono fun _ eq => eq.symm ▸ (show A x ∧ G.adj y x from ⟨a,G.symm e⟩)
  rw [count_singleton] at h
  exact h

theorem same_anchor {x x' y : V} (a : A x) (b : A x') (s : into G A y = 1)
    (e : G.adj x y) (e' : G.adj x' y) : x = x' :=
  one (A := fun u => A u ∧ G.adj y u) (Nat.le_of_eq s) ⟨a,G.symm e⟩ ⟨b,G.symm e'⟩

theorem pick_exists (h4 : K4Free G) (room : ∀ x, A x → into G Y x ≤ 5) :
    ∃ J, Pick G A Y J := by
  have localPick (x : V) : ∃ B : Set67, A x →
      (∀ y, B y → markGroup G A Y x y) ∧ Independent G B ∧
      count (markGroup G A Y x) ≤ 2 * count B +
        (if count (markGroup G A Y x) = 5 then 1 else 0) ∧
      ∀ C : Set67, (∀ y, C y → markGroup G A Y x y) → Independent G C →
        count C ≤ count B := by
    by_cases ax : A x
    · have := group_counts G A Y x
      have := room x ax
      obtain ⟨B,h⟩ := chooseMaximum (A := markGroup G A Y x) (G := G)
        (fun i j k a b c => h4 x i j k a.2.2.1 b.2.2.1 c.2.2.1) (by omega)
      exact ⟨B,fun _ => h⟩
    · exact ⟨A,fun h => (ax h).elim⟩
  obtain ⟨J,h⟩ := Classical.axiomOfChoice localPick
  exact ⟨J,fun x a => (h x a).1,fun x a => (h x a).2.1,
    fun x a => (h x a).2.2.1,fun x a => (h x a).2.2.2⟩

theorem single_partition (G : Host) (A Y : Set67) :
    count (fun y => Y y ∧ into G A y = 1) =
    count (gather A (bareGroup G A Y)) + count (gather A (markGroup G A Y)) := by
  apply Nat.le_antisymm
  · apply count_cover_le
    rintro y ⟨hy,oneHit⟩
    have hit : ∃ x, A x ∧ G.adj y x := by
      apply Classical.byContradiction
      intro none
      have : into G A y = 0 := count_empty fun x h => none ⟨x,h⟩
      omega
    obtain ⟨x,ax,e⟩ := hit
    by_cases c : Common G x y
    · exact .inr ⟨x,ax,hy,oneHit,G.symm e,c⟩
    · exact .inl ⟨x,ax,hy,oneHit,G.symm e,c⟩
  · apply count_disjoint_le
    · rintro y ⟨_,_,b⟩
      exact ⟨b.1,b.2.1⟩
    · rintro y ⟨_,_,m⟩
      exact ⟨m.1,m.2.1⟩
    · rintro y ⟨x,a,b⟩ ⟨x',a',m⟩
      have eq := same_anchor a a' b.2.1 b.2.2.1 m.2.2.1
      subst x'
      exact b.2.2.2 m.2.2.2

theorem Pick.balance (p : Pick G A Y J) :
    count Y + count (gather A J) =
      count (baseSet G A Y J) + count (fun y => Y y ∧ 0 < into G A y) := by
  let Z := fun y => Y y ∧ into G A y = 0
  let R := fun y => Y y ∧ 0 < into G A y
  have h := count_disjoint_le (S := Z) (T := R) (U := Y) (fun _ t => t.1)
    (fun _ t => t.1) (fun _ t k => Nat.ne_of_gt k.2 t.2)
  have k := count_cover_le (S := Z) (T := R) (U := Y) (fun y hy => by
    rcases Nat.eq_zero_or_pos (into G A y) with z|pos
    · exact .inl ⟨hy,z⟩
    · exact .inr ⟨hy,pos⟩)
  have l := count_disjoint_le (S := Z) (T := gather A J) (U := baseSet G A Y J)
    (fun _ t => .inl t) (fun _ t => .inr t) (by
      rintro y t ⟨x,a,u⟩
      have := (p.sub x a y u).2.1
      exact Nat.zero_ne_one (t.2.symm.trans this))
  have m := count_cover_le (S := Z) (T := gather A J) (U := baseSet G A Y J) (fun _ t => t)
  change _ = _ + count R
  omega

theorem gather_count (unique : ∀ x x' y, A x → A x' → J x y → J x' y → x = x') :
    (count (gather A J) : Int) = over A (fun x => (count (J x) : Int)) := by
  unfold over
  simp only [← indicator,take_out]
  rw [transpose]
  apply total_congr
  intro y
  have e : (fun x => keep (A x) (keep (J x y) 1)) =
      (fun x => keep (A x ∧ J x y) 1) := by
    funext x
    by_cases h : A x <;> by_cases u : J x y <;> simp [h,u,keep]
  rw [e,indicator]
  by_cases g : gather A J y
  · rw [show keep (gather A J y) 1 = 1 from if_pos g]
    obtain ⟨x,hx,j⟩ := g
    have eq : (fun i => A i ∧ J i y) = (fun i => i = x) := by
      funext i
      exact propext ⟨fun h => unique i x y h.1 hx h.2 j,
        fun t => t.symm ▸ (show A x ∧ J x y from ⟨hx,j⟩)⟩
    rw [eq,count_singleton]
    rfl
  · have z : count (fun x => A x ∧ J x y) = 0 :=
      count_empty fun x h => g ⟨x,h⟩
    simp [keep,g,z]

theorem Pick.allowance (p : Pick G A Y J) :
    count (gather A (markGroup G A Y)) ≤ 2 * count (gather A J) + count (five G A Y) ∧
    2 * count (gather A (markGroup G A Y)) ≤ 5 * count (gather A J) := by
  have m := gather_count (A := A) (J := markGroup G A Y)
    (fun _ _ _ a b u v => same_anchor a b u.2.1 u.2.2.1 v.2.2.1)
  have j := gather_count (A := A) (J := J) (fun x x' y a b u v =>
    same_anchor a b (p.sub x a y u).2.1 (p.sub x a y u).2.2.1 (p.sub x' b y v).2.2.1)
  have h : over A (fun x => (count (markGroup G A Y x) : Int)) ≤
      2 * over A (fun x => (count (J x) : Int)) + (count (five G A Y) : Int) := by
    unfold over
    rw [← indicator,← total_mul,← total_add]
    apply total_le
    intro x
    by_cases a : A x
    · have b := p.half x a
      by_cases e : count (markGroup G A Y x) = 5 <;> simp [keep,five,a,e] at b ⊢ <;> omega
    · simp [keep,five,a]
  have k : 2 * over A (fun x => (count (markGroup G A Y x) : Int)) ≤
      5 * over A (fun x => (count (J x) : Int)) := by
    unfold over
    rw [← total_mul,← total_mul]
    apply total_le
    intro x
    by_cases a : A x
    · have b := p.half x a
      simp only [keep,a,if_true]
      split at b <;> omega
    · simp [keep,a]
  omega

end Erdos151.Order67.Private41
