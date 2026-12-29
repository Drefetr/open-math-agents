import Std

/-! Repeated contacts with a path or pentagon and a disjoint pentagon.
The list indexes outside vertices. The bounds on edge counts and
the cross-contact hypotheses are proved on paper. -/
namespace Erdos151.Weak81

/-- First four bits in path order, or all five in cyclic order. -/
structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool

def degree (u : Mask) : Nat :=
  u.a.toNat + u.b.toNat + u.c.toNat + u.d.toNat + u.e.toNat

def onPath (u : Mask) : Nat :=
  (u.a && u.b).toNat + (u.b && u.c).toNat + (u.c && u.d).toNat

def onCycle (u : Mask) : Nat :=
  onPath u + (u.d && u.e).toNat + (u.e && u.a).toNat

theorem mask_bounds (u : Mask) :
    onPath u ≤ degree u - 1 ∧ 4 * onCycle u ≤ 5 * (degree u - 1) := by
  rcases u with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

structure Row where
  left : Mask
  right : Mask

def mixed (r : Row) : Nat :=
  if 0 < degree r.left ∧ 0 < degree r.right then 1 else 0

def repeats (r : Row) : Nat := degree r.left + degree r.right - 1

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem row_split (r : Row) :
    repeats r = degree r.left - 1 + (degree r.right - 1) + mixed r := by
  unfold repeats mixed
  split <;> omega

theorem bounds {α : Type} (xs : List α) (g : α → Row) :
    total xs (fun a => onPath (g a).left) ≤
      total xs (fun a => degree (g a).left - 1) ∧
    4 * total xs (fun a => onCycle (g a).left) ≤
      5 * total xs (fun a => degree (g a).left - 1) ∧
    4 * total xs (fun a => onCycle (g a).right) ≤
      5 * total xs (fun a => degree (g a).right - 1) ∧
    total xs (fun a => repeats (g a)) =
      total xs (fun a => degree (g a).left - 1) +
      total xs (fun a => degree (g a).right - 1) +
      total xs (fun a => mixed (g a)) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have l := mask_bounds (g a).left
    have r := mask_bounds (g a).right
    have h := row_split (g a)
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem two_hits {α : Type} (xs : List α) (f : α → Nat) (x y : α)
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y)
    (fx : 0 < f x) (fy : 0 < f y) : 2 ≤ total xs f := by
  have one : ∀ (zs : List α) (z : α), z ∈ zs → 0 < f z → 1 ≤ total zs f := by
    intro zs z hz hf
    induction zs with
    | nil => simp at hz
    | cons b bs ih =>
      rw [List.mem_cons] at hz
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rcases hz with h | h
      · subst b
        omega
      · have := ih h
        omega
  induction xs with
  | nil => simp at hx
  | cons b bs ih =>
    rw [List.mem_cons] at hx hy
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rcases hx with h | h
    · subst b
      have h1 := one bs y (hy.resolve_left (Ne.symm ne)) fy
      unfold total at h1
      omega
    · rcases hy with k | k
      · subst b
        have h1 := one bs x h fx
        unfold total at h1
        omega
      · have := ih h k
        omega

/-- P and Q are the two forced cross incidences. A common mate contact
either comes in a pair or cannot realise both P and Q. -/
structure Cross {α : Type} (xs : List α) (g : α → Row) where
  P : α → Prop
  Q : α → Prop
  p : ∃ x ∈ xs, P x ∧ 0 < mixed (g x)
  q : ∃ y ∈ xs, Q y ∧ 0 < mixed (g y)
  mate : (∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ 0 < mixed (g a) ∧ 0 < mixed (g b)) ∨
         (∃ a ∈ xs, 0 < mixed (g a) ∧ ¬ (P a ∧ Q a))

theorem two_mixed {α : Type} {xs : List α} {g : α → Row} (h : Cross xs g) :
    2 ≤ total xs (fun a => mixed (g a)) := by
  rcases h.mate with ⟨a,ha,b,hb,n,fa,fb⟩ | ⟨a,ha,fa,bad⟩
  · exact two_hits xs _ a b ha hb n fa fb
  obtain ⟨x,hx,px,fx⟩ := h.p
  obtain ⟨y,hy,qy,fy⟩ := h.q
  by_cases ax : a = x
  · have ay : a ≠ y := fun e => bad ⟨ax.symm ▸ px, e.symm ▸ qy⟩
    exact two_hits xs _ a y ha hy ay fa fy
  · exact two_hits xs _ a x ha hx ax fa fx

theorem eighteen {α : Type} {xs : List α} {g : α → Row} (h : Cross xs g)
    (hl : 10 ≤ total xs (fun a => onCycle (g a).left))
    (hr : 10 ≤ total xs (fun a => onCycle (g a).right)) :
    18 ≤ total xs (fun a => repeats (g a)) := by
  have hm := two_mixed h
  have hb := bounds xs g
  omega

theorem sixteen {α : Type} {xs : List α} {g : α → Row} (h : Cross xs g)
    (hl : 6 ≤ total xs (fun a => onPath (g a).left))
    (hr : 10 ≤ total xs (fun a => onCycle (g a).right)) :
    16 ≤ total xs (fun a => repeats (g a)) := by
  have hm := two_mixed h
  have hb := bounds xs g
  omega

/-- Three cross pairs have distinct ends on each side. If there are
fewer than three mixed points then some point sees two ends on each
side. If it accounts for all four right repeats then every left edge
still has a witness away from it, by the joint deletion test. -/
def Extra {α : Type} [DecidableEq α] (xs : List α) (g : α → Row)
    (edges : Mask → Nat) (need : Nat) : Prop :=
  3 ≤ total xs (fun a => mixed (g a)) ∨
    ∃ a ∈ xs, 2 ≤ degree (g a).left ∧ 2 ≤ degree (g a).right ∧
      (degree (g a).right = 5 → total xs (fun b => degree (g b).right - 1) ≤ 4 →
        need ≤ total (xs.erase a) (fun b => edges (g b).left))

private theorem split_total {α : Type} [DecidableEq α] (xs : List α)
    (a : α) (ha : a ∈ xs) (f : α → Nat) :
    total xs f = f a + total (xs.erase a) f := by
  have aux : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
    intro l r p
    induction p with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y xs => simp only [List.sum_cons]; omega
    | trans _ _ h k => exact h.trans k
  have h := aux ((List.perm_cons_erase ha).map f)
  simpa only [total, List.map_cons, List.sum_cons] using h

private theorem strict_mask (u : Mask) (hd : 2 ≤ degree u) (hn : degree u ≠ 5) :
    4 * onCycle u < 5 * (degree u - 1) := by
  rcases u with ⟨a,b,c,d,e⟩
  revert hd hn
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem strict_right {α : Type} [DecidableEq α] (xs : List α)
    (g : α → Row) (a : α) (ha : a ∈ xs)
    (hd : 2 ≤ degree (g a).right) (hn : degree (g a).right ≠ 5)
    (hr : 5 ≤ total xs (fun a => onCycle (g a).right)) :
    5 ≤ total xs (fun a => degree (g a).right - 1) := by
  have h := strict_mask _ hd hn
  have b := (bounds (xs.erase a) g).2.2.1
  rw [split_total xs a ha] at hr ⊢
  omega

theorem eleven {α : Type} [DecidableEq α] {xs : List α} {g : α → Row}
    (h : Cross xs g) (ex : Extra xs g onCycle 5)
    (hl : 5 ≤ total xs (fun a => onCycle (g a).left))
    (hr : 5 ≤ total xs (fun a => onCycle (g a).right)) :
    11 ≤ total xs (fun a => repeats (g a)) := by
  have hm := two_mixed h
  have hb := bounds xs g
  rcases ex with m | ⟨a,ha,l,r,off⟩
  · omega
  by_cases hu : degree (g a).right = 5
  · by_cases cheap : total xs (fun b => degree (g b).right - 1) ≤ 4
    case neg => omega
    have hc := off hu cheap
    have he := (bounds (xs.erase a) g).2.1
    have hs := split_total xs a ha (fun b => degree (g b).left - 1)
    omega
  · have hs := strict_right xs g a ha r hu hr
    omega

theorem ten {α : Type} [DecidableEq α] {xs : List α} {g : α → Row}
    (h : Cross xs g) (ex : Extra xs g onPath 3)
    (hl : 3 ≤ total xs (fun a => onPath (g a).left))
    (hr : 5 ≤ total xs (fun a => onCycle (g a).right)) :
    10 ≤ total xs (fun a => repeats (g a)) := by
  have hm := two_mixed h
  have hb := bounds xs g
  rcases ex with m | ⟨a,ha,l,r,off⟩
  · omega
  by_cases hu : degree (g a).right = 5
  · by_cases cheap : total xs (fun b => degree (g b).right - 1) ≤ 4
    case neg => omega
    have hc := off hu cheap
    have he := (bounds (xs.erase a) g).1
    have hs := split_total xs a ha (fun b => degree (g b).left - 1)
    omega
  · have hs := strict_right xs g a ha r hu hr
    omega

#print axioms eleven
#print axioms ten
#print axioms eighteen
#print axioms sixteen

end Erdos151.Weak81
