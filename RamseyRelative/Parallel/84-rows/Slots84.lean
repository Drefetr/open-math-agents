import Std

/-! The weighted contact bound on a maximum safe set.
The interface asks for the two exchange consequences of maximal size.
Lists representing sets are duplicate-free. -/
namespace Erdos151.Slots84
open Classical

variable {V : Type}

noncomputable def pick (s : List V) (p : V → Prop) : List V :=
  s.filter (fun x => decide (p x))

@[simp] theorem mem_pick {s : List V} {p : V → Prop} {x : V} :
    x ∈ pick s p ↔ x ∈ s ∧ p x := by simp [pick]

theorem unique_pick {s : List V} (hs : s.Nodup) (p : V → Prop) :
    (pick s p).Nodup := hs.sublist List.filter_sublist

noncomputable def num (s : List V) (p : V → Prop) : Nat := (pick s p).length

theorem lower {s t : List V} {p : V → Prop} (nd : t.Nodup)
    (h : ∀ a ∈ t, a ∈ s ∧ p a) : t.length ≤ num s p :=
  nd.length_le_of_subset (fun a ha => mem_pick.mpr (h a ha))

theorem upper_one {s : List V} {p : V → Prop} (nd : s.Nodup)
    (h : ∀ a ∈ s, p a → ∀ b ∈ s, p b → a = b) : num s p ≤ 1 := by
  have hp := unique_pick nd p
  have hp' : ∀ a ∈ pick s p, ∀ b ∈ pick s p, a = b := by
    simp only [mem_pick]
    exact fun a ha b hb => h a ha.1 ha.2 b hb.1 hb.2
  unfold num
  generalize pick s p = l at *
  match l with
  | [] | [_] => simp
  | a :: b :: t =>
    have e := hp' a (by simp) b (by simp)
    exact False.elim ((List.nodup_cons.mp hp).1 (by simp [e]))

theorem upper_two {s : List V} {p : V → Prop} (nd : s.Nodup)
    (h : ∀ a ∈ pick s p, ∀ b ∈ pick s p, ∀ c ∈ pick s p,
        a ≠ b → a ≠ c → b ≠ c → False) : num s p ≤ 2 := by
  have hp := unique_pick nd p
  unfold num
  generalize pick s p = l at *
  match l with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: t =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hp
    exact False.elim (h a (by simp) b (by simp) c (by simp) hp.1.1 hp.1.2.1 hp.2.1.1)

structure Graph (V : Type) where
  E : V → V → Prop
  sym : ∀ {a b}, E a b → E b a
  irr : ∀ {a}, ¬ E a a
  k4 : ∀ {x a b c}, E x a → E x b → E x c → E a b → E a c → E b c → False

namespace Graph
variable (G : Graph V)

def Bare (x a : V) : Prop := G.E x a ∧ ¬ ∃ t, G.E x t ∧ G.E a t

def Block (s : V → Prop) (x : V) : Prop :=
  (∃ a, s a ∧ G.Bare x a) ∨
    ∃ a b, s a ∧ s b ∧ G.E x a ∧ G.E x b ∧ G.E a b

def Slot (s : List V) (x u : V) : Prop := ¬ G.Block (fun a => a ∈ s ∧ a ≠ u) x

noncomputable def weight (s : List V) (x : V) : Nat := num s (G.E x) + num s (G.Bare x)

theorem slot_adj {s : List V} {x u : V} (hb : G.Block (· ∈ s) x)
    (hs : G.Slot s x u) : G.E x u := by
  apply Classical.byContradiction
  intro hn
  have ne : ∀ a, G.E x a → a ≠ u := fun a ha e => hn (e ▸ ha)
  apply hs
  rcases hb with ⟨a, ha, ba⟩ | ⟨a,b,ha,hb,ea,eb,e⟩
  · exact Or.inl ⟨a, ⟨ha,ne a ba.1⟩, ba⟩
  · exact Or.inr ⟨a,b,⟨ha,ne a ea⟩,⟨hb,ne b eb⟩,ea,eb,e⟩

theorem one_point (s : List V) (x : V) (hb : G.Block (· ∈ s) x) :
    4 ≤ G.weight s x + num s (G.Slot s x) +
      num s (fun u => G.Slot s x u ∧ G.Bare x u) := by
  unfold weight
  by_cases b : ∃ a ∈ s, G.Bare x a
  · obtain ⟨a, ha, ba⟩ := b
    have h1 : 1 ≤ num s (G.Bare x) :=
      lower (t := [a]) (by simp) (by simpa using And.intro ha ba)
    have h2 : 1 ≤ num s (G.E x) :=
      lower (t := [a]) (by simp) (by simpa using And.intro ha ba.1)
    by_cases w : 4 ≤ num s (G.E x) + num s (G.Bare x)
    · omega
    have slot : G.Slot s x a := by
      rintro (⟨c, ⟨hc, ca⟩, bc⟩ | ⟨c,d,⟨hc,ca⟩,⟨hd,da⟩,ec,ed,cd⟩)
      · have h3 : 2 ≤ num s (G.E x) := lower (t := [c,a]) (by simp [ca]) (by
          simp [hc,bc.1,ha,ba.1])
        have h4 : 2 ≤ num s (G.Bare x) := lower (t := [c,a]) (by simp [ca]) (by
          simp [hc,bc,ha,ba])
        omega
      · have ne : c ≠ d := fun e => G.irr (e ▸ cd)
        have h3 : 3 ≤ num s (G.E x) := lower (t := [c,d,a]) (by simp [ca,da,ne]) (by
          simp [hc,ec,hd,ed,ha,ba.1])
        omega
    have h3 : 1 ≤ num s (G.Slot s x) :=
      lower (t := [a]) (by simp) (by simpa using And.intro ha slot)
    have h4 : 1 ≤ num s (fun u => G.Slot s x u ∧ G.Bare x u) :=
      lower (t := [a]) (by simp) (by simpa using And.intro ha (And.intro slot ba))
    omega
  rcases hb with hb | ⟨a,c,ha,hc,ea,ec,ac⟩
  · exact False.elim (b hb)
  have ne : a ≠ c := fun e => G.irr (e ▸ ac)
  have two : 2 ≤ num s (G.E x) :=
    lower (t := [a,c]) (by simp [ne]) (by simp [ha,hc,ea,ec])
  have third : ∀ u ∈ s, G.E x u → ¬ G.Slot s x u →
      ∃ i j, i ∈ s ∧ j ∈ s ∧ i ≠ u ∧ j ≠ u ∧ i ≠ j ∧ G.E x i ∧ G.E x j ∧ G.E i j := by
    intro u _ _ ns
    rcases Classical.byContradiction (fun h => ns h) with
      ⟨i,hi,bi⟩ | ⟨i,j,hi,hj,ei,ej,e⟩
    · exact False.elim (b ⟨i,hi.1,bi⟩)
    · exact ⟨i,j,hi.1,hj.1,hi.2,hj.2,fun eq => G.irr (eq ▸ e),ei,ej,e⟩
  have lift : ∀ u ∈ s, G.E x u → num s (G.E x) < 3 → G.Slot s x u := by
    intro u hu eu ht
    apply Classical.byContradiction
    intro ns
    obtain ⟨i,j,hi,hj,iu,ju,ij,ei,ej,_⟩ := third u hu eu ns
    have : 3 ≤ num s (G.E x) :=
      lower (t := [i,j,u]) (by simp [iu,ju,ij]) (by simp [hi,hj,hu,ei,ej,eu])
    omega
  by_cases h : num s (G.E x) < 3
  · have : 2 ≤ num s (G.Slot s x) :=
      lower (t := [a,c]) (by simp [ne]) (by simp [ha,hc,lift a ha ea h,lift c hc ec h])
    omega
  by_cases w : 4 ≤ num s (G.E x)
  · omega
  have existsSlot : ∃ u ∈ s, G.Slot s x u := by
    apply Classical.byContradiction
    intro ns
    have pair : ∀ u ∈ s, G.E x u → ∀ v ∈ s, G.E x v → ∀ z ∈ s, G.E x z →
        u ≠ v → u ≠ z → v ≠ z → G.E v z := by
      intro u hu eu v hv ev z hz ez uv uz vz
      obtain ⟨i,j,hi,hj,iu,ju,ij,ei,ej,e⟩ :=
        third u hu eu (fun sl => ns ⟨u,hu,sl⟩)
      have all : ∀ r ∈ s, G.E x r → r ≠ u → r = v ∨ r = z := by
        intro r hr er ru
        by_cases rv : r = v
        · exact Or.inl rv
        by_cases rz : r = z
        · exact Or.inr rz
        have : 4 ≤ num s (G.E x) :=
          lower (t := [r,u,v,z]) (by simp [ru,rv,rz,uv,uz,vz])
            (by simp [hr,hu,hv,hz,er,eu,ev,ez])
        omega
      rcases all i hi ei iu with rfl | rfl <;>
        rcases all j hj ej ju with rfl | rfl
      · contradiction
      · exact e
      · exact G.sym e
      · contradiction
    obtain ⟨i,j,hi,hj,ia,ja,ij,ei,ej,e⟩ := third a ha ea (fun sl => ns ⟨a,ha,sl⟩)
    exact G.k4 ea ei ej (pair j hj ej a ha ea i hi ei ja ij.symm ia.symm)
      (pair i hi ei a ha ea j hj ej ia ij ja.symm) e
  obtain ⟨u,hu,sl⟩ := existsSlot
  have : 1 ≤ num s (G.Slot s x) :=
    lower (t := [u]) (by simp) (by simpa using And.intro hu sl)
  omega

/-- Each exterior point is blocked. Two distinct points freed by the same
deletion are adjacent, since otherwise they can be taken together. -/
structure Exchanges (s xs : List V) : Prop where
  blocked : ∀ x ∈ xs, G.Block (· ∈ s) x
  joint : ∀ u ∈ s, ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
    G.Slot s x u → G.Slot s y u → G.E x y

theorem one_column {s xs : List V} (h : G.Exchanges s xs) (nd : xs.Nodup)
    (u : V) (hu : u ∈ s) :
    num xs (fun x => G.Slot s x u) + num xs (fun x => G.Slot s x u ∧ G.Bare x u) ≤ 2 := by
  have cap : num xs (fun x => G.Slot s x u) ≤ 2 := by
    apply upper_two nd
    simp only [mem_pick]
    intro a ha b hb c hc ab ac bc
    exact G.k4 (G.sym (G.slot_adj (h.blocked a ha.1) ha.2))
      (G.sym (G.slot_adj (h.blocked b hb.1) hb.2))
      (G.sym (G.slot_adj (h.blocked c hc.1) hc.2))
      (h.joint u hu a ha.1 b hb.1 ab ha.2 hb.2)
      (h.joint u hu a ha.1 c hc.1 ac ha.2 hc.2)
      (h.joint u hu b hb.1 c hc.1 bc hb.2 hc.2)
  by_cases e : ∃ a ∈ xs, G.Slot s a u ∧ G.Bare a u
  · obtain ⟨a,ha,sa,ba⟩ := e
    have unique : ∀ b ∈ xs, G.Slot s b u → a = b := by
      intro b hb sb
      apply Classical.byContradiction
      intro ne
      exact ba.2 ⟨b,h.joint u hu a ha b hb ne sa sb,G.sym (G.slot_adj (h.blocked b hb) sb)⟩
    exact Nat.add_le_add (upper_one nd fun b hb sb c hc sc =>
        (unique b hb sb).symm.trans (unique c hc sc))
      (upper_one nd fun b hb sb c hc sc => (unique b hb sb.1).symm.trans (unique c hc sc.1))
  · have empty : pick xs (fun x => G.Slot s x u ∧ G.Bare x u) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact e ⟨a, mem_pick.mp ha⟩
    unfold num at *
    rw [empty]
    exact cap

noncomputable def total (l : List V) (f : V → Nat) := (l.map f).sum

theorem total_add (l : List V) (f g : V → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [total] at ih ⊢; omega

theorem num_cons (a : V) (s : List V) (p : V → Prop) :
    num (a :: s) p = (if p a then 1 else 0) + num s p := by
  by_cases h : p a <;> simp [num, pick, h, Nat.add_comm]

theorem total_ind (l : List V) (p : V → Prop) :
    total l (fun x => if p x then 1 else 0) = num l p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [num_cons]
    simp [total] at ih ⊢
    exact ih

theorem matrix (s xs : List V) (p : V → V → Prop) :
    total xs (fun x => num s (p x)) = total s (fun u => num xs (fun x => p x u)) := by
  induction s with
  | nil => induction xs <;> simp_all [num, pick, total]
  | cons u s ih =>
    simp only [num_cons]
    rw [total_add, total_ind, ih]
    rfl

theorem top_contacts (s xs : List V) (nd : xs.Nodup) (h : G.Exchanges s xs) :
    4 * xs.length ≤ total xs (G.weight s) + 2 * s.length := by
  have rows : ∀ l : List V, (∀ x ∈ l, G.Block (· ∈ s) x) →
      4 * l.length ≤ total l (G.weight s) + total l (fun x => num s (G.Slot s x)) +
        total l (fun x => num s (fun u => G.Slot s x u ∧ G.Bare x u)) := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      intro hl
      rw [List.forall_mem_cons] at hl
      specialize ih hl.2
      have hx := G.one_point s x hl.1
      simp [total] at ih ⊢
      omega
  have cols : ∀ l : List V, l ⊆ s →
      total l (fun u => num xs (fun x => G.Slot s x u)) +
        total l (fun u => num xs (fun x => G.Slot s x u ∧ G.Bare x u)) ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp [total]
    | cons u t ih =>
      intro hl
      specialize ih (fun _ ha => hl (List.mem_cons_of_mem _ ha))
      have hu := G.one_column h nd u (hl (by simp))
      simp [total] at ih ⊢
      omega
  have r := rows xs h.blocked
  rw [matrix s xs (G.Slot s), matrix s xs (fun x u => G.Slot s x u ∧ G.Bare x u)] at r
  have c := cols s (fun _ hmem => hmem)
  omega

end Graph
end Erdos151.Slots84

#print axioms Erdos151.Slots84.Graph.one_point
#print axioms Erdos151.Slots84.Graph.one_column
#print axioms Erdos151.Slots84.Graph.top_contacts
