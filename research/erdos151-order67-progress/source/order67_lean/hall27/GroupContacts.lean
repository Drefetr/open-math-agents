import order67_lean.exterior41.Exterior41

/-! Private groups and marked singles, with labels determined in G.
Each fibre is indexed by an anchor, including after an insertion. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

def singM (G : Host) (S A : Set67) (x y : V) : Prop :=
  complement S y ∧ into G A y = 1 ∧ (marked G).adj y x

def singB (G : Host) (S A : Set67) (x y : V) : Prop :=
  complement S y ∧ into G A y = 1 ∧ Bare G y x

noncomputable def gSum (A : Set67) (B : V → Set67) : Int :=
  total fun x => keep (A x) (count (B x) : Int)

variable {G : Host} {S A : Set67} {x y : V}

theorem single_mark (m : singM G S A x y) : G.adj x y :=
  G.symm m.2.2.1

theorem single_limit (h : Local27 G S) (sub : ∀ x, A x → S x) (ax : A x) :
    count (singM G S A x) + count (singB G S A x) ≤ 5 := by
  have ext : count (singM G S A x) + count (singB G S A x) ≤ into G (complement S) x :=
    count_disjoint_le (fun _ m => ⟨m.1,single_mark m⟩)
      (fun _ b => ⟨b.1,G.symm b.2.2.1⟩) (fun _ m b => b.2.2.2 m.2.2.2)
  have lower : 8 ≤ into G S x := Nat.le_trans (h.minimum x (sub x ax))
    (count_mono fun _ e => ⟨e.2.2,e.1.1⟩)
  have := degree_le h.four h.cap x
  have := partition_degree G S x
  omega

theorem same_anchor {z : V} (size : into G A y = 1) (ax : A x) (az : A z)
    (yx : G.adj y x) (yz : G.adj y z) : x = z :=
  one (A := fun t => A t ∧ G.adj y t) (Nat.le_of_eq size) ⟨ax,yx⟩ ⟨az,yz⟩

def inFibres (A : Set67) (B : V → Set67) (y : V) : Prop := ∃ x, A x ∧ B x y

/-- Each exterior single, including a chosen marked one, contributes just once. -/
theorem sum_fibres (A : Set67) (B : V → Set67)
    (unique : ∀ x z, A x → A z → ∀ y, B x y → B z y → x = z) :
    gSum A B = (count (inFibres A B) : Int) := by
  unfold gSum
  simp only [← indicator,take_out]
  rw [transpose]
  apply total_congr
  intro y
  have eq : total (fun x => keep (A x) (keep (B x y) 1)) =
      (count (fun x => A x ∧ B x y) : Int) := by
    rw [← indicator]
    exact total_congr fun x => by
      by_cases hx : A x <;> by_cases hy : B x y <;> simp [keep,hx,hy]
  rw [eq]
  by_cases mem : inFibres A B y
  · rw [keep,if_pos mem]
    obtain ⟨v,av,bv⟩ := mem
    have t : (fun x => A x ∧ B x y) = (fun x => x = v) :=
      funext fun x => propext ⟨fun h => unique x v h.1 av y h.2 bv,
        fun e => e.symm ▸ And.intro av bv⟩
    rw [t,count_singleton]
    rfl
  · rw [keep,if_neg mem,count_empty (fun x m => mem ⟨x,m⟩)]
    rfl

end Erdos151.Order67.LocalHall
