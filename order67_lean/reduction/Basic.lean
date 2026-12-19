import Init

/-! A relation presentation of the host. All subgraphs here are spanning.
The ambient marks are computed only at a host, never at a witness. -/

namespace Erdos151.Order67.Reduction

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

variable {V : Type} (G H : Graph V)

def Sub (G H : Graph V) : Prop := ∀ ⦃x y⦄, G.adj x y → H.adj x y

def Tri (G : Graph V) (x y z : V) : Prop :=
  G.adj x y ∧ G.adj y z ∧ G.adj z x

def Common (G : Graph V) (x y : V) : Prop := ∃ z, G.adj z x ∧ G.adj z y

def Bare (G : Graph V) (x y : V) : Prop := G.adj x y ∧ ¬ Common G x y

def marked (G : Graph V) : Graph V where
  adj x y := G.adj x y ∧ Common G x y
  symm := fun h => ⟨G.symm h.1, by obtain ⟨z,a,b⟩ := h.2; exact ⟨z,b,a⟩⟩
  loopless := fun x h => G.loopless x h.1

def K4Free (G : Graph V) : Prop :=
  ∀ v x y z, G.adj v x → G.adj v y → G.adj v z → ¬ Tri G x y z

def Safe (G : Graph V) (S : V → Prop) : Prop :=
  (∀ x, S x → ∀ y, S y → ∀ z, S z → ¬ Tri G x y z) ∧
  ∀ x, S x → ∀ y, S y → ¬ Bare G x y

def Complete (G : Graph V) : Prop :=
  ∀ x y, x ≠ y → ¬ G.adj x y → Common G x y

def Good (G : Graph V) (c : V → V → Bool) : Prop :=
  (∀ x y, c x y = c y x) ∧
  ∀ x y z, G.adj x y → G.adj y z → G.adj z x →
    ¬ (c x y = c y z ∧ c y z = c z x)

def Colourable (G : Graph V) : Prop := ∃ c, Good G c

def Minimal (Q : Graph V) : Prop :=
  ¬ Colourable Q ∧ ∀ J, Sub J Q → ¬ Sub Q J → Colourable J

def Witness (G Q : Graph V) : Prop := Sub Q (marked G) ∧ Minimal Q

variable {G H} {x y z : V}

theorem Sub.trans {J : Graph V} (a : Sub G H) (b : Sub H J) : Sub G J :=
  fun _ _ e => b (a e)

theorem Tri.rotate (t : Tri G x y z) : Tri G y z x :=
  ⟨t.2.1,t.2.2,t.1⟩

theorem Tri.mono (t : Tri G x y z) (s : Sub G H) : Tri H x y z :=
  ⟨s t.1,s t.2.1,s t.2.2⟩

theorem Tri.mark (t : Tri G x y z) : (marked G).adj x y :=
  ⟨t.1,z,t.2.2,G.symm t.2.1⟩

theorem Tri.marked_tri (t : Tri G x y z) : Tri (marked G) x y z :=
  ⟨t.mark,t.rotate.mark,t.rotate.rotate.mark⟩

theorem marked_sub (G : Graph V) : Sub (marked G) G :=
  fun _ _ h => h.1

theorem Colourable.mono (h : Colourable H) (s : Sub G H) : Colourable G := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.1,fun x y z a b d => hc.2 x y z (s a) (s b) (s d)⟩

theorem K4Free.mono (h : K4Free G) (le : Sub H G) : K4Free H :=
  fun v i j k vi vj vk t => h v i j k (le vi) (le vj) (le vk) (t.mono le)

theorem Sub.marked_mono (le : Sub H G) : Sub (marked H) (marked G) := by
  rintro i j ⟨e,k,ki,kj⟩
  exact ⟨le e,k,le ki,le kj⟩

theorem Witness.mono {Q : Graph V} (h : Witness H Q) (le : Sub (marked H) (marked G)) :
    Witness G Q := ⟨h.1.trans le,h.2⟩

theorem Graph.ext (le : Sub G H) (ge : Sub H G) : G = H := by
  have e : G.adj = H.adj := funext fun _ => funext fun _ => propext ⟨fun h => le h,fun h => ge h⟩
  cases G
  cases H
  cases e
  rfl

end Erdos151.Order67.Reduction
