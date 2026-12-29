import HostPrice

/-! Round 6 interfaces. Only 58 is imported. The nested namespace lets
independently developed records (in particular Leaves73) coexist. -/
namespace Price58.R6
open Finset Sum Walk

def imageLink {U V : Type} (f : U ↪ V) (link : U → U → Prop) (x y : V) : Prop :=
  ∃ u v, f u = x ∧ f v = y ∧ link u v

namespace Contracts

def FibreAmplification : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) (f : U → Fin 5),
    FourFreeOn G univ → (∀ x y, G.adj x y → f x ≠ f y) →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V) (g : V → Fin 5),
      FourFreeOn H univ ∧ (∀ x y, H.adj x y → g x ≠ g y) ∧
      ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
        ∃ e : U → V, Function.Injective e ∧ (∀ x, g (e x) = f x) ∧
          (∀ x y, H.adj (e x) (e y) ↔ G.adj x y) ∧
          ∃ d : Fin 5 → Fin 5 → Bool, (∀ a b, d a b = d b a) ∧
            ∀ x y, G.adj x y → c (e x) (e y) = d (f x) (f y)

structure NegativeSender where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  H : Graph X
  four : FourFreeOn H univ
  x : X
  y : X
  z : X
  xy : H.adj x y
  yz : H.adj y z
  tips : ¬ H.adj x z
  start : Signable H
  forces : ∀ c : X → X → Bool, (∀ a b, c a b = c b a) →
    (∀ a b d, H.adj a b → H.adj b d → H.adj d a →
      ¬ (c a b = c b d ∧ c b d = c d a)) → c x y ≠ c y z

attribute [instance] NegativeSender.fin NegativeSender.dec

structure CoreKit (h : ℕ) where
  M : Type
  [fin : Fintype M]
  [dec : DecidableEq M]
  Q : Graph (M ⊕ Fin 3)
  free : Q.Free (roots M)
  four : FourFreeOn Q univ
  triangle : ∃ x y z, Q.adj x y ∧ Q.adj x z ∧ Q.adj y z
  start : Signing Q
  link : M → M → Prop
  signals : Signals Q h link

attribute [instance] CoreKit.fin CoreKit.dec

variable {h : ℕ}

/-- Cross edges in this extension are precisely x -- marker x.
The cap only uses missing triangles in the selected core part. -/
structure LeafKit (C : CoreKit h) (T : Type) [Fintype T] [DecidableEq T] where
  H : Graph T
  marker : (C.M ⊕ Fin 3) ↪ T
  tf : H.TriangleFree
  c : ℕ
  cap : ∀ (S : Finset (C.M ⊕ Fin 3)) (P : Finset T),
    (∀ x y z, C.Q.adj x y → C.Q.adj x z → C.Q.adj y z → ¬ ({x,y,z} : Finset _) ⊆ S) →
    H.Free P → (∀ x ∈ S, marker x ∉ P) → S.card + P.card ≤ c
  full : Finset T
  full_size : full.card = c
  full_free : H.Free full
  full_mark : ∀ x, marker x ∈ full
  witness : ∀ x y z, C.Q.adj x y → C.Q.adj x z → C.Q.adj y z →
    ∃ B : Finset T, H.Free B ∧ B.card + 2 = c ∧ ∀ u, marker u ∈ B ↔ u ∉ ({x,y,z} : Finset _)
  O : Finset ℕ
  last : ℕ
  part : ℕ → Finset T
  last_mem : last ∈ O
  greatest : ∀ i ∈ O, i ≤ last
  two : 2 ≤ O.card
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cover : ∀ u, ∃ i ∈ O, u ∈ part i
  final_part : ∀ u, u ∈ part last ↔ ∃ a, marker (inr a) = u
  free : ∀ i, H.Free (part i)

/-- The surplus counts only incidences into the private layer.
This margin allows even the original core edges to be bare. -/
structure LayerKit (C : CoreKit h) where
  U : Type
  [fin : Fintype U]
  [dec : DecidableEq U]
  G : Graph (U ⊕ Fin 3)
  e : C.M ↪ U
  Y : Finset U
  k : ℕ
  induced : ∀ x y, C.Q.adj x y ↔ G.adj (Sum.map e id x) (Sum.map e id y)
  only : ∀ x y, Marked G (inl x) y → ∃ v, e v = x
  selector : SelectorData G.oldPart (univ.map e) Y (imageLink e C.link) k (rim G)
  triangleLeaf : ∀ x y z, imageLink e C.link x y → G.oldPart.adj x z → G.oldPart.adj y z →
    ∃ B : Finset U, B ⊆ Y ∧ (B ∪ {x,y,z}).card = k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ G.oldPart.adj u v
  oneCap : ∀ s, Safe G s → s ⊆ (univ.map e ∪ Y).disjSum univ → s.card ≤ k
  cover : ∀ y ∈ Y, ∃ B : Finset U, B ⊆ Y ∧ y ∈ B ∧ B.card = k ∧ G.oldPart.Free B
  surplus : ∀ a : Fin 3, ∀ x : C.M,
    bareCount G (Y.disjSum ∅) (inl (e x)) + 4 * (Fintype.card (C.M ⊕ Fin 3) - 1) <
      bareCount G (Y.disjSum ∅) (inr a)

attribute [instance] LayerKit.fin LayerKit.dec

def MakeNegative : Prop := FibreAmplification → Nonempty NegativeSender
def MakeCore : Prop := NegativeSender → ∀ h, 0 < h → Nonempty (CoreKit h)
def MakeLeaves : Prop := ∀ {h} (C : CoreKit h),
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T), Nonempty (LeafKit C T)
def MakeLayer : Prop := ∀ {h} (C : CoreKit h) {T : Type} [Fintype T] [DecidableEq T],
  LeafKit C T → Nonempty (LayerKit C)

/-- Outer incidence data. No signing, signal, selector, price or execution
is requested here. Every private copy must agree on the same old labels. -/
structure OuterFrame {V : Type} [DecidableEq V] (D : Design V h)
    {C : CoreKit h} (L : LayerKit C) (m : ℕ) where
  U : Type
  [fin : Fintype U]
  [dec : DecidableEq U]
  G : Graph (U ⊕ Fin 3)
  p : Raw D U (D.S.card * m)
  ambient : p.H = G.oldPart
  f : C.M ↪ U
  core : p.M = univ.map f
  link : p.link = imageLink f C.link
  size : p.k = L.k
  only : ∀ x y, Marked G (inl x) y → ∃ v, f v = x
  copies : ∀ i ∈ D.S, ∃ g : L.U ↪ U, (∀ v, g (L.e v) = f v) ∧ p.layer i = L.Y.map g ∧
    ∀ x y, L.G.adj x y ↔ G.adj (Sum.map g id x) (Sum.map g id y)
  surplus : ∀ x ∈ roots U, ∀ y ∈ p.M.disjSum univ, y ∉ roots U →
    bareCount G univ y + 3 * ((p.M.disjSum (univ : Finset (Fin 3))).card - 1) < bareCount G univ x
  off : Disjoint p.M p.W
  extra : Finset U
  slack : extra.card + D.S.card + 4 < p.m
  cover : ∀ x : U, (∀ j, x ∉ p.cls j) → x ∈ extra
  parts : extra ⊆ p.M ∪ p.W ∪ D.S.biUnion p.layer
  repeatCover : ∀ i ∈ D.S, ∀ j, D.home i ∈ D.N j →
    ∀ y ∈ p.layer i, ∃ a ⊆ p.cls j, extra.card + 2 < a.card ∧ ∀ x ∈ a, G.oldPart.adj x y
  markerCap : ∀ s, Safe G s → s ⊆ (p.M ∪ p.W).disjSum univ → s.card ≤ p.W.card

attribute [instance] OuterFrame.fin OuterFrame.dec

def MakeOuter : Prop := ∀ h : ℕ, 0 < h → ∀ k : ℕ, h < k →
  ∀ D : Design (Finset (Fin (3*k+1))) h, IsCube k D → Ranked D →
    ∀ (C : CoreKit h) (L : LayerKit C), ∃ m₀, ∀ m ≥ m₀, Nonempty (OuterFrame D L m)

end Contracts
end Price58.R6
