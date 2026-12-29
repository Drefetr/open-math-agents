import CubeSupport
import StarTrace
import BareModel

/-! The complete graph-side price statement, including uniform choices
for a family of sides. The bare realization at the end is separate
from the problem of realizing the sides on a noncolourable host. -/
namespace Price58
open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ}
    {D : Design V h} {P : Grouped D U C}

/-- A price interval with a fixed winning pair, a prescribed star of
old erasures, and lower bound against arbitrary changes and reselection. -/
def Graph.Price (H : Graph U) (C h r : ℕ)
    (c : U) (L : Finset U) (R : Fin 3 → Finset U) : Prop :=
  H.Cap C ∧ (∃ t, H.Free t ∧ t.card = C) ∧
  H.Extension C Graph.joined (fun i => R i.castSucc) ∧
  (∀ K : Graph U, H.Affordable K h → ∀ G : Graph (Fin 3),
    ∀ A : Fin 3 → Finset U, ¬ K.Extension C G A) ∧
  c ∉ L ∧ L.card = r ∧ (∀ x ∈ L, H.adj c x) ∧ R 2 = insert c L ∧
  ∃ K : Graph U, H.Affordable K r ∧ K.Extension C triple R ∧
    ∀ x y, K.adj x y ↔ H.adj x y ∧ ¬ (x = c ∧ y ∈ L) ∧ ¬ (y = c ∧ x ∈ L)

namespace StarChoice
variable (w : StarChoice P)

theorem leaf_edges : ∀ x ∈ w.leaves, P.H.adj w.c x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact P.cls_edges _ _ (D.origin.symm ▸ hi) _ w.hc _ (w.hl i hi)

theorem leaves_size : w.leaves.card = D.S.card := by
  refine card_image_of_injOn ?_
  intro i hi j hj eq
  exact (P.cls_tag i _ (w.hl _ hi)).symm.trans
    ((congrArg P.tag eq).trans (P.cls_tag j _ (w.hl _ hj)))

theorem price [Fintype V] (o : Outer P) (rank : Ranked D) (tri : P.H.TriangleFree) :
    P.H.Price C h D.S.card w.c w.leaves w.rows := by
  obtain ⟨cap,attain⟩ := o.exact_cap rank tri
  refine ⟨cap,attain,?_,fun _ cheap => P.no_triple cheap,
    fun mem => P.H.loop _ (w.leaf_edges _ mem),w.leaves_size,w.leaf_edges,rfl,
    w.erased,w.erasures,w.extend o rank tri,fun _ _ => Iff.rfl⟩
  have eq : (fun i : Fin 2 => w.rows i.castSucc) =
      (fun i : Fin 2 => if i = 0 then D.S.image w.p else D.S.image w.q) := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  rw [eq]
  exact P.pair (o.traces rank) tri w.p w.q w.hp w.hq w.pq

/-- Reuse the same representatives for any signing or execution with
these classes. Only the unedited sides and local data may vary. -/
theorem uniform [Fintype V] {Q : Grouped D U C} (same : Q.cls = P.cls)
    (o : Outer Q) (rank : Ranked D) (tri : Q.H.TriangleFree) :
    Q.H.Price C h D.S.card w.c w.leaves w.rows := by
  let v : StarChoice Q :=
    ⟨w.p,w.q,w.l,w.c,by rw [same]; exact w.hp,by rw [same]; exact w.hq,
     by rw [same]; exact w.hl,by rw [same]; exact w.hc,w.pq,w.pl,w.ql⟩
  exact v.price o rank tri
end StarChoice

/-- Complete grouped-layer transfer. The conclusion for the original
side is explicit so that the uniform clause cannot be vacuous. -/
theorem grouped_transfer [Fintype V] (o : Outer P) (rank : Ranked D) (tri : P.H.TriangleFree) :
    ∃ c L R, P.H.Price C h D.S.card c L R ∧
      ∀ Q : Grouped D U C, Q.cls = P.cls → Outer Q → Q.H.TriangleFree →
        Q.H.Price C h D.S.card c L R := by
  obtain ⟨w⟩ := o.choices
  exact ⟨_,_,_,w.price o rank tri,fun _ same out tf => w.uniform same out rank tf⟩

/-- No assumptions about index graphs or finite searches. The remaining
hypotheses are on a terminal side of the proposed construction. -/
theorem unbounded_transfer (h : ℕ) :
    ∃ k : ℕ, h < k ∧ ∃ D : Design (Finset (Fin (3*k+1))) h, IsCube k D ∧ Ranked D ∧
      ∀ (U : Type) [DecidableEq U] (C : ℕ) (P : Grouped D U C),
        Outer P → P.H.TriangleFree →
        ∃ c L R, P.H.Price C h D.S.card c L R ∧
          ∀ Q : Grouped D U C, Q.cls = P.cls → Outer Q → Q.H.TriangleFree →
            Q.H.Price C h D.S.card c L R := by
  obtain ⟨k,hk,D,cube,rank⟩ := unbounded_design h
  exact ⟨k,hk,D,cube,rank,fun _ _ _ _ o tri => grouped_transfer o rank tri⟩

/-- Unconditional existence on finite triangle-free graphs. This result
makes no assertion of a three-deletion provenance for these graphs. -/
theorem unbounded_side (h : ℕ) :
    ∃ r : ℕ, h < r ∧ ∀ m : ℕ, r + 4 < m →
      ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Graph U) (c : U) (L : Finset U) (R : Fin 3 → Finset U),
        H.Price (r*m) h r c L R := by
  obtain ⟨k,_,D,_,rank⟩ := unbounded_design h
  refine ⟨D.S.card,D.large,?_⟩
  intro m size
  obtain ⟨T,finite,decEq,B,⟨o⟩,tri,_⟩ := bare_model D m size
  obtain ⟨w⟩ := o.choices
  exact ⟨T,finite,decEq,B.H,_,_,_,w.price o rank tri⟩

end Price58
