import OuterRaw75
import OuterCapMap75
import OuterSelector75
import OuterSignals75

/-! The local interface need not exhaust the old type. Extend each map
to the unused labels injectively without imposing any edges on them.
All adjacency transports below use only the core and private subset. -/

namespace Price58.R6.Outer75.Plan
open Finset Sum Walk Contracts
noncomputable section
variable {V : Type} [DecidableEq V] {h : ℕ} (p : Plan V h)

private def spare : p.L.U ↪ Fin p.bonus :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    unfold bonus
    omega))

variable (m : ℕ) (hm : p.threshold ≤ m)

private def place (i : ↥p.D.S) (v : p.L.U) : p.U m := by
  classical
  exact if hx : ∃ x, p.L.e x = v then p.f m (Classical.choose hx)
    else if hy : v ∈ p.L.Y then p.put m i ⟨v,hy⟩ else p.mark m (inr (0,p.spare v))

def copy (i : ↥p.D.S) : p.L.U ↪ p.U m where
  toFun := p.place m i
  inj' := by
    intro x y eq
    unfold place at eq
    split at eq
    · rename_i a
      split at eq
      · rename_i b
        exact (Classical.choose_spec a).symm.trans
          ((congrArg p.L.e ((p.f m).injective eq)).trans (Classical.choose_spec b))
      · split at eq <;> cases eq
    · split at eq <;> split at eq
      · cases eq
      · split at eq
        · exact congrArg Subtype.val ((p.put m i).injective eq)
        · cases eq
      · cases eq
      · split at eq
        · cases eq
        · exact p.spare.injective (congrArg Prod.snd (inr.inj ((p.mark m).injective eq)))

theorem copy_e (i : ↥p.D.S) (v : p.C.M) : p.copy m i (p.L.e v) = p.f m v := by
  change p.place m i _ = _
  unfold place
  rw [dif_pos (show ∃ x, p.L.e x = p.L.e v from ⟨v,rfl⟩)]
  exact congrArg (p.f m) (p.L.e.injective (Classical.choose_spec (show ∃ x, p.L.e x = p.L.e v from ⟨v,rfl⟩)))

theorem copy_y (i : ↥p.D.S) (v : p.Y) : p.copy m i v.val = p.put m i v := by
  have no : ¬ ∃ x, p.L.e x = v.val := by
    rintro ⟨x,e⟩
    exact disjoint_left.mp p.L.selector.separate (mem_map.mpr ⟨x,mem_univ _,e⟩) v.property
  change p.place m i _ = _
  unfold place
  rw [dif_neg no,dif_pos v.property]

theorem mapped_core (i : ↥p.D.S) : (univ.map p.L.e).map (p.copy m i) = p.M m := by
  rw [Finset.map_map]
  exact congrArg (fun f : p.C.M ↪ p.U m => univ.map f)
    (Function.Embedding.ext (p.copy_e m i))

theorem mapped_layer (i : ↥p.D.S) : p.L.Y.map (p.copy m i) = p.layer m i := by
  rw [p.layer_eq]
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,(p.copy_y m i ⟨v,hv⟩).symm⟩
  · intro hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨v.val,v.property,p.copy_y m i v⟩

def region := (univ.map p.L.e ∪ p.L.Y).disjSum (univ : Finset (Fin 3))

private theorem classify (x : p.L.U ⊕ Fin 3) (hx : x ∈ p.region) :
    (∃ v, p.core v = x) ∨ (∃ y : p.Y, inl y.val = x) := by
  cases x with
  | inr a => exact .inl ⟨inr a,rfl⟩
  | inl u =>
    rcases mem_union.mp (inl_mem_disjSum.mp hx) with hc|hy
    · obtain ⟨v,_,rfl⟩ := mem_map.mp hc
      exact .inl ⟨inl v,rfl⟩
    · exact .inr ⟨⟨u,hy⟩,rfl⟩

private theorem copy_core (i : ↥p.D.S) (x : p.Q) :
    Sum.map (p.copy m i) id (p.core x) = Sum.map (p.f m) id x := by
  cases x with
  | inl v => exact congrArg inl (p.copy_e m i v)
  | inr _ => rfl

private theorem copy_leaf (i : ↥p.D.S) (y : p.Y) :
    Sum.map (p.copy m i) (id : Fin 3 → Fin 3) (inl y.val) = inl (p.put m i y) :=
  congrArg inl (p.copy_y m i y)

private theorem cross (i : ↥p.D.S) (v : p.Q) (y : p.Y) :
    (p.G m hm).adj (inl (p.put m i y)) (Sum.map (p.f m) id v) ↔
      p.L.G.adj (inl y.val) (p.core v) := by
  cases v <;> rfl

theorem copy_induced (i : ↥p.D.S) :
    ∀ x ∈ p.region, ∀ y ∈ p.region,
      (p.G m hm).adj (Sum.map (p.copy m i) id x) (Sum.map (p.copy m i) id y) ↔ p.L.G.adj x y := by
  intro x hx y hy
  rcases p.classify x hx with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases p.classify y hy with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [p.copy_core,p.copy_core,p.induced]
    exact p.L.induced u v
  · rw [p.copy_core,p.copy_leaf]
    exact ⟨fun e => p.L.G.symm ((p.cross m hm i u v).mp ((p.G m hm).symm e)),
      fun e => (p.G m hm).symm ((p.cross m hm i u v).mpr (p.L.G.symm e))⟩
  · rw [p.copy_leaf,p.copy_core]
    exact p.cross m hm i v u
  · rw [p.copy_leaf,p.copy_leaf]
    exact ⟨fun e => e.2,fun e => ⟨rfl,e⟩⟩

private theorem copy_only (i : ↥p.D.S) :
    ∀ x y, Marked (p.G m hm) x y → x ∈ ((univ.map p.L.e).map (p.copy m i)).disjSum univ := by
  rw [p.mapped_core]
  exact p.only m hm

def privateLayer (i : ↥p.D.S) :
    SelectorData (p.G m hm).oldPart (p.M m) (p.layer m i)
      (imageLink (p.f m) p.C.link) p.L.k (rim (p.G m hm)) := by
  rw [← p.mapped_core m i,← p.mapped_layer m i]
  refine transportSelector75 p.L.selector (p.copy m i) ?_ ?_ ?_
  · intro x hx y hy
    exact p.copy_induced m hm i _ (inl_mem_disjSum.mpr hx) _ (inl_mem_disjSum.mpr hy)
  · rintro _ _ ⟨x,y,rfl,rfl,l⟩
    exact ⟨x,y,(p.copy_e m i x).symm,(p.copy_e m i y).symm,l⟩
  · intro a u v edge
    obtain ⟨x,y,⟨ax,ay,xy⟩,rfl,rfl⟩ :=
      (rim75 (p.f m) (p.induced m hm) (p.only m hm) a u v).mp edge
    exact ⟨p.L.e x,p.L.e y,⟨(p.L.induced (inr a) (inl x)).mp ax,
      (p.L.induced (inr a) (inl y)).mp ay,(p.L.induced (inl x) (inl y)).mp xy⟩,
      p.copy_e m i x,p.copy_e m i y⟩

theorem triangleLeaf (i : ↥p.D.S) :
    ∀ x y z, imageLink (p.f m) p.C.link x y →
      (p.G m hm).oldPart.adj x z → (p.G m hm).oldPart.adj y z →
    ∃ B : Finset (p.U m), B ⊆ p.layer m i ∧ (B ∪ {x,y,z}).card = p.L.k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ (p.G m hm).oldPart.adj u v := by
  rw [← p.mapped_layer m i]
  refine liftTriangle75 (p.copy m i) (p.copy_induced m hm i) (p.copy_only m hm i)
    ?_ p.L.triangleLeaf
  rintro _ _ ⟨x,y,rfl,rfl,l⟩
  exact ⟨p.L.e x,mem_map_of_mem _ (mem_univ _),p.L.e y,mem_map_of_mem _ (mem_univ _),
    ⟨x,y,rfl,rfl,l⟩,(p.L.induced (inl x) (inl y)).mp (p.C.signals.marked l).1,
    p.copy_e m i x,p.copy_e m i y⟩

theorem oneCap (i : ↥p.D.S) : ∀ s, Safe (p.G m hm) s →
    s ⊆ (p.M m ∪ p.layer m i).disjSum univ → s.card ≤ p.L.k := by
  rw [← p.mapped_core m i,← p.mapped_layer m i]
  exact liftCap75 (p.copy m i) (p.copy_induced m hm i) (p.copy_only m hm i) p.L.oneCap

def signals : Signals (p.G m hm) h (imageLink (p.f m) p.C.link) := by
  have eq : imageLink (p.f m) p.C.link = liftLink75 (p.f m) p.C.link := by
    funext x y
    apply propext
    exact ⟨fun ⟨a,b,e,f,l⟩ => ⟨a,b,l,e,f⟩,fun ⟨a,b,l,e,f⟩ => ⟨a,b,e,f,l⟩⟩
  rw [eq]
  exact liftSignals75 (p.f m) (p.induced m hm) (p.only m hm) p.C.signals

end
end Price58.R6.Outer75.Plan
