import Leaves73

/-!
Transport the unsigned selector and triangle witnesses along a pair of disjoint
embeddings. Incidences at private points suffice. Core pairs can change, and
there are no hypotheses on edges to vertices outside the copy.
-/

namespace Price58.R6.Switches

open Finset Sum

section Map

variable {A U : Type} (e : A ↪ U)

/-- Lift a map on old labels while keeping all three roots fixed. -/
private def liftOld : A ⊕ Fin 3 → U ⊕ Fin 3 := Sum.map e id

private theorem lift_inj : Function.Injective (liftOld e) := by
  rintro (x|x) (y|y) h
  · exact congrArg inl (e.injective (inl.inj h))
  · cases h
  · cases h
  · exact congrArg inr (inr.inj h)

/-- Off the image of the layer construction, use the marker of root zero. -/
private noncomputable def pushMarker (m : A ⊕ Fin 3 → A) : U ⊕ Fin 3 → U :=
  Function.extend (liftOld e) (fun x => e (m x)) (fun _ => e (m (.inr 0)))

private theorem pushMarker_apply (m : A ⊕ Fin 3 → A) (x : A ⊕ Fin 3) :
    pushMarker e m (liftOld e x) = e (m x) :=
  (lift_inj e).extend_apply _ _ _

private noncomputable def pushAssign (a : A → A ⊕ Fin 3) : U → U ⊕ Fin 3 :=
  Function.extend e (fun x => liftOld e (a x)) (fun _ => .inr 0)

private theorem pushAssign_apply (a : A → A ⊕ Fin 3) (x : A) :
    pushAssign e a (e x) = liftOld e (a x) :=
  e.injective.extend_apply _ _ _

variable {H : Graph A} {G : Graph U} {C D : Finset A} {k : ℕ}
    (same : ∀ x ∈ D, ∀ y, H.adj x y ↔ G.adj (e x) (e y))

include same in
private theorem pushFree {B : Finset A} (sub : B ⊆ D) (free : H.Free B) :
    G.Free (B.map e) := by
  intro u hu v hv edge
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact free _ hx _ hy ((same _ (sub hx) y).mpr edge)

variable [DecidableEq A] [DecidableEq U]

include same in
private noncomputable def pushPattern {O P : Finset ℕ} {last : ℕ}
    {zero one group : ℕ → Finset A} {marker : A ⊕ Fin 3 → A}
    (p : ProperPattern H C D k O P last zero one group marker) :
    ProperPattern G (C.map e) (D.map e) k O P last
      (fun i => (zero i).map e) (fun i => (one i).map e) (fun i => (group i).map e)
      (pushMarker e marker) where
  first := p.first
  valid := p.valid
  omitted := p.omitted
  last_only := p.last_only
  B := p.B.map e
  Z := p.Z.map e
  assign := pushAssign e p.assign
  subset := map_subset_map.mpr p.subset
  pattern := map_subset_map.mpr p.pattern
  size := (card_map _).trans p.size
  free := pushFree e same p.subset p.free
  avoids := (disjoint_map e).mpr p.avoids
  shape u hu := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    simp only [mem_map']
    exact p.shape x hx
  sees_one z hz i hi out y hy := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact (same _ (p.subset (p.pattern hx)) v).mp (p.sees_one x hx i hi out v hv)
  sees_group z hz y hy ne := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    rw [pushAssign_apply, pushMarker_apply] at ne
    exact (same _ (p.subset (p.pattern hx)) v).mp
      (p.sees_group x hx v hv (fun h => ne (congrArg e h)))
  distinct z hz w hw eq := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    simp only [pushAssign_apply, pushMarker_apply] at eq ⊢
    exact congrArg (liftOld e) (p.distinct _ hx _ hy (e.injective eq))
  nonroot z hz v eq := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    rw [pushAssign_apply] at eq
    cases h : p.assign x with
    | inl y =>
      rw [h] at eq
      have h' : e y = v := inl.inj eq
      subst v
      obtain ⟨mem,edge⟩ := p.nonroot x hx y h
      exact ⟨mem_map_of_mem e mem,(same _ (p.subset (p.pattern hx)) y).mp edge⟩
    | inr a => rw [h] at eq; cases eq
  once z hz w hw v a b := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    rw [pushAssign_apply] at a b
    have eq := lift_inj e (a.trans b.symm)
    cases h : p.assign x with
    | inl u => exact congrArg e (p.once _ hx _ hy u h (eq.symm.trans h))
    | inr i => rw [h] at a; cases a
  core_edges u hu v hv edge := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    rcases p.core_edges x hx y hy ((same _ (p.subset hx) y).mpr edge) with h|⟨m,h⟩
    · exact .inl ((congrArg e h).trans (pushMarker_apply e marker (inl y)).symm)
    · exact .inr ⟨mem_map_of_mem e m,
        (pushAssign_apply e p.assign x).trans (congrArg (liftOld e) h)⟩

include same in
private noncomputable def pushData {l : A → A → Prop} {r : Fin 3 → A → A → Prop}
    (s : SelectorData H C D l k r)
    (link : U → U → Prop) (rim : Fin 3 → U → U → Prop)
    (links : ∀ a u v, rim a u v → link u v)
    (reflect : ∀ a u v, rim a u v → ∃ x y, e x = u ∧ e y = v ∧ r a x y) :
    SelectorData G (C.map e) (D.map e) link k rim where
  separate := (disjoint_map e).mpr s.separate
  O := s.O
  last := s.last
  zero i := (s.zero i).map e
  one i := (s.one i).map e
  group i := (s.group i).map e
  marker := pushMarker e s.marker
  grouped i hi a h := by
    rw [show pushMarker e s.marker (inr a) = _ from pushMarker_apply e s.marker (inr a)] at h
    exact s.grouped i hi a ((mem_map' e).mp h)
  private_points i hi := by
    rw [← map_union, ← map_union]
    exact map_subset_map.mpr (s.private_points i hi)
  switches i hi u hu v hv := by
    rw [← map_union] at hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact (same _ (s.private_points i hi (mem_union_left _ hx)) y).mp (s.switches i hi x hx y hy)
  proper P hP := pushPattern e same (s.proper P hP)
  links a u v edge := by
    obtain ⟨x,y,rfl,rfl,h⟩ := reflect a u v edge
    obtain ⟨_,cx,cy⟩ := s.links a x y h
    exact ⟨links a _ _ edge,mem_map_of_mem e cx,mem_map_of_mem e cy⟩
  leaf a u v edge := by
    obtain ⟨x,y,rfl,rfl,h⟩ := reflect a u v edge
    obtain ⟨B,sub,sz,free,no,out,shape⟩ := s.leaf a x y h
    refine ⟨B.map e,map_subset_map.mpr sub,?_,pushFree e same sub free,?_,?_,?_⟩
    · simpa only [map_union, map_insert, map_singleton] using
        (card_map (f := e) (s := B ∪ {x,y})).trans sz
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
      exact ⟨fun q => (no _ hz).1 ((same _ (sub hz) x).mpr q),
        fun q => (no _ hz).2 ((same _ (sub hz) y).mpr q)⟩
    · rw [show pushMarker e s.marker (inr a) = _ from pushMarker_apply e s.marker (inr a)]
      exact fun m => out ((mem_map' e).mp m)
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
      obtain ⟨i,hi,m⟩ := shape z hz
      exact ⟨i,hi,by rw [← map_union]; exact mem_map_of_mem e m⟩

end Map

section Sum

variable {M Y U : Type}

private def together (f : M ↪ U) (g : Y ↪ U) (dis : ∀ u x, g u ≠ f x) : M ⊕ Y ↪ U :=
  ⟨Sum.elim f g, by
    rintro (x|x) (y|y) h
    · exact congrArg inl (f.injective h)
    · exact False.elim (dis y x h.symm)
    · exact False.elim (dis x y h)
    · exact congrArg inr (g.injective h)⟩

private theorem sameOn [Fintype Y] {H : Graph (M ⊕ Y)} {G : Graph U}
    (f : M ↪ U) (g : Y ↪ U) (dis : ∀ u x, g u ≠ f x)
    (inside : ∀ u v, H.adj (inr u) (inr v) ↔ G.adj (g u) (g v))
    (cross : ∀ u x, H.adj (inr u) (inl x) ↔ G.adj (g u) (f x)) :
    ∀ u ∈ ((∅ : Finset M).disjSum (univ : Finset Y)), ∀ v,
      H.adj u v ↔ G.adj (together f g dis u) (together f g dis v) := by
  rintro (x|u) hu
  · exact False.elim (notMem_empty x (inl_mem_disjSum.mp hu))
  rintro (y|v)
  · exact cross u y
  · exact inside u v

variable [Fintype M] [Fintype Y] [DecidableEq M] [DecidableEq Y] [DecidableEq U]
    {H : Graph (M ⊕ Y)} {k : ℕ}

/-- Place a selector in a larger old graph. Every target rim edge must come
from a source rim edge. Preservation of the link is used only on those edges. -/
noncomputable def mapSelector {l : M ⊕ Y → M ⊕ Y → Prop}
    {r : Fin 3 → M ⊕ Y → M ⊕ Y → Prop}
    (s : SelectorData H (univ.disjSum ∅) ((∅ : Finset M).disjSum univ) l k r)
    (G : Graph U) (f : M ↪ U) (g : Y ↪ U) (dis : ∀ u x, g u ≠ f x)
    (inside : ∀ u v, H.adj (inr u) (inr v) ↔ G.adj (g u) (g v))
    (cross : ∀ u x, H.adj (inr u) (inl x) ↔ G.adj (g u) (f x))
    (link : U → U → Prop) (rim : Fin 3 → U → U → Prop)
    (links : ∀ x y, l (inl x) (inl y) → link (f x) (f y))
    (reflect : ∀ a u v, rim a u v → ∃ x y, f x = u ∧ f y = v ∧ r a (inl x) (inl y)) :
    SelectorData G (univ.map f) (univ.map g) link k rim := by
  let e := together f g dis
  have mc : (univ.disjSum (∅ : Finset Y)).map e = univ.map f := by
    rw [disjSum_empty, Finset.map_map]
    rfl
  have md : ((∅ : Finset M).disjSum univ).map e = univ.map g := by
    rw [empty_disjSum, Finset.map_map]
    rfl
  rw [← mc, ← md]
  refine pushData e (sameOn f g dis inside cross) s link rim ?_ ?_
  · intro a u v edge
    obtain ⟨x,y,rfl,rfl,h⟩ := reflect a u v edge
    exact links x y (s.links a _ _ h).1
  · intro a u v edge
    obtain ⟨x,y,hx,hy,h⟩ := reflect a u v edge
    exact ⟨inl x,inl y,hx,hy,h⟩

omit [Fintype M] in
/-- The three restored labels are unconstrained in the target graph. All
nonadjacencies with at least one private endpoint persist. -/
theorem mapTriangle {Q : Graph (M ⊕ Fin 3)}
    (tri : ∀ x y z : M, Q.oldPart.adj x y → Q.oldPart.adj x z → Q.oldPart.adj y z →
      ∃ B ⊆ ((∅ : Finset M).disjSum univ : Finset (M ⊕ Y)),
        (B ∪ {inl x,inl y,inl z}).card = k + 1 ∧
        ∀ u ∈ B, ∀ v ∈ B ∪ {inl x,inl y,inl z}, ¬ H.adj u v)
    (G : Graph U) (f : M ↪ U) (g : Y ↪ U) (dis : ∀ u x, g u ≠ f x)
    (inside : ∀ u v, H.adj (inr u) (inr v) ↔ G.adj (g u) (g v))
    (cross : ∀ u x, H.adj (inr u) (inl x) ↔ G.adj (g u) (f x))
    (x y z : M) (xy : Q.oldPart.adj x y) (xz : Q.oldPart.adj x z) (yz : Q.oldPart.adj y z) :
    ∃ B ⊆ univ.map g, (B ∪ {f x,f y,f z}).card = k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {f x,f y,f z}, ¬ G.adj u v := by
  let e := together f g dis
  have md : ((∅ : Finset M).disjSum univ).map e = univ.map g := by
    rw [empty_disjSum, Finset.map_map]
    rfl
  obtain ⟨B,sub,sz,no⟩ := tri x y z xy xz yz
  have restore : (B ∪ {inl x,inl y,inl z}).map e = B.map e ∪ {f x,f y,f z} := by
    rw [map_union,map_insert,map_insert,map_singleton]
    rfl
  refine ⟨B.map e,?_,?_,?_⟩
  · rw [← md]
    exact map_subset_map.mpr sub
  · rw [← restore,card_map,sz]
  · rw [← restore]
    intro u hu v hv edge
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact no _ ha _ hb ((sameOn f g dis inside cross _ (sub ha) _).mpr edge)

end Sum
end Price58.R6.Switches
