import R6Contracts

/-! Transport the actual subgraphs and witnesses. A target exterior vertex
cannot be a new triangle centre, even for an edge inside the image. -/

namespace Price58.R6
open Walk Sum FiveIndex
variable {U V : Type} {h : ℕ}

theorem imageLink_iff (f : U ↪ V) (link : U → U → Prop) (u v : U) :
    imageLink f link (f u) (f v) ↔ link u v := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    obtain rfl := f.injective hx
    obtain rfl := f.injective hy
    exact e
  · exact fun e => ⟨u,v,rfl,rfl,e⟩

/-- Push forward a graph with isolated vertices outside the image. -/
def mapSubgraph (f : U ↪ V) (J : Graph U) : Graph V where
  adj := imageLink f J.adj
  symm := fun ⟨u,v,hu,hv,e⟩ => ⟨v,u,hv,hu,J.symm e⟩
  loop := by
    rintro x ⟨u,v,hu,hv,e⟩
    obtain rfl := f.injective (hu.trans hv.symm)
    exact J.loop _ e

/-- Transport each of the sender subgraphs individually. Additional edges of the
target, including edges between signal endpoints, do not enter these copies. -/
def mapSenders {H : Graph U} {K : Graph V} {x y : U} (f : U ↪ V)
    (sub : ∀ x y, H.adj x y → K.adj (f x) (f y)) (S : Senders H x y h) :
    Senders K (f x) (f y) h where
  a := f S.a
  b := f S.b
  same := S.same
  edge := sub _ _ S.edge
  copy i := mapSubgraph f (S.copy i)
  sub := by
    rintro i _ _ ⟨u,v,rfl,rfl,e⟩
    exact sub _ _ (S.sub i e)
  first i := ⟨x,y,rfl,rfl,S.first i⟩
  second i := ⟨S.a,S.b,rfl,rfl,S.second i⟩
  separation := by
    intro i u v hu hv
    have sep (p q : U) (hp : p = x ∨ p = y) (hq : q = S.a ∨ q = S.b) :
        f p ≠ f q ∧ ¬ (mapSubgraph f (S.copy i)).adj (f p) (f q) := by
      obtain ⟨ne,absent⟩ := S.separation i p q hp hq
      exact ⟨fun e => ne (f.injective e), fun e => absent ((imageLink_iff f _ _ _).mp e)⟩
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> apply sep <;> simp
  apart := by
    rintro i j ne _ _ _ ⟨p,q,rfl,rfl,e⟩ ⟨s,t,hs,rfl,d⟩
    obtain rfl := f.injective hs
    simpa only [Function.Embedding.apply_eq_iff_eq] using S.apart i j ne _ _ _ e d
  forces := by
    intro i d sym good
    exact S.forces i (fun p q => d (f p) (f q)) (fun _ _ => sym _ _)
      fun p q r a b c => good (f p) (f q) (f r)
        ⟨p,q,rfl,rfl,a⟩ ⟨q,r,rfl,rfl,b⟩ ⟨r,p,rfl,rfl,c⟩

section Rooted
variable {G : Graph (U ⊕ Fin 3)} {T : Graph (V ⊕ Fin 3)}
  {link : U → U → Prop}
  (f : U ↪ V)
  (induced : ∀ x y, G.adj x y ↔ T.adj (Sum.map f id x) (Sum.map f id y))
  (only : ∀ x y, Marked T (inl x) y → ∃ u, f u = x)

private noncomputable def mapColour (s : Signing G) (x y : V) : Bool := by
  classical
  exact if imageLink f (fun a b => s.c a b = true) x y then true else false

private theorem mapColour_apply (s : Signing G) (u v : U) :
    mapColour f s (f u) (f v) = s.c u v := by
  simp only [mapColour, imageLink_iff]
  cases s.c u v <;> rfl

include induced only in
/-- A signing extends across bare exterior edges. The arbitrary default colour
is never used by the triangle condition. -/
noncomputable def extendSigning (s : Signing G) : Signing T where
  c := mapColour f s
  sym := by
    intro x y
    let rel (a b : U) := s.c a b = true
    have sw (x y : V) : imageLink f rel x y → imageLink f rel y x := by
      rintro ⟨u,v,hu,hv,e⟩
      exact ⟨v,u,hv,hu,(s.sym v u).trans e⟩
    have iff : imageLink f rel x y ↔ imageLink f rel y x := ⟨sw x y,sw y x⟩
    unfold rel at iff
    unfold mapColour
    split
    · rename_i hxy
      exact (if_pos (iff.mp hxy)).symm
    · rename_i hxy
      exact (if_neg (mt iff.mpr hxy)).symm
  good := by
    intro x y z xy yz zx
    obtain ⟨u,rfl⟩ := only x (inl y) ⟨xy,inl z,zx,T.symm yz⟩
    obtain ⟨v,rfl⟩ := only y (inl z) ⟨yz,inl (f u),xy,T.symm zx⟩
    obtain ⟨w,rfl⟩ := only z (inl (f u)) ⟨zx,inl (f v),yz,T.symm xy⟩
    simp only [mapColour_apply]
    exact s.good u v w ((induced (inl u) (inl v)).mpr xy)
      ((induced (inl v) (inl w)).mpr yz) ((induced (inl w) (inl u)).mpr zx)

include induced only in
theorem extendSigning_apply (s : Signing G) (u v : U) :
    (extendSigning f induced only s).c (f u) (f v) = s.c u v :=
  mapColour_apply f s u v

include induced only in
theorem imageRim (a : Fin 3) (x y : V) :
    rim T a x y ↔ imageLink f (rim G a) x y := by
  constructor
  · rintro ⟨ax,ay,xy⟩
    have m : Marked T (inl x) (inl y) := ⟨xy,_,ax,ay⟩
    obtain ⟨u,rfl⟩ := only _ _ m
    obtain ⟨v,rfl⟩ := only _ _ m.symm
    exact ⟨u,v,rfl,rfl,(induced (inr a) (inl u)).mpr ax,
      (induced (inr a) (inl v)).mpr ay,(induced (inl u) (inl v)).mpr xy⟩
  · rintro ⟨u,v,rfl,rfl,au,av,uv⟩
    exact ⟨(induced (inr a) (inl u)).mp au,(induced (inr a) (inl v)).mp av,
      (induced (inl u) (inl v)).mp uv⟩

include induced in
private theorem copySpec (s : Signals G h link) (x y : V) (p : imageLink f link x y) :
    ∃ S : Senders T.oldPart x y h, ∀ u v, f u = x → f v = y → ∀ e : link u v,
      let D := s.copies u v e
      S.a = f D.a ∧ S.b = f D.b ∧ S.same = D.same := by
  obtain ⟨u,v,rfl,rfl,e⟩ := p
  have sub (x y : U) : G.oldPart.adj x y → T.oldPart.adj (f x) (f y) :=
    (induced (inl x) (inl y)).mp
  refine ⟨mapSenders f sub (s.copies u v e),?_⟩
  intro a b ha hb _
  obtain rfl := f.injective ha
  obtain rfl := f.injective hb
  exact ⟨rfl,rfl,rfl⟩

include induced only in
/-- Transport the full family with the same reference edge on all three roots. -/
noncomputable def mapSignals (s : Signals G h link) : Signals T h (imageLink f link) where
  copies x y p := (copySpec f induced s x y p).choose
  label a i := f (s.label a i)
  inj a := f.injective.comp (s.inj a)
  exact_rim := by
    intro a x y
    rw [imageRim f induced only]
    constructor
    · rintro ⟨u,v,rfl,rfl,p⟩
      obtain ⟨i,hi⟩ := (s.exact_rim a u v).mp p
      exact ⟨i, by simpa only [SamePair, Function.Embedding.apply_eq_iff_eq] using hi⟩
    · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨_,_,rfl,rfl,(s.exact_rim a _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨_,_,rfl,rfl,(s.exact_rim a _ _).mpr ⟨i,.inr ⟨rfl,rfl⟩⟩⟩
  covered := by
    intro a x y e
    obtain ⟨u,v,rfl,rfl,p⟩ := (imageRim f induced only a x y).mp e
    exact ⟨_,_,rfl,rfl,s.covered a u v p⟩
  actual := by
    rintro x y ⟨u,v,rfl,rfl,p⟩
    obtain ⟨a,e⟩ := s.actual u v p
    exact ⟨a,(imageRim f induced only a _ _).mpr ⟨u,v,rfl,rfl,e⟩⟩
  u := f s.u
  v := f s.v
  reference := by
    intro a i p
    have e := (imageLink_iff f link _ _).mp p
    obtain ⟨ha,hb,hs⟩ := (copySpec f induced s _ _ p).choose_spec _ _ rfl rfl e
    obtain ⟨hu,hv,hc⟩ := s.reference a i e
    exact ⟨ha.trans (congrArg f hu), hb.trans (congrArg f hv),hs.trans hc⟩

end Rooted
end Price58.R6

namespace Price58.R6

open Finset

section SelectorTransport

variable {U V : Type} {H : Graph U} {K : Graph V} {M Y : Finset U} {k : ℕ}
  (e : U ↪ V) (ind : ∀ x y, K.adj (e x) (e y) ↔ H.adj x y)

include ind in
private theorem selectorFree {B : Finset U} (h : H.Free B) : K.Free (B.map e) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact fun a => h x hx y hy ((ind x y).mp a)

variable [DecidableEq U] [DecidableEq V]

/-- Assignments are transported on both their arguments and values.
The retraction is only read at points of the embedded layer. -/
private def selectorPattern (f : V → U) (fe : ∀ u, f (e u) = u)
    {O P : Finset ℕ} {last : ℕ} {zero one group : ℕ → Finset U}
    {marker : U ⊕ Fin 3 → U} (p : ProperPattern H M Y k O P last zero one group marker) :
    ProperPattern K (M.map e) (Y.map e) k O P last
      (fun i => (zero i).map e) (fun i => (one i).map e) (fun i => (group i).map e)
      (fun a => e (marker (Sum.map f id a))) := by
  have back (a : U ⊕ Fin 3) : Sum.map f id (Sum.map e id a) = a := by
    cases a <;> simp [fe]
  refine {
    first := p.first
    valid := p.valid
    omitted := p.omitted
    last_only := p.last_only
    B := p.B.map e
    Z := p.Z.map e
    assign := fun v => Sum.map e id (p.assign (f v))
    subset := map_subset_map.mpr p.subset
    pattern := map_subset_map.mpr p.pattern
    size := (card_map _).trans p.size
    free := selectorFree e ind p.free
    avoids := (disjoint_map e).mpr p.avoids
    shape := ?_
    sees_one := ?_
    sees_group := ?_
    distinct := ?_
    nonroot := ?_
    once := ?_
    core_edges := ?_ }
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    simpa only [mem_map'] using p.shape x hx
  · intro u hu i hi skip v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact (ind z y).mpr (p.sees_one z hz i hi skip y hy)
  · intro u hu v hv ne
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    rw [fe,back] at ne
    exact (ind z y).mpr (p.sees_group z hz y hy fun eq => ne (congrArg e eq))
  · intro u hu v hv eq
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    simp only [fe,back] at eq ⊢
    exact congrArg (Sum.map e id) (p.distinct z hz w hw (e.injective eq))
  · intro u hu v eq
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
    have h := congrArg (Sum.map f id) eq
    rw [fe,back] at h
    have hv : e (f v) = v := by
      rw [fe,h] at eq
      exact Sum.inl.inj eq
    obtain ⟨sub,a⟩ := p.nonroot z hz (f v) h
    exact ⟨hv ▸ mem_map_of_mem e sub, hv ▸ (ind z (f v)).mpr a⟩
  · intro u hu v hv t eq₁ eq₂
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    have h := congrArg (Sum.map f id) eq₁
    have g := congrArg (Sum.map f id) eq₂
    rw [fe,back] at h g
    exact congrArg e (p.once z hz w hw (f t) h g)
  · intro u hu v hv a
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    rcases p.core_edges x hx y hy ((ind x y).mp a) with h | ⟨hm,h⟩
    · exact .inl (by simp [fe,h])
    · exact .inr ⟨mem_map_of_mem e hm,by simp [fe,h]⟩

/-- Move the entire selector along an induced embedding. Every target rim
must come from a source rim. The target link may contain additional pairs. -/
noncomputable def mapSelector {link : U → U → Prop} {rim : Fin 3 → U → U → Prop}
    {link' : V → V → Prop} {rim' : Fin 3 → V → V → Prop}
    (d : SelectorData H M Y link k rim)
    (links : ∀ x y, link x y → link' (e x) (e y))
    (rims : ∀ a u v, rim' a u v → ∃ x y, e x = u ∧ e y = v ∧ rim a x y) :
    SelectorData K (M.map e) (Y.map e) link' k rim' := by
  letI : Nonempty U := ⟨d.marker (.inr 0)⟩
  let f := Function.invFun e
  have fe : ∀ u, f (e u) = u := Function.leftInverse_invFun e.injective
  refine {
    separate := (disjoint_map e).mpr d.separate
    O := d.O
    last := d.last
    zero := fun i => (d.zero i).map e
    one := fun i => (d.one i).map e
    group := fun i => (d.group i).map e
    marker := fun a => e (d.marker (Sum.map f id a))
    grouped := fun i hi a ha => d.grouped i hi a ((mem_map' e).mp ha)
    private_points := ?_
    switches := ?_
    proper := fun P hp => selectorPattern e ind f fe (d.proper P hp)
    links := ?_
    leaf := ?_ }
  · intro i hi
    rw [← map_union, ← map_union]
    exact map_subset_map.mpr (d.private_points i hi)
  · intro i hi u hu v hv
    rw [← map_union] at hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact (ind x y).mpr (d.switches i hi x hx y hy)
  · intro a u v r
    obtain ⟨x,y,rfl,rfl,h⟩ := rims a u v r
    obtain ⟨l,hx,hy⟩ := d.links a x y h
    exact ⟨links x y l,mem_map_of_mem e hx,mem_map_of_mem e hy⟩
  · intro a u v r
    obtain ⟨x,y,rfl,rfl,h⟩ := rims a u v r
    obtain ⟨B,sub,sz,free,cross,out,shape⟩ := d.leaf a x y h
    refine ⟨B.map e,map_subset_map.mpr sub,?_,selectorFree e ind free,?_,
      fun hm => out ((mem_map' e).mp hm),?_⟩
    · simpa only [map_union,map_insert,map_singleton] using
        (card_map (s := B ∪ {x,y}) e).trans sz
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
      exact ⟨fun b => (cross z hz).1 ((ind z x).mp b),
        fun b => (cross z hz).2 ((ind z y).mp b)⟩
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
      obtain ⟨i,hi,hit⟩ := shape z hz
      exact ⟨i,hi,by rw [← map_union]; exact mem_map_of_mem e hit⟩


include ind in
/-- Carry a private witness and the same three vertices to the target.
Non-adjacency is needed only on pairs incident to the private witness. -/
theorem mapTriangleLeaf {x y z : U}
    (leaf : ∃ B : Finset U, B ⊆ Y ∧ (B ∪ {x,y,z}).card = k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ H.adj u v) :
    ∃ B : Finset V, B ⊆ Y.map e ∧ (B ∪ {e x,e y,e z}).card = k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {e x,e y,e z}, ¬ K.adj u v := by
  obtain ⟨B,sub,sz,none⟩ := leaf
  have union_eq : B.map e ∪ {e x,e y,e z} = (B ∪ {x,y,z}).map e := by
    rw [map_union,map_insert,map_insert,map_singleton]
  refine ⟨B.map e,map_subset_map.mpr sub,by rw [union_eq,card_map,sz],?_⟩
  intro u hu v hv
  rw [union_eq] at hv
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
  exact fun edge => none a ha b hb ((ind a b).mp edge)

end SelectorTransport
end Price58.R6

namespace Price58.R6
open Finset Sum Walk

section Safety
variable {X Z : Type} {G : Graph X} {H : Graph Z}
  (f : X ↪ Z) (induced : ∀ x y, G.adj x y ↔ H.adj (f x) (f y))
  (only : ∀ x y, Marked H x y → ∃ z, f z = x)

include induced only in
theorem bare_iff (x y : X) : Bare H (f x) (f y) ↔ Bare G x y := by
  constructor
  · rintro ⟨e,no⟩
    refine ⟨(induced x y).mpr e,?_⟩
    rintro ⟨w,a,b⟩
    exact no ⟨_,(induced w x).mp a,(induced w y).mp b⟩
  · rintro ⟨e,no⟩
    have xy := (induced x y).mp e
    refine ⟨xy,?_⟩
    rintro ⟨w,a,b⟩
    obtain ⟨v,rfl⟩ := only w (f x) ⟨a,f y,H.symm b,H.symm xy⟩
    exact no ⟨_,(induced v x).mpr a,(induced v y).mpr b⟩

include induced only in
theorem mapSafe_iff (S : Finset X) : Safe H (S.map f) ↔ Safe G S := by
  constructor
  · intro s
    exact ⟨fun x hx y hy b => s.1 _ (mem_map_of_mem f hx) _ (mem_map_of_mem f hy)
      ((bare_iff f induced only x y).mpr b), fun x hx y hy z hz xy yz zx =>
        s.2 _ (mem_map_of_mem f hx) _ (mem_map_of_mem f hy) _ (mem_map_of_mem f hz)
          ((induced x y).mp xy) ((induced y z).mp yz) ((induced z x).mp zx)⟩
  · intro s
    constructor
    · intro x hx y hy b
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact s.1 _ hu _ hv ((bare_iff f induced only u v).mp b)
    · intro x hx y hy z hz xy yz zx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      exact s.2 _ hu _ hv _ hw ((induced u v).mpr xy) ((induced v w).mpr yz)
        ((induced w u).mpr zx)

include induced only in
theorem mapSafeCap {S : Finset X} {k : ℕ}
    (cap : ∀ s, Safe G s → s ⊆ S → s.card ≤ k)
    (t : Finset Z) (safe : Safe H t) (sub : t ⊆ S.map f) : t.card ≤ k := by
  classical
  let s := S.filter fun x => f x ∈ t
  have eq : s.map f = t := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact (mem_filter.mp hx).2
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp (sub hz)
      exact mem_map_of_mem f (mem_filter.mpr ⟨hx,hz⟩)
  have ok : Safe G s := (mapSafe_iff f induced only s).mp (eq.symm ▸ safe)
  rw [← eq, card_map]
  exact cap s ok (filter_subset _ _)

end Safety

variable {U V : Type}

def rooted (e : U ↪ V) : (U ⊕ Fin 3) ↪ (V ⊕ Fin 3) :=
  e.sumMap (Function.Embedding.refl _)

theorem rooted_image (e : U ↪ V) (S : Finset U) :
    (S.disjSum (univ : Finset (Fin 3))).map (rooted e) = (S.map e).disjSum univ := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    cases x with
    | inl x => exact inl_mem_disjSum.mpr (mem_map_of_mem e (inl_mem_disjSum.mp hx))
    | inr i => exact inr_mem_disjSum.mpr (mem_univ i)
  · cases z with
    | inl x =>
      intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hx)
      exact mem_map.mpr ⟨inl v,inl_mem_disjSum.mpr hv,rfl⟩
    | inr i => exact fun _ => mem_map.mpr ⟨inr i,inr_mem_disjSum.mpr (mem_univ i),rfl⟩

theorem rooted_only {G : Graph (V ⊕ Fin 3)} (e : U ↪ V)
    (only : ∀ x y, Marked G (inl x) y → ∃ u, e u = x) :
    ∀ x y, Marked G x y → ∃ u, rooted e u = x := by
  rintro (x|i) y h
  · obtain ⟨u,rfl⟩ := only x y h
    exact ⟨inl u,rfl⟩
  · exact ⟨inr i,rfl⟩

end Price58.R6

namespace Price58.R6
open Finset Sum Walk
variable {U V : Type} {G : Graph (U ⊕ Fin 3)} {T : Graph (V ⊕ Fin 3)}
  (e : U ↪ V)
  (induced : ∀ x y, G.adj x y ↔ T.adj (Sum.map e id x) (Sum.map e id y))

include induced in
theorem mapRoots (free : G.Free (roots U)) : T.Free (roots V) := by
  rintro (x|a) hx (y|b) hy t
  · exact left_old x hx
  · exact left_old x hx
  · exact left_old y hy
  · exact free _ (right_root a) _ (right_root b) ((induced (inr a) (inr b)).mpr t)

include induced in
theorem mapFour [Fintype U] (four : FourFreeOn G univ) :
    FourFreeOn T ((univ.map e).disjSum univ) := by
  rw [← rooted_image]
  intro x hx y hy z hz w hw xy xz xw yz yw zw
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := mem_map.mp hy
  obtain ⟨c,_,rfl⟩ := mem_map.mp hz
  obtain ⟨d,_,rfl⟩ := mem_map.mp hw
  exact four _ (mem_univ a) _ (mem_univ b) _ (mem_univ c) _ (mem_univ d)
    ((induced a b).mpr xy) ((induced a c).mpr xz) ((induced a d).mpr xw)
    ((induced b c).mpr yz) ((induced b d).mpr yw) ((induced c d).mpr zw)

end Price58.R6
