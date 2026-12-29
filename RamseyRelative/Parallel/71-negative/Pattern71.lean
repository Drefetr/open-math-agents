import Separated71

/-! Pattern forcing in an induced K₄-free extension. Each old edge has
its own separated sender to one common, freely signable reference edge. -/

namespace Price58.R6
open Finset Sum
noncomputable section

variable {U : Type} {G : Graph U}

/-- The same finite extension serves all signings. Only the old edges are
constrained. In the extension direction even values on nonedges can be
prescribed, subject to symmetry. The parameter d bounds the distance from
the old vertices to the reference edge from below. -/
structure Pattern71 (c : Paint72 G) (d : ℕ) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  H : Graph V
  four : Walk.FourFreeOn H univ
  emb : U ↪ V
  induced : ∀ x y, H.adj (emb x) (emb y) ↔ G.adj x y
  ref : Bool → V
  edge : H.adj (ref false) (ref true)
  level : V → ℕ
  step : ∀ x y, H.adj x y → level y ≤ level x + 1
  low : ∀ x, level (emb x) = 0
  high : ∀ b, level (ref b) = max 4 d
  read : ∀ t : Paint72 H, ∀ x y, G.adj x y →
    t.c (emb x) (emb y) = if t.c (ref false) (ref true) then c.c x y else !(c.c x y)
  lift : ∀ (z : U → U → Bool) (b : Bool), (∀ x y, z x y = z y x) →
    (∀ x y, G.adj x y → z x y = if b then c.c x y else !(c.c x y)) →
    ∃ t : Paint72 H, t.c (ref false) (ref true) = b ∧ ∀ x y, t.c (emb x) (emb y) = z x y

attribute [instance] Pattern71.fin Pattern71.dec

namespace Pattern71
variable {c : Paint72 G} {d : ℕ} (P : Pattern71 c d)

/-- Even a walk that switches between senders must cross the full gap. -/
theorem distance (x : U) (b : Bool) (f : ℕ → P.V) (n : ℕ)
    (a : f 0 = P.emb x) (e : f n = P.ref b)
    (walk : ∀ k < n, P.H.adj (f k) (f (k+1))) : max 4 d ≤ n := by
  have bound (k : ℕ) (hk : k ≤ n) : P.level (f k) ≤ k := by
    induction k with
    | zero => rw [a,P.low]
    | succ k ih => exact (P.step _ _ (walk k hk)).trans (Nat.succ_le_succ (ih (by omega)))
  have h := bound n le_rfl
  rw [e,P.high] at h
  exact h

/-- The global choice is outside the quantifier over old edges. -/
theorem forces (t : Paint72 P.H) :
    (∀ x y, G.adj x y → t.c (P.emb x) (P.emb y) = c.c x y) ∨
    (∀ x y, G.adj x y → t.c (P.emb x) (P.emb y) = !(c.c x y)) := by
  cases h : t.c (P.ref false) (P.ref true) with
  | false => exact .inr fun x y e => by rw [P.read t x y e,h]; rfl
  | true => exact .inl fun x y e => by rw [P.read t x y e,h]; rfl

/-- Either orientation extends on the very same H, including all pair values. -/
theorem extend (b : Bool) :
    ∃ t : Paint72 P.H, t.c (P.ref false) (P.ref true) = b ∧
      ∀ x y, t.c (P.emb x) (P.emb y) = if b then c.c x y else !(c.c x y) :=
  P.lift (fun x y => if b then c.c x y else !(c.c x y)) b
    (fun x y => by rw [c.sym x y]) (fun _ _ _ => rfl)

theorem signable : Walk.Signable P.H := by
  obtain ⟨t,_⟩ := P.extend true
  exact ⟨t.c,t.sym,t.good⟩

/-- Exact description of restrictions as symmetric total functions.
Agreement or inversion is only required on edges. -/
theorem realises_iff (z : U → U → Bool) :
    (∃ t : Paint72 P.H, ∀ x y, t.c (P.emb x) (P.emb y) = z x y) ↔
    (∀ x y, z x y = z y x) ∧
    ((∀ x y, G.adj x y → z x y = c.c x y) ∨
     (∀ x y, G.adj x y → z x y = !(c.c x y))) := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun x y => by rw [← h,← h,t.sym],?_⟩
    exact (P.forces t).imp
      (fun e x y a => (h x y).symm.trans (e x y a))
      (fun e x y a => (h x y).symm.trans (e x y a))
  · rintro ⟨sym,ok|ok⟩
    · obtain ⟨t,_,ht⟩ := P.lift z true sym ok
      exact ⟨t,ht⟩
    · obtain ⟨t,_,ht⟩ := P.lift z false sym ok
      exact ⟨t,ht⟩

end Pattern71

namespace PatternConstruction71

private def base (G : Graph U) : Graph (U ⊕ Bool) where
  adj
    | inl x, inl y => G.adj x y
    | inr a, inr b => a ≠ b
    | _, _ => False
  symm := by
    rintro (x|a) (y|b) e
    · exact G.symm e
    · exact e
    · exact e
    · exact Ne.symm e
  loop := by
    rintro (x|a)
    · exact G.loop _
    · exact fun h => h rfl

private theorem no_tri : ∀ a b c : Bool, a ≠ b → b ≠ c → c ≠ a → False := by decide

private theorem base_four [Fintype U] (h4 : Walk.FourFreeOn G univ) :
    Walk.FourFreeOn (base G) univ := by
  rintro (x|a) _ (y|b) _ (z|c) _ (w|d) _ xy xz xw yz yw zw
  all_goals first | exact xy | exact xz | exact xw | skip
  · exact h4 _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) xy xz xw yz yw zw
  · exact no_tri a b c xy yz (Ne.symm xz)

private def initial (p : Paint72 G) (b : Bool) : Paint72 (base G) where
  c
    | inl x, inl y => p.c x y
    | _, _ => b
  sym := by
    rintro (x|a) (y|i) <;> first | exact p.sym x y | rfl
  good := by
    rintro (x|i) (y|j) (z|k) xy yz zx
    all_goals first | exact False.elim xy | exact False.elim yz | exact False.elim zx | skip
    · exact p.good x y z xy yz zx
    · exact False.elim (no_tri i j k xy yz zx)

/- Oriented edges avoid any order on U. The two copies on an unordered
edge agree on their interface by symmetry. -/
private abbrev Index (G : Graph U) := {e : U × U // G.adj e.1 e.2}

private def pin (k : Index G) : Fin 4 → U ⊕ Bool
  | 0 => inl k.val.1
  | 1 => inl k.val.2
  | 2 => inr false
  | _ => inr true

private theorem split4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem pin_inj (k : Index G) : Function.Injective (pin k) := by
  have ne : k.val.1 ≠ k.val.2 := fun h => G.loop _ (h ▸ k.property)
  intro a b
  rcases split4 a with rfl|rfl|rfl|rfl <;> rcases split4 b with rfl|rfl|rfl|rfl <;>
    simp [pin,ne,Ne.symm ne]

private theorem ports (k : Index G) {s : Bool} (D : Distant72 s) (a b : Fin 4) :
    D.H.adj (D.p a) (D.p b) ↔ (base G).adj (pin k a) (pin k b) := by
  have xy : (base G).adj (pin k 0) (pin k 1) := k.property
  have uv : (base G).adj (pin k 2) (pin k 3) := by change false ≠ true; decide
  rcases split4 a with rfl|rfl|rfl|rfl <;> rcases split4 b with rfl|rfl|rfl|rfl
  all_goals first
    | exact iff_of_false (D.H.loop _) ((base G).loop _)
    | exact iff_of_true D.first xy
    | exact iff_of_true D.second uv
    | exact iff_of_true (D.H.symm D.first) ((base G).symm xy)
    | exact iff_of_true (D.H.symm D.second) ((base G).symm uv)
    | exact iff_of_false (D.no_cross _ _ (by decide) (by decide)) id
    | exact iff_of_false (fun h => D.no_cross _ _ (by decide) (by decide) (D.H.symm h)) id

/-- Collapse the two signal edges to heights zero and m. The clipped
heights agree with the base even when many senders share a port. -/
private theorem liftHeight {X I : Type} {G : Graph X} {m : ℕ} (large : 4 ≤ m)
    {same : I → Bool} (S : ∀ i, Separated71 (same i) m)
    (g : Glue72 (T := Fin 4) G (fun i => (S i).V))
    (H : ∀ i, g.H i = (S i).H) (L : ∀ i, g.l i = ((S i).toDistant72 large).p)
    (h : X → ℕ) (constant : ∀ x y, G.adj x y → h x = h y)
    (ports : ∀ i (a : Fin 4), h (g.r i a) = if a.val < 2 then 0 else m) :
    ∃ level : Glue72.Space X (fun i => (S i).V) → ℕ, (∀ x, level (inl x) = h x) ∧
      (∀ x y, g.graph.adj x y → level y ≤ level x + 1) := by
  let level : Glue72.Space X (fun i => (S i).V) → ℕ
    | inl x => h x
    | inr ⟨i,v⟩ => min m ((S i).level v - 1)
  have agree (i : I) (v : (S i).V) :
      level (g.emb i v) = min m ((S i).level v - 1) := by
    rcases g.cases_emb i v with ⟨a,rfl⟩|e
    · rw [g.port,L]
      change h (g.r i a) = min m ((S i).level ((S i).path
        ⟨if a.val < 2 then a.val else m + (a.val - 1),by split <;> omega⟩) - 1)
      rw [ports,(S i).height]
      split <;> dsimp only <;> omega
    · rw [e]
  refine ⟨level,fun _ => rfl,?_⟩
  intro x y xy
  rcases g.edges xy with ⟨u,v,rfl,rfl,uv⟩|⟨i,u,v,rfl,rfl,uv⟩
  · change h v ≤ h u + 1
    rw [constant u v uv]
    exact Nat.le_succ _
  · rw [agree,agree]
    rw [H] at uv
    have := (S i).step u v uv
    omega

private theorem phase_eq : ∀ v b a : Bool,
    (v = b ↔ a = true) ↔ v = if b then a else !a := by decide

variable (c : Paint72 G) (d : ℕ)

private abbrev sender (k : Index G) :=
  separated71 (c.c k.val.1 k.val.2) (max 4 d)

private abbrev piece (k : Index G) := (sender c d k).toDistant72 (le_max_left _ _)
private abbrev Fibre (k : Index G) := (sender c d k).V

private def glue : Glue72 (T := Fin 4) (base G) (Fibre c d) where
  H k := (piece c d k).H
  l k := (piece c d k).p
  r := pin
  li k := (piece c d k).inj
  ri := pin_inj
  induced k := ports k (piece c d k)

/-- Read the relation from one sender by restricting the global signing. -/
private theorem read (t : Paint72 (glue c d).graph) (x y : U) (e : G.adj x y) :
    t.c (inl (inl x)) (inl (inl y)) =
      if t.c (inl (inr false)) (inl (inr true)) then c.c x y else !(c.c x y) := by
  let k : Index G := ⟨(x,y),e⟩
  let g := glue c d
  let p : Paint72 (g.H k) :=
    ⟨fun u v => t.c (g.emb k u) (g.emb k v),fun _ _ => t.sym _ _,
     fun _ _ _ a b f => t.good _ _ _
       ((g.part_iff k _ _).mpr a) ((g.part_iff k _ _).mpr b) ((g.part_iff k _ _).mpr f)⟩
  have h := (piece c d k).forces p
  change t.c (g.emb k (g.l k 0)) (g.emb k (g.l k 1)) =
    t.c (g.emb k (g.l k 2)) (g.emb k (g.l k 3)) ↔ c.c x y = true at h
  rw [g.port,g.port,g.port,g.port] at h
  exact (phase_eq _ _ _).mp h

/-- Account for both orientations of the two shared edges. -/
private theorem align (p : Paint72 G) (b : Bool)
    (ok : ∀ x y, G.adj x y → p.c x y = if b then c.c x y else !(c.c x y)) (k : Index G) :
    ∃ t : Paint72 ((glue c d).H k), ∀ i j,
      ((glue c d).H k).adj ((glue c d).l k i) ((glue c d).l k j) →
      t.c ((glue c d).l k i) ((glue c d).l k j) =
        (initial p b).c ((glue c d).r k i) ((glue c d).r k j) := by
  let D := piece c d k
  obtain ⟨t,xy,uv⟩ := D.extend (p.c k.val.1 k.val.2) b
    ((phase_eq _ _ _).mpr (ok _ _ k.property))
  have r : t.c (D.p 0) (D.p 1) = (initial p b).c (pin k 0) (pin k 1) := xy
  have s : t.c (D.p 2) (D.p 3) = (initial p b).c (pin k 2) (pin k 3) := uv
  refine ⟨t,?_⟩
  intro i j e
  change D.H.adj (D.p i) (D.p j) at e
  change t.c (D.p i) (D.p j) = (initial p b).c (pin k i) (pin k j)
  rcases split4 i with rfl|rfl|rfl|rfl <;> rcases split4 j with rfl|rfl|rfl|rfl
  all_goals first
    | exact False.elim (D.H.loop _ e)
    | exact r
    | exact s
    | exact (t.sym _ _).trans (r.trans ((initial p b).sym _ _))
    | exact (t.sym _ _).trans (s.trans ((initial p b).sym _ _))
    | exact False.elim (D.no_cross _ _ (by decide) (by decide) e)
    | exact False.elim (D.no_cross _ _ (by decide) (by decide) (D.H.symm e))

private theorem lift (z : U → U → Bool) (b : Bool) (sym : ∀ x y, z x y = z y x)
    (ok : ∀ x y, G.adj x y → z x y = if b then c.c x y else !(c.c x y)) :
    ∃ t : Paint72 (glue c d).graph, t.c (inl (inr false)) (inl (inr true)) = b ∧
      ∀ x y, t.c (inl (inl x)) (inl (inl y)) = z x y := by
  let p : Paint72 G := ⟨z,sym,by
    intro x y w xy yw wx
    rw [ok x y xy,ok y w yw,ok w x wx]
    cases b <;> simpa using c.good x y w xy yw wx⟩
  choose t ht using align c d p b ok
  obtain ⟨s,eq⟩ := (glue c d).paint (initial p b) t ht
  exact ⟨s,eq _ _,fun x y => eq (inl x) (inl y)⟩

private def altitude (d : ℕ) : U ⊕ Bool → ℕ
  | inl _ => 0
  | inr _ => max 4 d

private theorem levels :
    ∃ level : Glue72.Space (U ⊕ Bool) (Fibre c d) → ℕ,
      (∀ x, level (inl x) = altitude d x) ∧
      (∀ x y, (glue c d).graph.adj x y → level y ≤ level x + 1) := by
  refine liftHeight (le_max_left 4 d) (sender c d) (glue c d) (fun _ => rfl)
    (fun _ => rfl) (altitude d) ?_ ?_
  · rintro (x|a) (y|b) e <;> first | rfl | exact False.elim e
  · intro k i
    rcases split4 i with rfl|rfl|rfl|rfl <;> rfl

end PatternConstruction71

open PatternConstruction71

variable [Fintype U] [DecidableEq U]

/-- Construct the extension with one reference edge at distance at least d.
No connectivity, nonemptiness or edge hypothesis on G is needed. -/
def pattern71 (h4 : Walk.FourFreeOn G univ) (c : Paint72 G) (d : ℕ) : Pattern71 c d := by
  letI : Fintype (Index G) := Fintype.ofFinite _
  let g := glue c d
  let h := levels c d
  exact {
    V := Glue72.Space (U ⊕ Bool) (Fibre c d)
    H := g.graph
    four := g.four (base_four h4) (fun k => (piece c d k).four)
    emb := ⟨fun x => inl (inl x), Sum.inl_injective.comp Sum.inl_injective⟩
    induced := fun x y => g.base_iff (inl x) (inl y)
    ref := fun b => inl (inr b)
    edge := (g.base_iff _ _).mpr (by change false ≠ true; decide)
    level := h.choose
    step := h.choose_spec.2
    low := fun x => h.choose_spec.1 (inl x)
    high := fun b => h.choose_spec.1 (inr b)
    read := PatternConstruction71.read c d
    lift := PatternConstruction71.lift c d
  }

/-- General pattern forcing. One finite, signable, K₄-free graph contains
G as an induced subgraph. Its good signings restrict to exactly the
prescribed edge pattern and its global inverse. -/
theorem pattern_forcing (h4 : Walk.FourFreeOn G univ) (c : Paint72 G) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V) (e : U ↪ V),
      Walk.FourFreeOn H univ ∧ (∀ x y, H.adj (e x) (e y) ↔ G.adj x y) ∧ Walk.Signable H ∧
      ∀ z : U → U → Bool, (∃ t : Paint72 H, ∀ x y, t.c (e x) (e y) = z x y) ↔
        (∀ x y, z x y = z y x) ∧
        ((∀ x y, G.adj x y → z x y = c.c x y) ∨
         (∀ x y, G.adj x y → z x y = !(c.c x y))) := by
  let P := pattern71 h4 c 4
  exact ⟨P.V,P.fin,P.dec,P.H,P.emb,P.four,P.induced,P.signable,P.realises_iff⟩

end
end Price58.R6
