import Partite70

/-!
An adjacent negative sender by five-label amplification followed by
successive identification of pairs of cone vertices. All stages have
the same vertex type. An identification leaves one isolated vertex.
-/

namespace Price58.R6.Negative
open Finset Sum FiveIndex

variable {V I : Type}

/-- Attach an independent set of new centres with the prescribed old neighbours. -/
private def cones (H : Graph V) (N : I → V → Prop) : Graph (V ⊕ I) where
  adj
    | inl x, inl y => H.adj x y
    | inr i, inl x | inl x, inr i => N i x
    | inr _, inr _ => False
  symm := by
    rintro (x|i) (y|j) e
    · exact H.symm e
    all_goals exact e
  loop := by
    rintro (x|i)
    · exact H.loop x
    · exact fun e => e

private def paint (c : V → V → Bool) (s : I → V → Bool) : V ⊕ I → V ⊕ I → Bool
  | inl x, inl y => c x y
  | inr i, inl x | inl x, inr i => s i x
  | inr _, inr _ => false

private def Good {X : Type} (G : Graph X) (c : X → X → Bool) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ x y z, G.adj x y → G.adj y z → G.adj z x →
    ¬ (c x y = c y z ∧ c y z = c z x)

private theorem cones_four [Fintype V] [Fintype I] {H : Graph V} {N : I → V → Prop}
    (four : Walk.FourFreeOn H univ)
    (tri : ∀ i x y z, N i x → N i y → N i z → H.adj x y → H.adj x z → ¬ H.adj y z) :
    Walk.FourFreeOn (cones H N) univ := by
  rintro (x|i) _ (y|j) _ (z|k) _ (w|l) _ xy xz xw yz yw zw
  · exact four x (mem_univ _) y (mem_univ _) z (mem_univ _) w (mem_univ _) xy xz xw yz yw zw
  · exact tri l x y z xw yw zw xy xz yz
  · exact tri k x y w xz yz zw xy xw yw
  · exact zw
  · exact tri j x z w xy yz yw xz xw zw
  · exact yw
  · exact yz
  · exact yz
  · exact tri i y z w xy xz xw yz yw zw
  all_goals first | exact xy | exact xz | exact xw

/-- The only triangles outside the old graph use a single centre.
Its row must avoid a monochromatic triple with each edge of its link. -/
private theorem paint_good {H : Graph V} {N : I → V → Prop} {c : V → V → Bool} {s : I → V → Bool}
    (ok : Good H c)
    (rows : ∀ i x y, N i x → N i y → H.adj x y → ¬ (s i x = c x y ∧ c x y = s i y)) :
    Good (cones H N) (paint c s) := by
  constructor
  · rintro (x|i) (y|j)
    · exact ok.1 x y
    all_goals rfl
  · rintro (x|i) (y|j) (z|k) xy yz zx ⟨a,b⟩
    · exact ok.2 x y z xy yz zx ⟨a,b⟩
    · exact rows k x y zx yz xy ⟨(a.trans b).symm,a⟩
    · exact rows j z x yz xy zx ⟨b,(a.trans b).symm⟩
    · exact yz
    · exact rows i y z xy zx yz ⟨a,b⟩
    all_goals first | exact xy | exact zx

private theorem row_good {H : Graph V} {N : I → V → Prop} {c : V ⊕ I → V ⊕ I → Bool}
    (ok : Good (cones H N) c) (i : I) (x y : V) (hx : N i x) (hy : N i y) (e : H.adj x y) :
    ¬ (c (inl x) (inr i) = c (inl x) (inl y) ∧ c (inl x) (inl y) = c (inl y) (inr i)) := by
  rintro ⟨a,b⟩
  exact ok.2 (inr i) (inl x) (inl y) hx e hy ⟨(ok.1 _ _).trans a,b⟩

/-- The two pentagons meet at 0. -/
private def rim9 (i j : Fin 9) : Prop :=
  ∃ k : Fin 10, (i = left k ∧ j = right k) ∨ (i = right k ∧ j = left k)

private instance (i j : Fin 9) : Decidable (rim9 i j) := by unfold rim9; infer_instance

private theorem edge9 (k : Fin 10) : rim9 (left k) (right k) := ⟨k,.inl ⟨rfl,rfl⟩⟩

private theorem sym9 {i j : Fin 9} (h : rim9 i j) : rim9 j i := by
  obtain ⟨k,⟨a,b⟩|⟨a,b⟩⟩ := h
  · exact ⟨k,.inr ⟨b,a⟩⟩
  · exact ⟨k,.inl ⟨b,a⟩⟩

set_option maxHeartbeats 1500000 in
private theorem tri9 : ∀ i j k, rim9 i j → rim9 i k → ¬ rim9 j k := by decide

private def half (b : Bool) (i : Fin 9) : Prop :=
  if b then i = 0 ∨ 5 ≤ i.val else i.val ≤ 4

private instance (b : Bool) (i : Fin 9) : Decidable (half b i) := by
  unfold half
  split <;> infer_instance

private theorem common : ∀ i, half false i → half true i → i = 0 := by decide

private theorem inside : ∀ i j, rim9 i j →
    (half false i ∧ half false j) ∨ (half true i ∧ half true j) := by decide

private def last9 (b : Bool) : Fin 9 := if b then 8 else 4

/-- On each cycle put the same sign at the hub and the other end of the
closing edge. Alternate on the path between them. -/
private def zig (t : Bool) (i : Fin 9) : Bool :=
  if i.val % 2 = 0 then t else !t

private theorem alternate : ∀ b t i j, half b i → half b j → rim9 i j →
    zig t i = zig t j →
    zig t i = t ∧ ((i = 0 ∧ j = last9 b) ∨ (j = 0 ∧ i = last9 b)) := by decide

private def Figure (H : Graph V) (f : Fin 9 → V) : Prop :=
  Function.Injective f ∧ ∀ i j, H.adj (f i) (f j) ↔ rim9 i j

private abbrev Fig (H : Graph V) := {f : Fin 9 → V // Figure H f}

private def Row (f : Fin 9 → V) (c : V → V → Bool) (A : Fin 9 → Prop)
    (s : Fin 9 → Bool) : Prop :=
  ∀ i j, A i → A j → rim9 i j → ¬ (s i = c (f i) (f j) ∧ c (f i) (f j) = s j)

private theorem split_row (f : Fin 9 → V) {c : V → V → Bool}
    (sym : ∀ x y, c x y = c y x) (b : Bool) :
    ∃ s, Row f c (half b) s := by
  let t := !(c (f 0) (f (last9 b)))
  refine ⟨zig t,?_⟩
  rintro i j hi hj e ⟨a,d⟩
  obtain ⟨eq,p⟩ := alternate b t i j hi hj e (a.trans d)
  have bad : t ≠ c (f 0) (f (last9 b)) := by
    unfold t
    cases c (f 0) (f (last9 b)) <;> decide
  apply bad
  rw [← eq,a]
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact sym _ _

/-- A row descends exactly where needed. Every induced edge lies
in a single half by 'inside', so no new triangle straddles the halves. -/
private theorem join_row {f : Fin 9 → V} {c : V → V → Bool} {s : Bool → Fin 9 → Bool}
    (rows : ∀ b, Row f c (half b) (s b)) (hub : s false 0 = s true 0) :
    ∃ t, Row f c (fun _ => True) t := by
  let t (i : Fin 9) := if half false i then s false i else s true i
  have agree (b : Bool) (i : Fin 9) (hi : half b i) : t i = s b i := by
    cases b
    · exact if_pos hi
    · by_cases h : half false i
      · rw [show i = 0 from common i h hi]
        exact hub
      · exact if_neg h
  refine ⟨t,?_⟩
  intro i j _ _ e
  rcases inside i j e with ⟨a,d⟩|⟨a,d⟩
  · rw [agree _ _ a,agree _ _ d]
    exact rows false i j a d e
  · rw [agree _ _ a,agree _ _ d]
    exact rows true i j a d e

private def layout (i : Fin 9) : Fin 5 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4
  | 5 => 2 | 6 => 1 | 7 => 4 | _ => 3

private def distinct (a b c e : Fin 5) : Prop :=
  0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c ∧ 0 ≠ e ∧ a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e

/-- In a good palette no three spokes at one vertex can agree. -/
private theorem no_fan : ∀ x y z u v w : Bool,
    (x = y → x ≠ u) → (x = z → x ≠ v) → (y = z → y ≠ w) →
    (u = v → u ≠ w) → x = y → x ≠ z := by decide

set_option synthInstance.maxSize 256 in
/-- The edges across the two pairs of neighbours form complementary matchings. -/
private theorem matchings : ∀ u v ac ae bc be : Bool,
    true ≠ u → false ≠ v →
    (u = ac → u ≠ bc) → (u = ae → u ≠ be) →
    (ac = ae → ac ≠ v) → (bc = be → bc ≠ v) →
    u = false ∧ v = true ∧
    ((ac = true ∧ ae = false ∧ bc = false ∧ be = true) ∨
     (ae = true ∧ ac = false ∧ be = false ∧ bc = true)) := by decide

private theorem select (d : Fin 5 → Fin 5 → Bool) (sym : ∀ a b, d a b = d b a)
    (good : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → d a b = d a c → d a b ≠ d b c) :
    ∃ p : Fin 5 → Fin 5, Function.Injective p ∧
      ∀ i : Fin 10, d (p (layout (left i))) (p (layout (right i))) = present false i := by
  let goal := ∃ p : Fin 5 → Fin 5, Function.Injective p ∧
    ∀ i : Fin 10, d (p (layout (left i))) (p (layout (right i))) = present false i
  have cycle (a b c e : Fin 5) (hd : distinct a b c e)
      (ha : d 0 a = true) (hb : d 0 b = true) (hc : d 0 c = false) (he : d 0 e = false)
      (ab : d a b = false) (ce : d c e = true)
      (ac : d a c = true) (ae : d a e = false) (bc : d b c = false) (be : d b e = true) :
      goal := by
    let p : Fin 5 → Fin 5 := Fin.cases 0 (Fin.cases a (Fin.cases c (Fin.cases e (fun _ => b))))
    refine ⟨p, ?_, ?_⟩
    · unfold distinct at hd
      simp only [Function.Injective, p, Fin.forall_fin_succ, Fin.forall_fin_zero,
        Fin.cases_zero, Fin.cases_succ]
      grind
    · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
      exact ⟨ha, ae, (sym e c).trans ce, (sym c b).trans bc, (sym b 0).trans hb,
        hc, (sym c a).trans ac, ab, be, (sym e 0).trans he, trivial⟩
  have pairs (a b c e : Fin 5) (hd : distinct a b c e)
      (ha : d 0 a = true) (hb : d 0 b = true) (hc : d 0 c = false) (he : d 0 e = false) :
      goal := by
    obtain ⟨ua,ub,uc,ue,ab,ac,ae,bc,be,ce⟩ := hd
    have x := good 0 a b ua ub ab
    have y := good 0 c e uc ue ce
    rw [ha,hb] at x
    rw [hc,he] at y
    obtain ⟨f,t,h⟩ := matchings _ _ _ _ _ _ (x rfl) (y rfl)
      (good a b c ab ac bc) (good a b e ab ae be)
      (good a c e ac ae ce) (good b c e bc be ce)
    rcases h with ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩
    · exact cycle a b c e ⟨ua,ub,uc,ue,ab,ac,ae,bc,be,ce⟩ ha hb hc he f t i j k l
    · exact cycle a b e c ⟨ua,ub,ue,uc,ab,ae,ac,be,bc,ce.symm⟩
        ha hb he hc f ((sym e c).trans t) i j k l
  have two (a b c e : Fin 5) (hd : distinct a b c e) (same : d 0 a = d 0 b) : goal := by
    obtain ⟨ua,ub,uc,ue,ab,ac,ae,bc,be,ce⟩ := hd
    have nc := no_fan _ _ _ _ _ _ (good 0 a b ua ub ab) (good 0 a c ua uc ac)
      (good 0 b c ub uc bc) (good a b c ab ac bc) same
    have ne := no_fan _ _ _ _ _ _ (good 0 a b ua ub ab) (good 0 a e ua ue ae)
      (good 0 b e ub ue be) (good a b e ab ae be) same
    cases sign : d 0 a
    · apply pairs c e a b ⟨uc,ue,ua,ub,ce,ac.symm,bc.symm,ae.symm,be.symm,ab⟩ <;>
        simp_all only [Bool.false_eq, Bool.not_eq_false, ne_eq]
    · apply pairs a b c e ⟨ua,ub,uc,ue,ab,ac,ae,bc,be,ce⟩ <;>
        simp_all only [Bool.true_eq, Bool.not_eq_true, ne_eq]
  have h : ∀ x y z : Bool, x = y ∨ x = z ∨ y = z := by decide
  rcases h (d 0 1) (d 0 2) (d 0 3) with h12 | h13 | h23
  · exact two 1 2 3 4 (by unfold distinct; decide) h12
  · exact two 1 3 2 4 (by unfold distinct; decide) h13
  · exact two 2 3 1 4 (by unfold distinct; decide) h23

/-- One triangle for each ordered triple of distinct labels and one
figure for each permutation. Redundant map indices give isolated
vertices or subgraphs, since equal-label edges are suppressed. -/
private abbrev Seed :=
  ((Fin 3 → Fin 5) × Fin 3) ⊕ ((Fin 5 → Fin 5) × Fin 9)

private def label : Seed → Fin 5
  | inl (t,i) => t i
  | inr (p,i) => p (layout i)

private def within : Seed → Seed → Prop
  | inl (t,i), inl (s,j) => t = s ∧ i ≠ j
  | inr (p,i), inr (q,j) => p = q ∧ rim9 i j
  | _, _ => False

private def seed : Graph Seed where
  adj x y := within x y ∧ label x ≠ label y
  symm := by
    rintro (⟨t,i⟩|⟨t,i⟩) (⟨s,j⟩|⟨s,j⟩) ⟨e,n⟩
    · exact ⟨⟨e.1.symm,e.2.symm⟩,n.symm⟩
    · exact False.elim e
    · exact False.elim e
    · exact ⟨⟨e.1.symm,sym9 e.2⟩,n.symm⟩
  loop := fun _ e => e.2 rfl

private theorem seed_four : Walk.FourFreeOn seed univ := by
  have small : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k = l := by
    decide
  rintro (⟨t,i⟩|⟨t,i⟩) _ (⟨u,j⟩|⟨u,j⟩) _ (⟨v,k⟩|⟨v,k⟩) _ (⟨w,l⟩|⟨w,l⟩) _
    ⟨a,_⟩ ⟨b,_⟩ ⟨c,_⟩ ⟨d,_⟩ ⟨e,_⟩ ⟨f,_⟩
  all_goals first | exact a | exact b | exact c | skip
  · exact f.2 (small i j k l a.2 b.2 c.2 d.2 e.2)
  · exact tri9 i j k a.2 b.2 d.2

private theorem seed_figure (p : Fin 5 → Fin 5) (hp : Function.Injective p) :
    Figure seed (fun i => inr (p,i)) := by
  have proper : ∀ i j, rim9 i j → layout i ≠ layout j := by decide
  exact ⟨fun _ _ eq => congrArg Prod.snd (Sum.inr.inj eq),
    fun i j => ⟨fun h => h.1.2,fun e => ⟨⟨rfl,e⟩,fun eq => proper i j e (hp eq)⟩⟩⟩

/-- Apply the same palette to the triangular components and the figures. -/
private theorem find_figure {H : Graph V} {c : V → V → Bool} (ok : Good H c)
    (e : Seed → V) (inj : Function.Injective e)
    (ind : ∀ x y, H.adj (e x) (e y) ↔ seed.adj x y)
    (d : Fin 5 → Fin 5 → Bool) (sym : ∀ a b, d a b = d b a)
    (mono : ∀ x y, seed.adj x y → c (e x) (e y) = d (label x) (label y)) :
    ∃ f : Fig H, ∀ i, c (f.val (left i)) (f.val (right i)) = present false i := by
  have proper (a b z : Fin 5) (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
      (same : d a b = d a z) (bad : d a b = d b z) : False := by
    let t : Fin 3 → Fin 5 := Fin.cases a (Fin.cases b (fun _ => z))
    let x (i : Fin 3) : Seed := inl (t,i)
    have h : seed.adj (x 0) (x 1) := ⟨⟨rfl,by decide⟩,ab⟩
    have j : seed.adj (x 1) (x 2) := ⟨⟨rfl,by decide⟩,bz⟩
    have k : seed.adj (x 2) (x 0) := ⟨⟨rfl,by decide⟩,az.symm⟩
    apply ok.2 _ _ _ ((ind _ _).mpr h) ((ind _ _).mpr j) ((ind _ _).mpr k)
    rw [mono _ _ h,mono _ _ j,mono _ _ k]
    exact ⟨bad,bad.symm.trans (same.trans (sym a z))⟩
  obtain ⟨p,hp,word⟩ := select d sym proper
  have fp := seed_figure p hp
  refine ⟨⟨fun i => e (inr (p,i)),inj.comp fp.1,
    fun i j => (ind _ _).trans (fp.2 i j)⟩,?_⟩
  intro i
  exact (mono _ _ ((fp.2 _ _).mpr (edge9 i))).trans (word i)

private def cycle5 (x y : Fin 5) : Bool :=
  decide ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)

private theorem pullback {H : Graph V} (g : V → Fin 5)
    (proper : ∀ x y, H.adj x y → g x ≠ g y) : Walk.Signable H := by
  have sym : ∀ a b, cycle5 a b = cycle5 b a := by decide
  have good : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
      ¬ (cycle5 a b = cycle5 b c ∧ cycle5 b c = cycle5 c a) := by decide
  exact ⟨fun x y => cycle5 (g x) (g y),fun _ _ => sym _ _,
    fun _ _ _ a b c => good _ _ _ (proper _ _ a) (proper _ _ b) (proper _ _ c)⟩

variable {H : Graph V}

/-- Every induced figure in the amplified graph has its own two centres.
A member of S has been merged into the false centre. -/
private def mask (S : Finset (Fig H)) (f : Fig H) (b : Bool) (i : Fin 9) : Prop :=
  (f ∈ S ∧ b = false) ∨ (f ∉ S ∧ half b i)

private def hood (S : Finset (Fig H)) (p : Fig H × Bool) (x : V) : Prop :=
  ∃ i, mask S p.1 p.2 i ∧ p.1.val i = x

private abbrev stage (S : Finset (Fig H)) := cones H (hood S)

private theorem stage_four [Fintype V] [Fintype (Fig H)] (four : Walk.FourFreeOn H univ)
    (S : Finset (Fig H)) : Walk.FourFreeOn (stage S) univ := by
  apply cones_four four
  rintro ⟨f,b⟩ _ _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ ⟨k,_,rfl⟩ xy xz yz
  exact tri9 i j k ((f.property.2 i j).mp xy) ((f.property.2 i k).mp xz)
    ((f.property.2 j k).mp yz)

/-- Each chosen row can be extended outside the nine vertices arbitrarily.
Its values on those vertices are preserved by injectivity. -/
private theorem assemble (S : Finset (Fig H)) {c : V → V → Bool} (ok : Good H c)
    (rows : ∀ f b, ∃ s, Row f.val c (mask S f b) s) : Walk.Signable (stage S) := by
  choose s hs using rows
  let t (p : Fig H × Bool) := Function.extend p.1.val (s p.1 p.2) (fun _ => false)
  refine ⟨paint c t,paint_good ok ?_⟩
  rintro ⟨f,b⟩ _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ e
  dsimp only [t]
  rw [f.property.1.extend_apply,f.property.1.extend_apply]
  exact hs f b i j hi hj ((f.property.2 i j).mp e)

private theorem start (ok : Walk.Signable H) : Walk.Signable (stage (∅ : Finset (Fig H))) := by
  obtain ⟨c,sym,good⟩ := ok
  apply assemble _ (c := c) ⟨sym,good⟩
  intro f b
  obtain ⟨s,hs⟩ := split_row f.val sym b
  exact ⟨s,fun i j hi hj => hs i j (by simpa [mask] using hi) (by simpa [mask] using hj)⟩

private def base (c : V ⊕ I → V ⊕ I → Bool) (x y : V) := c (inl x) (inl y)

private theorem restrict {S : Finset (Fig H)} {c} (ok : Good (stage S) c) :
    Good H (base c) :=
  ⟨fun _ _ => ok.1 _ _,fun x y z => ok.2 (inl x) (inl y) (inl z)⟩

private def spokes (c : V ⊕ (Fig H × Bool) → V ⊕ (Fig H × Bool) → Bool)
    (f : Fig H) (b : Bool) (i : Fin 9) := c (inl (f.val i)) (inr (f,b))

private theorem read_row {S : Finset (Fig H)} {c} (ok : Good (stage S) c)
    (f : Fig H) (b : Bool) :
    Row f.val (base c) (mask S f b) (spokes c f b) :=
  fun i j hi hj e => row_good ok (f,b) _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ((f.property.2 i j).mpr e)

/-- A signing with equal hub spokes survives the identification. This
reuses the old-edge colours and all other rows on their own links. -/
private theorem descend [DecidableEq V] {S : Finset (Fig H)} {c}
    (ok : Good (stage S) c) (f : Fig H) (fresh : f ∉ S)
    (eq : spokes c f false 0 = spokes c f true 0) :
    Walk.Signable (stage (insert f S)) := by
  have split (b : Bool) : Row f.val (base c) (half b) (spokes c f b) :=
    fun i j a d => read_row ok f b i j (.inr ⟨fresh,a⟩) (.inr ⟨fresh,d⟩)
  obtain ⟨t,ht⟩ := join_row split eq
  apply assemble _ (restrict ok)
  intro g b
  by_cases gf : g = f
  · subst g
    exact ⟨t,fun i j _ _ => ht i j trivial trivial⟩
  · refine ⟨spokes c g b,?_⟩
    simpa only [Row,mask,mem_insert,gf,false_or] using read_row ok g b

/-- Use the true edges on the nine indices as the selected side.
The signed alternating link is exactly the DoubleFive of 58. -/
private theorem blocked (f : Fin 9 → V) {c : V → V → Bool}
    (sym : ∀ x y, c x y = c y x)
    (word : ∀ i, c (f (left i)) (f (right i)) = present false i)
    (s : Fin 9 → Bool) (r : Row f c (fun _ => True) s) : False := by
  let K : Graph (Fin 9) :=
    { adj := fun i j => rim9 i j ∧ c (f i) (f j) = true
      symm := fun h => ⟨sym9 h.1,(sym _ _).trans h.2⟩
      loop := fun i h => tri9 i i i h.1 h.1 h.1 }
  let d : DoubleFive K rim9 :=
    { label := id
      inj := Function.injective_id
      flip := false
      exact_rim := fun _ _ => Iff.rfl
      status := fun i => ⟨fun h => (word i).symm.trans h.2,
        fun h => ⟨edge9 i,(word i).trans h⟩⟩ }
  apply d.bad
  refine ⟨fun i => s i = true,?_⟩
  intro i j ij
  have h := r i j trivial trivial ij
  change ((rim9 i j ∧ c (f i) (f j) = true) → ¬ (s i = true ∧ s j = true)) ∧
    (¬ (rim9 i j ∧ c (f i) (f j) = true) → s i = true ∨ s j = true)
  simp only [ij,true_and]
  revert h
  cases s i <;> cases s j <;> cases c (f i) (f j) <;> simp

private theorem finish [Fintype (Fig H)]
    (force : ∀ c, Good H c → ∃ f : Fig H,
      ∀ i, c (f.val (left i)) (f.val (right i)) = present false i) :
    ¬ Walk.Signable (stage (univ : Finset (Fig H))) := by
  rintro ⟨c,h⟩
  have ok : Good (stage (univ : Finset (Fig H))) c := h
  obtain ⟨f,word⟩ := force _ (restrict ok)
  exact blocked f.val (restrict ok).1 word (spokes c f false)
    (fun i j _ _ => read_row ok f false i j (.inl ⟨mem_univ _,rfl⟩) (.inl ⟨mem_univ _,rfl⟩))

/-- The nonadjacent tips have exactly one common neighbour.
The signal edges are vx and vy. -/
structure Sender {U : Type} [Fintype U] (G : Graph U) (v x y : U) : Prop where
  four : Walk.FourFreeOn G univ
  hubLeft : v ≠ x
  hubRight : v ≠ y
  tips : x ≠ y
  leftEdge : G.adj v x
  rightEdge : G.adj v y
  gap : ¬ G.adj x y
  onlyHub : ∀ z, G.adj x z → G.adj y z → z = v
  signable : Walk.Signable G
  forces : ∀ c : U → U → Bool, (∀ a b, c a b = c b a) →
    (∀ a b d, G.adj a b → G.adj b d → G.adj d a →
      ¬ (c a b = c b d ∧ c b d = c d a)) → c v x ≠ c v y

/-- Realise either ordered choice of opposite signs on this very graph. -/
theorem Sender.extend {U : Type} [Fintype U] {G : Graph U} {v x y : U}
    (h : Sender G v x y) (p q : Bool) (opp : p ≠ q) :
    ∃ c : U → U → Bool, (∀ a b, c a b = c b a) ∧
      (∀ a b d, G.adj a b → G.adj b d → G.adj d a →
        ¬ (c a b = c b d ∧ c b d = c d a)) ∧ c v x = p ∧ c v y = q := by
  obtain ⟨c,sym,good⟩ := h.signable
  have hy := Bool.eq_not_of_ne (h.forces c sym good).symm
  have hq := Bool.eq_not_of_ne opp.symm
  by_cases a : c v x = p
  · exact ⟨c,sym,good,a,by rw [hy,a,hq]⟩
  · refine ⟨fun i j => !(c i j),fun i j => congrArg Bool.not (sym i j),?_,?_,?_⟩
    · rintro i j k ij jk ki ⟨u,w⟩
      exact good i j k ij jk ki ⟨Bool.not_inj u,Bool.not_inj w⟩
    · exact (Bool.eq_not_of_ne (Ne.symm a)).symm
    · dsimp only
      rw [hy,Bool.not_not,Bool.eq_not_of_ne a,hq]

/-- Induct along a finite sequence of insertions. No monotonicity
assumption on signability is needed for a first failed insertion. -/
private theorem boundary {J : Type} [DecidableEq J] (P : Finset J → Prop)
    (startP : P ∅) (T : Finset J) (endP : ¬ P T) :
    ∃ S f, f ∉ S ∧ P S ∧ ¬ P (insert f S) := by
  induction T using Finset.induction_on with
  | empty => exact False.elim (endP startP)
  | @insert f S fresh ih =>
    by_cases ok : P S
    · exact ⟨S,f,fresh,ok,endP⟩
    · exact ih ok

private theorem extract [Fintype V] [DecidableEq V] [Fintype (Fig H)]
    (four : Walk.FourFreeOn H univ) (ok : Walk.Signable H)
    (force : ∀ c, Good H c → ∃ f : Fig H,
      ∀ i, c (f.val (left i)) (f.val (right i)) = present false i) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : Graph U) (v x y : U),
      Sender G v x y := by
  obtain ⟨S,f,fresh,yes,no⟩ := boundary (fun T => Walk.Signable (stage T))
    (start ok) univ (finish force)
  have touch (b : Bool) : hood S (f,b) (f.val 0) :=
    ⟨0,.inr ⟨fresh,by change half b 0; cases b <;> decide⟩,rfl⟩
  refine ⟨V ⊕ (Fig H × Bool),inferInstance,inferInstance,stage S,
    inl (f.val 0),inr (f,false),inr (f,true),stage_four four S,
    by simp,by simp,by simp,touch false,touch true,fun e => e,?_,yes,?_⟩
  · rintro (z|u) a d
    · obtain ⟨i,hi,rfl⟩ := a
      obtain ⟨j,hj,eq⟩ := d
      have ji : j = i := f.property.1 eq
      subst j
      have a0 : half false i := hi.elim (fun h => False.elim (fresh h.1)) And.right
      have a1 : half true i := hj.elim (fun h => False.elim (fresh h.1)) And.right
      rw [common i a0 a1]
    · exact False.elim a
  · intro c sym good eq
    exact no (descend ⟨sym,good⟩ f fresh eq)

/-- The precise input used from Partite70. The palette is shared by
all components of a single induced copy. -/
def FibreAmplification : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (G : Graph X) (f : X → Fin 5),
    Walk.FourFreeOn G univ → (∀ x y, G.adj x y → f x ≠ f y) →
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (K : Graph Y) (g : Y → Fin 5),
      Walk.FourFreeOn K univ ∧ (∀ x y, K.adj x y → g x ≠ g y) ∧
      ∀ c : Y → Y → Bool, (∀ x y, c x y = c y x) →
        ∃ e : X → Y, Function.Injective e ∧ (∀ x, g (e x) = f x) ∧
          (∀ x y, K.adj (e x) (e y) ↔ G.adj x y) ∧
          ∃ d : Fin 5 → Fin 5 → Bool, (∀ a b, d a b = d b a) ∧
            ∀ x y, G.adj x y → c (e x) (e y) = d (f x) (f y)

theorem of_amplification (amp : FibreAmplification) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : Graph U) (v x y : U),
      Sender G v x y := by
  classical
  obtain ⟨Y,fin,dec,K,g,four,proper,mono⟩ :=
    amp seed label seed_four (fun _ _ h => h.2)
  let _ : Fintype (Fig K) := Fintype.ofFinite _
  apply extract four (pullback g proper)
  intro c ok
  obtain ⟨e,inj,_,ind,d,sym,eq⟩ := mono c ok.1
  exact find_figure ok e inj ind d sym eq

end Price58.R6.Negative

namespace Price58.R6

/-- An unconditional finite adjacent negative sender. -/
theorem adjacent_negative :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : Graph U) (v x y : U),
      Negative.Sender G v x y :=
  Negative.of_amplification amplify

end Price58.R6
