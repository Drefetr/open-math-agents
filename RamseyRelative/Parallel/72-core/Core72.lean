import R6Contracts
import Thin72
import Negative71
import Chain72
import Rim72
import Transport72

/-!
Ten rim pairs, shared by all three roots. Each of their h copies uses
the same ordered reference, regardless of the order of the rim pair.
-/
namespace Price58.R6
open Sum Finset Walk FiveIndex
noncomputable section

namespace Distant72

variable {s : Bool} (d : Distant72 s)

/-- A walk can gain at most one level per edge. -/
theorem distance (i j : Fin 4) (hi : i.val < 2) (hj : 2 ≤ j.val)
    (f : ℕ → d.V) (m : ℕ) (a : f 0 = d.p i) (b : f m = d.p j)
    (e : ∀ k < m, d.H.adj (f k) (f (k+1))) : 4 ≤ m := by
  have bound (k : ℕ) (hk : k ≤ m) : d.level (f k) ≤ d.level (f 0) + k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := d.step _ _ (e k hk)
      have := ih (by omega)
      omega
  have h := bound m le_rfl
  rw [a,b] at h
  have := d.gap i j hi hj
  omega

/-- In particular no point of one sender can see both signals. -/
theorem no_bridge (i j : Fin 4) (hi : i.val < 2) (hj : 2 ≤ j.val)
    (z : d.V) (xz : d.H.adj (d.p i) z) (zy : d.H.adj z (d.p j)) : False := by
  have := d.gap i j hi hj
  have := d.step _ _ xz
  have := d.step _ _ zy
  omega

theorem no_cross (i j : Fin 4) (hi : i.val < 2) (hj : 2 ≤ j.val)
    (e : d.H.adj (d.p i) (d.p j)) : False := by
  have := d.gap i j hi hj
  have := d.step _ _ e
  omega

end Distant72

namespace Common72
open Rim72

def pin (i : Fin 10) : Fin 4 → Base
  | 0 => inl (left i)
  | 1 => inl (right i)
  | 2 => inr false
  | _ => inr true

private theorem pin_inj (i : Fin 10) : Function.Injective (pin i) := by
  revert i
  unfold Function.Injective
  decide

private theorem split4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

private theorem ports (i : Fin 10) {s : Bool} (d : Distant72 s) (a b : Fin 4) :
    d.H.adj (d.p a) (d.p b) ↔ base.adj (pin i a) (pin i b) := by
  have xy : base.adj (pin i 0) (pin i 1) := ⟨i,.inl ⟨rfl,rfl⟩⟩
  have uv : base.adj (pin i 2) (pin i 3) := by change false ≠ true; decide
  rcases split4 a with rfl|rfl|rfl|rfl <;> rcases split4 b with rfl|rfl|rfl|rfl
  all_goals first
    | exact iff_of_false (d.H.loop _) (base.loop _)
    | exact iff_of_true d.first xy
    | exact iff_of_true d.second uv
    | exact iff_of_true (d.H.symm d.first) (base.symm xy)
    | exact iff_of_true (d.H.symm d.second) (base.symm uv)
    | exact iff_of_false (d.no_cross _ _ (by decide) (by decide)) id
    | exact iff_of_false (fun h => d.no_cross _ _ (by decide) (by decide) (d.H.symm h)) id

abbrev Designs := ∀ s, Distant72 s
abbrev Index (h : ℕ) := Fin 10 × Fin h

variable (D : Designs) (h : ℕ)

abbrev piece (k : Index h) := D (present false k.1)
abbrev Fibre (k : Index h) := (piece D h k).V
abbrev Old := Glue72.Space Base (Fibre D h)

def glue : Glue72 (T := Fin 4) base (Fibre D h) where
  H k := (piece D h k).H
  l k := (piece D h k).p
  r k := pin k.1
  li k := (piece D h k).inj
  ri k := pin_inj k.1
  induced k := ports k.1 (piece D h k)

def label (j : Fin 9) : Old D h := inl (inl j)
def ref (a : Bool) : Old D h := inl (inr a)

def G : Graph (Old D h ⊕ Fin 3) := adjoin (glue D h).graph (label D h)

def link (x y : Old D h) : Prop :=
  ∃ i, SamePair x y (label D h (left i)) (label D h (right i))

theorem rim_eq (a : Fin 3) (x y : Old D h) :
    rim (G D h) a x y ↔ link D h x y :=
  exact_rim _ _ (fun _ _ => (glue D h).base_iff _ _) a x y

theorem k4 : FourFreeOn (G D h) univ :=
  Rim72.four _ _ (fun _ _ => (glue D h).base_iff _ _)
    ((glue D h).four
      (fun _ _ _ _ _ _ _ _ xy xz _ yz _ _ => base_tri xy xz yz)
      (fun k => (piece D h k).four))


private def basePaint : Paint72 base :=
  ⟨colour,colour_sym,fun _ _ _ xy yz zx => False.elim (base_tri xy (base.symm zx) yz)⟩

private theorem align (k : Index h) :
    ∃ t : Paint72 ((glue D h).H k), ∀ a b,
      ((glue D h).H k).adj ((glue D h).l k a) ((glue D h).l k b) →
      t.c ((glue D h).l k a) ((glue D h).l k b) =
        basePaint.c ((glue D h).r k a) ((glue D h).r k b) := by
  let d := piece D h k
  obtain ⟨t,xy,uv⟩ := d.extend (present false k.1) true Iff.rfl
  have r : t.c (d.p 0) (d.p 1) = colour (pin k.1 0) (pin k.1 1) :=
    xy.trans (colour_rim k.1).symm
  have s : t.c (d.p 2) (d.p 3) = colour (pin k.1 2) (pin k.1 3) := uv
  refine ⟨t,?_⟩
  intro a b e
  change d.H.adj (d.p a) (d.p b) at e
  change t.c (d.p a) (d.p b) = colour (pin k.1 a) (pin k.1 b)
  rcases split4 a with rfl|rfl|rfl|rfl <;> rcases split4 b with rfl|rfl|rfl|rfl
  all_goals first
    | exact False.elim (d.H.loop _ e)
    | exact r
    | exact s
    | exact (t.sym _ _).trans (r.trans (colour_sym _ _))
    | exact (t.sym _ _).trans (s.trans (colour_sym _ _))
    | exact False.elim (d.no_cross _ _ (by decide) (by decide) e)
    | exact False.elim (d.no_cross _ _ (by decide) (by decide) (d.H.symm e))

/-- A signing of precisely the nonroots, extending the prescribed colours. -/
theorem signed : ∃ s : Signing (G D h),
    s.c (ref D h false) (ref D h true) = true ∧
    ∀ i, s.c (label D h (left i)) (label D h (right i)) = present false i := by
  choose p ok using align D h
  obtain ⟨t,eq⟩ := (glue D h).paint basePaint p ok
  exact ⟨⟨t.c,t.sym,t.good⟩,eq _ _,fun i => (eq _ _).trans (colour_rim i)⟩

private theorem first (i : Fin 10) (j : Fin h) :
    ((glue D h).copy (i,j)).adj (label D h (left i)) (label D h (right i)) := by
  let g := glue D h
  have edge := g.push (i,j) (x := g.l (i,j) 0) (y := g.l (i,j) 1) (piece D h (i,j)).first
  rw [g.port,g.port] at edge
  exact edge

private theorem second (i : Fin 10) (j : Fin h) :
    ((glue D h).copy (i,j)).adj (ref D h false) (ref D h true) := by
  let g := glue D h
  have edge := g.push (i,j) (x := g.l (i,j) 2) (y := g.l (i,j) 3) (piece D h (i,j)).second
  rw [g.port,g.port] at edge
  exact edge

theorem forced (i : Fin 10) (j : Fin h) (s : Paint72 ((glue D h).copy (i,j))) :
    s.c (label D h (left i)) (label D h (right i)) =
      s.c (ref D h false) (ref D h true) ↔ present false i = true := by
  let g := glue D h
  let k := (i,j)
  let t : Paint72 (g.H k) :=
    ⟨fun x y => s.c (g.emb k x) (g.emb k y),fun _ _ => s.sym _ _,
     fun _ _ _ a b c => s.good _ _ _ (g.push k a) (g.push k b) (g.push k c)⟩
  have e := (piece D h k).forces t
  change s.c (g.emb k (g.l k 0)) (g.emb k (g.l k 1)) =
    s.c (g.emb k (g.l k 2)) (g.emb k (g.l k 3)) ↔ _ at e
  rw [g.port,g.port,g.port,g.port] at e
  exact e


/-- A private label has no neighbours in the base outside its four ports. -/
private theorem private_contact {k : Index h} {z : Fibre D h k} {v : Base}
    (e : (G D h).oldPart.adj (inr ⟨k,z⟩) (inl v)) :
    ∃ a, v = pin k.1 a ∧ (piece D h k).H.adj z ((piece D h k).p a) := by
  let g := glue D h
  rcases g.edges e with ⟨_,_,eq,_⟩|⟨j,u,w,eq,hw,f⟩
  · contradiction
  rcases g.cases_emb j u with ⟨a,rfl⟩|r
  · rw [g.port] at eq
    contradiction
  cases eq.trans r
  obtain ⟨a,rfl,rfl⟩ := g.boundary hw.symm
  exact ⟨a,rfl,f⟩

theorem private_separation (z : Σ k, Fibre D h k) (x : Fin 9) (b : Bool)
    (e : (G D h).oldPart.adj (inr z) (label D h x)) :
    ¬ (G D h).oldPart.adj (inr z) (ref D h b) := by
  intro f
  obtain ⟨k,z⟩ := z
  obtain ⟨a,ea,ha⟩ := private_contact D h e
  obtain ⟨c,ec,hc⟩ := private_contact D h f
  have l : a.val < 2 := by
    rcases split4 a with rfl|rfl|rfl|rfl <;> first | decide | cases ea
  have r : 2 ≤ c.val := by
    rcases split4 c with rfl|rfl|rfl|rfl <;> first | decide | cases ec
  exact (piece D h k).no_bridge a c l r z ((piece D h k).H.symm ha) hc

theorem apart (k t : Index h) (ne : k ≠ t) (u v w : Old D h)
    (a : ((glue D h).copy k).adj u v) (b : ((glue D h).copy t).adj u w) :
    ∃ j, u = inl (pin k.1 j) := by
  obtain ⟨x,_,rfl,_,_⟩ := a
  obtain ⟨y,_,eq,_,_⟩ := b
  obtain ⟨j,rfl⟩ := (glue D h).overlap ne eq
  exact ⟨j,(glue D h).port k j⟩

private def family (i : Fin 10) {x y : Old D h}
    (e : SamePair x y (label D h (left i)) (label D h (right i))) :
    Senders (G D h).oldPart x y h where
  a := ref D h false
  b := ref D h true
  same := present false i
  edge := ((rim_eq D h 0 x y).mpr ⟨i,e⟩).2.2
  copy j := (glue D h).copy (i,j)
  sub j _ _ f := .inr ⟨(i,j),f⟩
  first := by
    intro j
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact first D h i j
    · exact ((glue D h).copy (i,j)).symm (first D h i j)
  second := second D h i
  separation := by
    have no (j : Fin h) (x : Fin 9) (b : Bool) :
        label D h x ≠ ref D h b ∧ ¬ ((glue D h).copy (i,j)).adj (label D h x) (ref D h b) := by
      refine ⟨(fun e => by cases e),fun f => ?_⟩
      exact ((glue D h).base_iff (inl x) (inr b)).mp (.inr ⟨(i,j),f⟩)
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rintro j _ _ (rfl|rfl) (rfl|rfl) <;> exact no j _ _
  apart := by
    intro j l ne u v w a b
    obtain ⟨t,rfl⟩ := apart D h (i,j) (i,l) (fun p => ne (congrArg Prod.snd p)) u v w a b
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases split4 t with rfl|rfl|rfl|rfl <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))
            | exact .inr (.inr (.inr rfl))
  forces := by
    intro j c sym good
    have f := forced D h i j ⟨c,sym,good⟩
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact f
    · rw [sym (label D h (right i)) (label D h (left i))]
      exact f


private theorem unique {x y : Old D h} {i j : Fin 10}
    (p : SamePair x y (label D h (left i)) (label D h (right i)))
    (q : SamePair x y (label D h (left j)) (label D h (right j))) : i = j := by
  apply separate
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases q with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [label,inl.injEq] at a b <;>
    first | exact .inl ⟨a,b⟩ | exact .inr ⟨a,b⟩ | exact .inl ⟨b,a⟩ | exact .inr ⟨b,a⟩

/-- Choose the index of the unordered pair, then use its h spanning subgraphs. -/
def signals : Signals (G D h) h (link D h) where
  copies _ _ p := family D h p.choose p.choose_spec
  label _ := label D h
  inj _ := inl_injective.comp inl_injective
  exact_rim := rim_eq D h
  covered a x y := (rim_eq D h a x y).mp
  actual x y e := ⟨0,(rim_eq D h 0 x y).mpr e⟩
  u := ref D h false
  v := ref D h true
  reference _ i p := ⟨rfl,rfl,congrArg (present false)
    (unique D h p.choose_spec (i := p.choose) (j := i) (.inl ⟨rfl,rfl⟩))⟩

/-- A stronger reference statement covering both orders. The copy on an
unordered pair is independent of that order and of the choice of root. -/
theorem reference {x y : Old D h} (i : Fin 10)
    (p : SamePair x y (label D h (left i)) (label D h (right i))) (l : link D h x y) :
    let S := (signals D h).copies x y l
    S.a = ref D h false ∧ S.b = ref D h true ∧ S.same = present false i ∧
      ∀ j, S.copy j = (glue D h).copy (i,j) := by
  have e := unique D h l.choose_spec p
  exact ⟨rfl,rfl,congrArg (present false) e,
    fun j => congrArg (fun k => (glue D h).copy (k,j)) e⟩

theorem centres (s : Signing (G D h)) (b : Bool) (x y : Old D h) (l : link D h x y) :
    ∃ Z : Finset (Old D h), h ≤ Z.card ∧ ∀ z ∈ Z,
      (G D h).oldPart.adj x z ∧ (G D h).oldPart.adj y z ∧
      ((s.side b).adj x z ↔ ¬ (s.side b).adj x y) ∧
      ((s.side b).adj y z ↔ ¬ (s.side b).adj x y) :=
  (signals D h).centres s b l

theorem triangle : ∃ x y z, (G D h).adj x y ∧ (G D h).adj x z ∧ (G D h).adj y z := by
  obtain ⟨a,b,c⟩ := (rim_eq D h 0 _ _).mpr ⟨0,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,_,_,a,b,c⟩

end Common72


/-- Orient 71's two spokes as an ordered path without changing its graph. -/
def Negative.Sender.toNegative72 {U : Type} [Fintype U] [DecidableEq U]
    {H : Graph U} {v x y : U} (s : Negative.Sender H v x y) : Negative72 where
  V := U
  H := H
  four := s.four
  p := fun | 0 => x | 1 => v | _ => y
  inj := by
    have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    intro a b eq
    rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
      first | rfl | exact False.elim (s.hubLeft eq) | exact False.elim (s.hubLeft eq.symm)
            | exact False.elim (s.hubRight eq) | exact False.elim (s.hubRight eq.symm)
            | exact False.elim (s.tips eq) | exact False.elim (s.tips eq.symm)
  first := H.symm s.leftEdge
  second := s.rightEdge
  tips := s.gap
  start := ⟨s.signable.choose,s.signable.choose_spec.1,s.signable.choose_spec.2⟩
  forces t eq := s.forces t.c t.sym t.good ((t.sym v x).trans eq)

theorem negative72_exists : Nonempty Negative72 := by
  obtain ⟨U,fin,dec,H,v,x,y,p⟩ := adjacent_negative
  exact ⟨p.toNegative72⟩

namespace Common72

/-- All three inconsistent links have the same phase on a fixed side. -/
theorem ten (D : Designs) {h : ℕ} (positive : 0 < h) : Ten (G D h) := by
  let d := signals D h
  refine ⟨full_link (Rim72.free _ _),?_⟩
  intro s b
  refine ⟨decide (s.c d.u d.v ≠ b),?_⟩
  intro a
  let f := d.five s b positive a
  exact ⟨f,rfl,f.bad,fun t => ⟨f.five t, fun x y => f.clauses_iff x y t⟩,
    fun _ _ e => f.minimal e⟩

theorem one_root (D : Designs) {h : ℕ} (positive : 0 < h) (a : Fin 3) :
    ¬ Signable (frozen (G D h) (insert (inr a) (univ \ roots (Old D h)))) :=
  one_bad (fun x _ _ => mem_univ x)
    (fun s b => ((signals D h).five s true positive b).bad) a

/-- A triangle even after removing all roots. -/
theorem old_triangle (D : Designs) {h : ℕ} (positive : 0 < h) :
    ∃ x y z, link D h x y ∧ (G D h).oldPart.adj x y ∧
      (G D h).oldPart.adj x z ∧ (G D h).oldPart.adj y z := by
  have l : link D h (label D h (left 0)) (label D h (right 0)) := ⟨0,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨s,_⟩ := signed D h
  obtain ⟨Z,sz,p⟩ := centres D h s true _ _ l
  obtain ⟨z,hz⟩ := card_pos.mp (positive.trans_le sz)
  exact ⟨_,_,z,l,((signals D h).copies _ _ l).edge,(p z hz).1,(p z hz).2.1⟩

end Common72


namespace Core72
open Contracts

/-- The abstract contract does not require distinct tips as an extra
field. Coincidence would contradict forcing in the supplied signing. -/
def ofContract (s : NegativeSender) : Negative72 where
  V := s.X
  H := s.H
  four := s.four
  p := fun | 0 => s.x | 1 => s.y | _ => s.z
  inj := by
    have ab : s.x ≠ s.y := fun e => s.H.loop _ (e ▸ s.xy)
    have bc : s.y ≠ s.z := fun e => s.H.loop _ (e ▸ s.yz)
    have ac : s.x ≠ s.z := by
      obtain ⟨c,f,g⟩ := s.start
      intro e
      apply s.forces c f g
      rw [e,f]
    have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    intro a b eq
    rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
      first | rfl | exact False.elim (ab eq) | exact False.elim (ab eq.symm)
            | exact False.elim (bc eq) | exact False.elim (bc eq.symm)
            | exact False.elim (ac eq) | exact False.elim (ac eq.symm)
  first := s.xy
  second := s.yz
  tips := s.tips
  start := ⟨s.start.choose,s.start.choose_spec.1,s.start.choose_spec.2⟩
  forces t := s.forces t.c t.sym t.good

open Common72

/-- Build on the very sender supplied. Delete bare edges only after
the copies and signing have been assembled on the common old type. -/
def kit (n : Negative72) (h : ℕ) (pos : 0 < h) : CoreKit h where
  M := Old (chain72 n) h
  Q := Thin72.trim (G (chain72 n) h)
  free := Thin72.free (Rim72.free _ _)
  four := Thin72.four (k4 _ _)
  triangle := by
    obtain ⟨x,y,z,a,b,c⟩ := Common72.triangle (chain72 n) h
    let H := G (chain72 n) h
    exact ⟨x,y,z,(Thin72.adj _ _).mpr ⟨a,_,H.symm b,H.symm c⟩,
      (Thin72.adj _ _).mpr ⟨b,_,H.symm a,c⟩,(Thin72.adj _ _).mpr ⟨c,_,a,b⟩⟩
  start := Thin72.signing (signed _ _).choose
  link := Common72.link (chain72 n) h
  signals := Thin72.signals (Common72.signals _ _) (signed _ _).choose pos

variable (n : Negative72) {h : ℕ} (pos : 0 < h)

theorem all_marked (x y : (kit n h pos).M ⊕ Fin 3) :
    (kit n h pos).Q.adj x y → Marked (kit n h pos).Q x y :=
  Thin72.marked x y

theorem no_bare (x : (kit n h pos).M ⊕ Fin 3) :
    bareCount (kit n h pos).Q univ x = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have b := (mem_filter.mp hy).2
  exact b.2 (all_marked n pos x y b.1).2

/-- Each root sees exactly the same link in the final core. -/
theorem common_rim (a : Fin 3) (x y : (kit n h pos).M) :
    rim (kit n h pos).Q a x y ↔ (kit n h pos).link x y :=
  (Thin72.rim_iff a _ _).trans (rim_eq _ _ a _ _)

/-- Both orders have the very same reference and polarity after trimming. -/
theorem reference_both (a : Fin 3) (i : Fin 10) (x y : (kit n h pos).M)
    (e : SamePair x y ((kit n h pos).signals.label a (left i))
      ((kit n h pos).signals.label a (right i))) (l : (kit n h pos).link x y) :
    let d := (kit n h pos).signals
    let S := d.copies x y l
    S.a = d.u ∧ S.b = d.v ∧ S.same = present false i := by
  obtain ⟨r,s,t,_⟩ := Common72.reference (chain72 n) h i e l
  exact ⟨r,s,t⟩

/-- A copy after pruning is the very same indexed sender, restricted to
the retained ambient edges. This statement includes the reversed order. -/
theorem copy_edges (a : Fin 3) (i : Fin 10) (x y : (kit n h pos).M)
    (e : SamePair x y ((kit n h pos).signals.label a (left i))
      ((kit n h pos).signals.label a (right i))) (l : (kit n h pos).link x y)
    (j : Fin h) (u v : (kit n h pos).M) :
    (((kit n h pos).signals.copies x y l).copy j).adj u v ↔
      ((glue (chain72 n) h).copy (i,j)).adj u v ∧ (kit n h pos).Q.oldPart.adj u v := by
  have eq := (Common72.reference (chain72 n) h i e l).2.2.2 j
  rw [← eq]
  rfl

theorem centres (s : Signing (kit n h pos).Q) (b : Bool)
    {x y : (kit n h pos).M} (l : (kit n h pos).link x y) :
    ∃ Z : Finset (kit n h pos).M, h ≤ Z.card ∧ ∀ z ∈ Z,
      (kit n h pos).Q.oldPart.adj x z ∧ (kit n h pos).Q.oldPart.adj y z ∧
      ((s.side b).adj x z ↔ ¬ (s.side b).adj x y) ∧
      ((s.side b).adj y z ↔ ¬ (s.side b).adj x y) :=
  (kit n h pos).signals.centres s b l

end Core72

theorem makeCore72 : Contracts.MakeCore :=
  fun n h pos => ⟨Core72.kit (Core72.ofContract n) h pos⟩

/-- No construction premise. The adjacent sender comes from 70 and 71. -/
def core72 (h : ℕ) (pos : 0 < h) : Contracts.CoreKit h :=
  Core72.kit (Classical.choice negative72_exists) h pos

theorem core72_exists (h : ℕ) (pos : 0 < h) : Nonempty (Contracts.CoreKit h) :=
  ⟨core72 h pos⟩


namespace Core72
open Contracts

variable {h : ℕ}

/-- The ten-clause conclusion on the actual exported graph, including
minimality for each root and one common orientation for every signing. -/
theorem ten (C : CoreKit h) (pos : 0 < h) : Ten C.Q := by
  refine ⟨full_link C.free,?_⟩
  intro s b
  refine ⟨decide (s.c C.signals.u C.signals.v ≠ b),?_⟩
  intro a
  let d := C.signals.five s b pos a
  exact ⟨d,rfl,d.bad,fun t => ⟨d.five t, fun x y => d.clauses_iff x y t⟩,
    fun _ _ e => d.minimal e⟩

theorem one_root (C : CoreKit h) (pos : 0 < h) (a : Fin 3) :
    ¬ Signable (frozen C.Q (insert (inr a) (univ \ roots C.M))) :=
  one_bad (fun x _ _ => mem_univ x)
    (fun s b => (C.signals.five s true pos b).bad) a

/-- All data on the embedded graph use the literal image of the core link. -/
theorem transport (C : CoreKit h) {V : Type} [Fintype V] {K : Graph (V ⊕ Fin 3)}
    {f : C.M ↪ V} (e : CoreEmbedding C.Q K f) :
    K.Free (roots V) ∧ FourFreeOn K univ ∧ Nonempty (Signing K) ∧
      Nonempty (Signals K h (imageLink f C.link)) :=
  ⟨e.free C.free,e.four C.four,⟨e.signing C.start⟩,⟨e.signals C.signals⟩⟩

theorem layer_embedding {C : CoreKit h} (L : LayerKit C) :
    CoreEmbedding C.Q L.G L.e :=
  ⟨L.e.injective,fun _ _ => (L.induced _ _).symm,L.only⟩

/-- Restrict through any one of the layer copies. The same f occurs in
all of them. New marks can only have endpoints in its image or at roots. -/
theorem outer_embedding {V : Type} [DecidableEq V] {D : Design V h}
    {C : CoreKit h} {L : LayerKit C} {m : ℕ} (F : OuterFrame D L m) :
    CoreEmbedding C.Q F.G F.f := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt D.large)
  obtain ⟨g,agree,_,ind⟩ := F.copies i hi
  have eq (x : C.M ⊕ Fin 3) :
      Sum.map F.f id x = Sum.map g id (Sum.map L.e id x) := by
    cases x with
    | inl x => exact congrArg inl (agree x).symm
    | inr _ => rfl
  refine ⟨F.f.injective,?_,F.only⟩
  intro x y
  rw [eq x,eq y,← ind,← L.induced]

end Core72
end
end Price58.R6
