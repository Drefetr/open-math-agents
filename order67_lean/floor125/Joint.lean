import order67_lean.exterior41.Exterior41

/-! Joint loss for R14 and R15. The start and the failed prescription
are fixed before choosing a subset of forced omissions. -/

namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {S U : Set67} {x v y : V}

def Strong (Q : Host) (A : Set67) : Prop :=
  8 ≤ count A ∧ ¬ WitnessCore.Split Q A

theorem Strong.mono (s : Strong Q S) (le : ∀ z, S z → U z) : Strong Q U := by
  refine ⟨Nat.le_trans s.1 (count_mono le),?_⟩
  rintro ⟨b,h⟩
  exact s.2 ⟨b,fun i j k l a c e r d f => h (le i a) (le j c) e r (le k d) (le l f)⟩

/-- One induced failure, after minimising outside the prescription.
The degree, cut and budget tests all apply to this same set. -/
structure Remainder (Q : Host) (x v : V) (S : Set67) : Prop where
  keepX : ∀ z, prescribed Q x v z → S z
  dropV : ¬ S v
  bad : ¬ Blue (cut Q S) (prescribed Q x v)
  size : 65 ≤ edges (cut Q S)
  strong : ∀ z, S z → ¬ prescribed Q x v z →
    Strong Q (fun t => Q.adj z t ∧ S t)

theorem remainder_exists (h4 : K4Free Q) (m : Minimal Q)
    (sizes : ∀ i j, Q.adj i j → count (prescribed Q i j) ≤ 9)
    (floor : Failure65 Q) (xv : Q.adj x v) : ∃ S, Remainder Q x v S := by
  let X := prescribed Q x v
  let P := fun A : Set67 => (∀ z, X z → A z) ∧ ¬ A v ∧ ¬ Blue (cut Q A) X
  have init : P (fun z => z ≠ v) :=
    ⟨fun z h e => Q.loopless v (e ▸ h.1),fun h => h rfl,failed h4 m xv⟩
  obtain ⟨S,⟨incl,drop,bad⟩,least⟩ := minimise count P _ init
  have sub : Sub (cut Q S) (minus Q v) := fun _ _ h =>
    ⟨h.1,fun eq => drop (eq ▸ h.2.1),fun eq => drop (eq ▸ h.2.2)⟩
  have tf : NoTriangle (cut Q S) X :=
    fun i j k a b c t => h4 v i j k a.1 b.1 c.1 (t.mono (cut_sub ..))
  have budget := floor _ X (cut_sub ..) (h4.mono (cut_sub ..))
    ((unrestricted m xv).mono sub) tf (sizes x v xv) bad
  rw [twice_edges] at budget
  refine ⟨S,incl,drop,bad,by omega,?_⟩
  intro z sz nz
  let A := fun t => Q.adj z t ∧ S t
  have ns : ¬ WitnessCore.Split Q A := by
    rintro ⟨b,one⟩
    let T := fun t => S t ∧ t ≠ z
    have mem : ∀ t, X t → T t := fun t h => ⟨incl t h,fun e => nz (e ▸ h)⟩
    have ok : Blue (cut Q T) X := by
      apply Classical.byContradiction
      intro no
      exact least T ⟨mem,fun a => drop a.1,no⟩
        (count_lt (fun _ h => h.1) sz (fun h => h.2 rfl))
    obtain ⟨c,hc,blue⟩ := ok
    have subT : Sub (WitnessCore.withoutVertex (cut Q S) z) (cut Q T) :=
      fun _ _ e => ⟨e.1.1,⟨e.1.2.1,e.2.1⟩,e.1.2.2,e.2.2⟩
    have split : WitnessCore.Split (cut Q S) ((cut Q S).adj z) := by
      refine ⟨b,?_⟩
      intro i j k l a d ij p e f kl q
      exact one ⟨a.1,a.2.2⟩ ⟨d.1,d.2.2⟩ ij.1 p ⟨e.1,e.2.2⟩ ⟨f.1,f.2.2⟩ kl.1 q
    have col : Good (WitnessCore.withoutVertex (cut Q S) z) c :=
      ⟨hc.1,fun i j k a b d => hc.2 i j k (subT a) (subT b) (subT d)⟩
    obtain ⟨g,hg,old⟩ := WitnessCore.restore_vertex col split
    apply bad
    refine ⟨g,hg,?_⟩
    intro i j hi hj ij
    have keep : (WitnessCore.withoutVertex (cut Q S) z).adj i j :=
      ⟨ij,(mem i hi).2,(mem j hj).2⟩
    exact (old i j keep).trans (blue i j hi hj (subT keep))
  refine ⟨?_,ns⟩
  have tri : WitnessCore.TriangleFreeOn Q A :=
    fun i j k a b c => h4 z i j k a.1 b.1 c.1
  exact Nat.le_of_not_gt (fun small => ns (WitnessCore.split_of_le_seven tri (Nat.le_of_lt_succ small)))

/-- The first pass only propagates losses at eights and nines.
After the centre has gone, one further neighbour is missing, at all weights. -/
def Closed (Q : Host) (x : V) (after : Bool) (Z : Set67) : Prop :=
  ∀ y, Q.adj x y → (after = true ∨ degree Q y ≤ 9) →
    degree Q y < 8 + count (fun z => Q.adj y z ∧ Z z) + (if after then 1 else 0) →
    Z y

/-- Least closure within the link, characterised by its universal property. -/
def losses (Q : Host) (x : V) (after : Bool) (seed : Set67) : Set67 :=
  fun y => Q.adj x y ∧ ∀ Z : Set67, Closed Q x after Z →
    (∀ z, Q.adj x z → seed z → Z z) → Z y

theorem losses_closed (Q : Host) (x : V) (after : Bool) (seed : Set67) :
    Closed Q x after (losses Q x after seed) := by
  intro y xy flag low
  refine ⟨xy,?_⟩
  intro Z cl ini
  apply cl y xy flag
  have le := count_mono (S := fun z => Q.adj y z ∧ losses Q x after seed z)
    (T := fun z => Q.adj y z ∧ Z z) (fun _ h => ⟨h.1,h.2.2 Z cl ini⟩)
  omega

theorem Remainder.closed (r : Remainder Q x v S) (after : Bool)
    (gone : after = true → ¬ S x) :
    Closed Q x after (fun z => Q.adj x z ∧ ¬ S z) := by
  intro y xy _ low
  refine ⟨xy,?_⟩
  intro sy
  have deg := (r.strong y sy (fun h => h.2.2 xy)).1
  let A := fun t => Q.adj y t ∧ S t
  let B := fun t => Q.adj y t ∧ Q.adj x t ∧ ¬ S t
  let C := fun t => A t ∨ B t
  have le := count_disjoint_le (U := C) (S := A) (T := B)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ a b => b.2.2 a.2)
  have sub : ∀ z, C z → Q.adj y z := fun _ h => h.elim And.left And.left
  change 8 ≤ count A at deg
  change degree Q y < 8 + count B + _ at low
  unfold degree at low
  cases after with
  | false =>
    have := count_mono sub
    simp only [Bool.false_eq_true, if_false] at low
    omega
  | true =>
    have := count_lt sub (Q.symm xy) (fun h =>
      h.elim (fun a => gone rfl a.2) (fun b => Q.loopless x b.2.1))
    simp only [if_true] at low
    omega

def Start (Q : Host) (x v : V) : Prop :=
  Q.adj x v ∧ ¬ Strong Q (fun z => Q.adj x z ∧ ¬ losses Q x false (· = v) z)

theorem Remainder.centre_out (r : Remainder Q x v S) (start : Start Q x v) : ¬ S x := by
  intro sx
  apply start.2
  apply (r.strong x sx (fun h => h.2.1 rfl)).mono
  intro z h
  refine ⟨h.1,?_⟩
  intro l
  exact (l.2 _ (r.closed false (by simp))
    (fun _ xt e => ⟨xt,fun st => r.dropV (e ▸ st)⟩)).2 h.2

def gone (Q : Host) (x v : V) := losses Q x true (· = v)

theorem Remainder.link_out (r : Remainder Q x v S) (start : Start Q x v)
    {z : V} (lost : gone Q x v z) : ¬ S z :=
  (lost.2 _ (r.closed true (fun _ => r.centre_out start))
    (fun _ xt e => ⟨xt,fun st => r.dropV (e ▸ st)⟩)).2

private theorem mass_cut (Q : Host) (D : Set67) :
    mass Q D D = 2 * edges (cut Q D) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro t
  by_cases ht : D t
  · simp [keep,ht,inside_degree ht]
  · have off : degree (cut Q D) t = 0 := count_empty (fun _ h => ht h.2.1)
    simp [keep,ht,off]

private theorem mass_parts (Q : Host) (D A : Set67) :
    total (fun t => keep (A t) (degree Q t : Int)) =
      mass Q A D + mass Q A (complement D) := by
  unfold mass
  rw [← total_add]
  refine total_congr fun t => ?_
  by_cases h : A t <;> simp [keep,h,partition_degree Q D t,← Int.natCast_add]

theorem erase_cost (Q : Host) (D : Set67) :
    edges Q - edges (cut Q (complement D)) =
      total (fun t => keep (D t) (degree Q t : Int)) - edges (cut Q D) := by
  have whole : total (fun t => keep (D t) (degree Q t : Int)) +
      total (fun t => keep (complement D t) (degree Q t : Int)) = 2 * edges Q := by
    rw [← total_add,← twice_edges,← sum_degree]
    exact total_congr fun t => by by_cases h : D t <;> simp [complement,keep,h]
  rw [mass_parts Q D D,mass_parts Q D (complement D),mass_symm Q (complement D) D,
    mass_cut,mass_cut] at whole
  rw [mass_parts Q D D,mass_cut]
  omega

def deleted (x : V) (Z : Set67) : Set67 := fun t => t = x ∨ Z t

noncomputable def cost (Q : Host) (x : V) (Z : Set67) : Int :=
  degree Q x + total (fun t => keep (Z t) ((degree Q t : Int) - 1)) -
    edges (cut Q Z)

theorem cost_eq {Z : Set67} (sub : ∀ t, Z t → Q.adj x t) :
    cost Q x Z = edges Q - edges (cut Q (complement (deleted x Z))) := by
  have off : ¬ Z x := fun h => Q.loopless x (sub x h)
  let D := deleted x Z
  have deg : total (fun t => keep (D t) (degree Q t : Int)) =
      (degree Q x : Int) + total (fun t => keep (Z t) ((degree Q t : Int) - 1)) + count Z := by
    have ee := total_keep (fun i => i = x) (degree Q x)
    rw [count_singleton,Int.natCast_one,Int.one_mul] at ee
    calc
      _ = total (fun i => keep (i = x) (degree Q x)) +
          total (fun t => keep (Z t) ((degree Q t : Int) - 1)) + count Z := by
        rw [← indicator,← total_add,← total_add]
        apply total_congr
        intro t
        by_cases tx : t = x
        · subst t; simp [D,deleted,keep,off]
        · by_cases zt : Z t <;> simp [D,deleted,keep,tx,zt]
      _ = _ := by rw [ee]
  have md : mass Q D D = mass Q Z Z + 2 * count Z := by
    have pivot : into Q D x = count Z := by
      apply Nat.le_antisymm
      · exact count_mono (fun t h => h.1.resolve_left (fun e => Q.loopless x (e ▸ h.2)))
      · exact count_mono (fun t ht => ⟨.inr ht,sub t ht⟩)
    have eq : total (fun t => keep (t = x) (count Z : Int)) = count Z := by
      rw [total_keep,count_singleton,Int.natCast_one,Int.one_mul]
    rw [Int.two_mul]
    conv => rhs; rhs; lhs; rw [← eq]
    conv => rhs; rhs; rhs; rw [← indicator]
    unfold mass
    rw [← total_add,← total_add]
    apply total_congr
    intro t
    by_cases tx : t = x
    · subst t
      simp only [keep,show D x from .inl rfl,if_true,off,if_false,pivot]
      omega
    by_cases zt : Z t
    · have hit : into Q D t = into Q Z t + 1 := by
        have a := count_disjoint_le (S := fun i => Z i ∧ Q.adj t i) (T := fun i => i = x)
          (U := fun i => D i ∧ Q.adj t i) (fun _ h => ⟨.inr h.1,h.2⟩)
          (fun _ e => ⟨.inl e,e.symm ▸ Q.symm (sub t zt)⟩) (fun _ h e => off (e ▸ h.1))
        have b := count_cover_le (S := fun i => Z i ∧ Q.adj t i) (T := fun i => i = x)
          (U := fun i => D i ∧ Q.adj t i)
          (fun _ h => h.1.elim Or.inr (fun z => Or.inl ⟨z,h.2⟩))
        rw [count_singleton] at a b
        exact Nat.le_antisymm b a
      simp [keep,show D t from .inr zt,tx,zt,hit]
    · simp [D,deleted,keep,tx,zt]
  rw [mass_cut,mass_cut] at md
  rw [erase_cost,deg]
  dsimp only [D] at md
  unfold cost
  omega

/-- Any set of simultaneous losses has to be paid for in this one
prescription. No aggregation of losses between starts is valid here. -/
theorem Remainder.budget (r : Remainder Q x v S) (start : Start Q x v)
    {Z : Set67} (sub : ∀ t, Z t → Q.adj x t) (absent : ∀ t, Z t → ¬ S t) :
    cost Q x Z ≤ edges Q - 65 := by
  have le : ∀ i, S i → complement (deleted x Z) i :=
    fun i si h => h.elim (fun e => r.centre_out start (e ▸ si)) (fun z => absent i z si)
  have incl : Sub (cut Q S) (cut Q (complement (deleted x Z))) :=
    fun _ _ e => ⟨e.1,le _ e.2.1,le _ e.2.2⟩
  have lower := twice_mono incl
  rw [twice_edges,twice_edges] at lower
  have := r.size
  rw [cost_eq sub]
  omega

theorem Remainder.start_cost (r : Remainder Q x v S) (start : Start Q x v) :
    cost Q x (gone Q x v) ≤ edges Q - 65 :=
  r.budget start (fun _ h => h.1) (fun _ => r.link_out start)

/-- Force y out as an additional seed and close again. -/
def Required (joint : Bool) (Q : Host) (x v y : V) : Prop :=
  ¬ gone Q x v y ∧
    (if joint then 124 else 123) - 65 <
      cost Q x (losses Q x true (fun t => gone Q x v t ∨ t = y))

theorem Remainder.survives {joint : Bool} (r : Remainder Q x v S)
    (start : Start Q x v) (budget : edges Q ≤ if joint then 124 else 123)
    (must : Required joint Q x v y) : S y := by
  apply Classical.byContradiction
  intro nope
  let Z := losses Q x true (fun t => gone Q x v t ∨ t = y)
  have absent : ∀ t, Z t → ¬ S t := by
    intro t h
    exact (h.2 _ (r.closed true (fun _ => r.centre_out start))
      (fun _ e z => ⟨e,z.elim (r.link_out start) (fun eq st => nope (eq ▸ st))⟩)).2
  exact Int.not_lt_of_ge (Int.le_trans (r.budget start (fun _ h => h.1) absent)
    (Int.sub_le_sub_right budget 65)) must.2

/-- One start must account for every member of A, including the case
where A is empty. The start can change when A changes. -/
def Requests (joint : Bool) (Q : Host) (x y : V) (A : Set67) : Prop :=
  ∃ v, Start Q x v ∧ Required joint Q x v y ∧ ∀ t, A t → gone Q x v t

def Offers (Q : Host) (x y : V) (A : Set67) : Prop :=
  Strong Q (fun t => Q.adj x t ∧ t ≠ y ∧ ¬ A t)

theorem request_offered (joint : Bool) (h4 : K4Free Q) (m : Minimal Q)
    (sizes : ∀ i j, Q.adj i j → count (prescribed Q i j) ≤ 9)
    (floor : Failure65 Q) (budget : edges Q ≤ if joint then 124 else 123)
    (xy : Q.adj x y) (A : Set67) (req : Requests joint Q x y A) :
    Offers Q y x A := by
  obtain ⟨v,start,must,lost⟩ := req
  obtain ⟨T,r⟩ := remainder_exists h4 m sizes floor start.1
  apply (r.strong y (r.survives start budget must) (fun h => h.2.2 xy)).mono
  exact fun t h => ⟨h.1,fun e => r.centre_out start (e ▸ h.2),
    fun a => r.link_out start (lost t a) h.2⟩

/-- Enumerate distinct sets rather than starts. -/
def subsets : List V → List Set67
  | [] => [fun _ => False]
  | t :: ts => subsets ts ++ (subsets ts).map (fun A z => z = t ∨ A z)

theorem in_subsets (ts : List V) (A : Set67) :
    A ∈ subsets ts ↔ ∀ z, A z → z ∈ ts := by
  induction ts generalizing A with
  | nil =>
    rw [subsets,List.mem_singleton]
    constructor
    · intro e z h; rw [e] at h; contradiction
    · intro h
      funext z
      exact propext ⟨fun a => (List.not_mem_nil (h z a)).elim,False.elim⟩
  | cons t ts ih =>
    rw [subsets,List.mem_append,List.mem_map]
    constructor
    · rintro (h|⟨B,h,rfl⟩) z a
      · exact List.mem_cons_of_mem _ ((ih _).mp h z a)
      · exact List.mem_cons.mpr (a.imp_right ((ih _).mp h z))
    · intro h
      by_cases p : A t
      · refine .inr ⟨fun z => A z ∧ z ≠ t,(ih _).mpr ?_,?_⟩
        · exact fun z a => (List.mem_cons.mp (h z a.1)).resolve_left a.2
        · funext z
          by_cases e : z = t <;> simp [e,p]
      · exact .inl ((ih _).mpr fun z a => (List.mem_cons.mp (h z a)).resolve_left
          (fun e => p (e ▸ a)))

theorem subsets_nodup (ts : List V) (nd : ts.Nodup) : (subsets ts).Nodup := by
  induction ts with
  | nil => simp [subsets]
  | cons t ts ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have miss : ∀ A ∈ subsets ts, ¬ A t := fun A h a => fresh ((in_subsets ts A).mp h t a)
    rw [subsets,List.nodup_append]
    refine ⟨ih tail,?_,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (ih tail))
      intro A B a b ab same
      apply ab
      funext z
      have e := congrFun same z
      by_cases zt : z = t
      · simp [zt,miss A a,miss B b]
      · simpa [zt] using e
    · intro A a B b e
      obtain ⟨C,_,rfl⟩ := List.mem_map.mp b
      apply miss A a
      rw [e]
      exact .inl rfl

theorem subsets_length (ts : List V) : (subsets ts).length = 2 ^ ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

noncomputable def commons (Q : Host) (x y : V) :=
  (List.finRange 67).filter fun t => @decide (Q.adj x t ∧ Q.adj y t) (Classical.propDecidable _)

/-- At most three common neighbours in joint mode gives all subsets.
Otherwise there is exactly one empty set and one singleton per neighbour. -/
noncomputable def choices (joint : Bool) (Q : Host) (x y : V) : List Set67 :=
  let L := commons Q x y
  if joint = true ∧ L.length ≤ 3 then subsets L
  else (fun _ => False) :: L.map (fun t z => z = t)

theorem choices_nodup (joint : Bool) (Q : Host) (x y : V) :
    (choices joint Q x y).Nodup := by
  have nd : (commons Q x y).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange _)
  unfold choices
  dsimp only
  split
  · exact subsets_nodup _ nd
  · rw [List.nodup_cons,List.nodup_iff_pairwise_ne,List.pairwise_map]
    constructor
    · intro h
      obtain ⟨t,_,eq⟩ := List.mem_map.mp h
      exact (show False from Eq.mp (congrFun eq t) rfl)
    · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
      intro a b _ _ ne eq
      exact ne (Eq.mp (congrFun eq a) rfl)

theorem choices_symm (joint : Bool) (Q : Host) (x y : V) :
    choices joint Q x y = choices joint Q y x := by
  have e : commons Q x y = commons Q y x := by
    unfold commons
    congr 1
    funext t
    exact decide_eq_decide.mpr and_comm
  unfold choices
  rw [e]

noncomputable def demand (joint : Bool) (Q : Host) (x y : V) : Nat :=
  (choices joint Q x y).countP (fun A => decide (Requests joint Q x y A))

noncomputable def supply (joint : Bool) (Q : Host) (x y : V) : Nat :=
  (choices joint Q x y).countP (fun A => decide (Offers Q x y A))

theorem reciprocal (joint : Bool) (h4 : K4Free Q) (m : Minimal Q)
    (sizes : ∀ x v, Q.adj x v → count (prescribed Q x v) ≤ 9)
    (floor : Failure65 Q) (budget : edges Q ≤ if joint then 124 else 123)
    {x y : V} (xy : Q.adj x y) : demand joint Q x y ≤ supply joint Q y x := by
  unfold demand supply
  rw [choices_symm joint Q x y]
  apply List.countP_mono_left
  exact fun A _ h => decide_eq_true
    (request_offered joint h4 m sizes floor budget xy A (of_decide_eq_true h))

/-- If all positions are lost, every such start gives a failed
prescription on the same graph Q − x − N(x). -/
theorem Remainder.common_bad (r : Remainder Q x v S) (start : Start Q x v)
    (full : ∀ z, Q.adj x z → gone Q x v z) :
    ¬ Blue (cut Q (fun z => support Q z ∧ z ≠ x ∧ ¬ Q.adj x z)) (prescribed Q x v) := by
  rintro ⟨c,g,b⟩
  have incl : Sub (cut Q S) (cut Q (fun z => support Q z ∧ z ≠ x ∧ ¬ Q.adj x z)) := by
    have mem (i j) (ij : Q.adj i j) (si : S i) : support Q i ∧ i ≠ x ∧ ¬ Q.adj x i :=
      ⟨⟨j,ij⟩,fun e => r.centre_out start (e ▸ si),fun xi => r.link_out start (full i xi) si⟩
    exact fun _ _ e => ⟨e.1,mem _ _ e.1 e.2.1,mem _ _ (Q.symm e.1) e.2.2⟩
  exact r.bad ⟨c,⟨g.1,fun i j k a d e => g.2 i j k (incl a) (incl d) (incl e)⟩,
    fun i j a d e => b i j a d (incl e)⟩

/-- The neighbours of z on the link of y are independent. If only
two other positions remain besides z, the complementary part has at
most one edge, contradicting restoration at y. -/
theorem codegree (k : K4Free Q) (m : Minimal Q) (y z : V) (yz : Q.adj y z) :
    count (fun i => Q.adj y i ∧ Q.adj z i) + 4 ≤ degree Q y := by
  let C := fun i => Q.adj y i ∧ Q.adj z i
  let D := fun i => Q.adj y i ∧ ¬ Q.adj z i
  let B := fun i => D i ∧ i ≠ z
  apply Nat.le_of_not_gt
  intro large
  have cd := count_disjoint_le (S := C) (T := D) (U := Q.adj y)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h r => r.2 h.2)
  have b := count_lt (S := B) (T := D) (fun _ h => h.1) ⟨yz,Q.loopless z⟩
    (fun h => h.2 rfl)
  change count (Q.adj y) < count C + 4 at large
  have small : count B ≤ 2 := by omega
  have ends {i j} (hi : Q.adj y i) (hj : Q.adj y j) (ij : Q.adj i j)
      (eq : decide (Q.adj z i) = decide (Q.adj z j)) : B i ∧ B j := by
    have iff := decide_eq_decide.mp eq
    have ni : ¬ Q.adj z i := fun zi => k y z i j yz hi hj ⟨zi,ij,Q.symm (iff.mp zi)⟩
    have nj : ¬ Q.adj z j := fun zj => ni (iff.mpr zj)
    exact ⟨⟨⟨hi,ni⟩,fun e => nj (e ▸ ij)⟩,⟨⟨hj,nj⟩,fun e => ni (e ▸ Q.symm ij)⟩⟩
  apply WitnessCore.no_split m (show support Q y from ⟨z,yz⟩)
  refine ⟨fun i => decide (Q.adj z i),?_⟩
  intro i j t u hi hj ij a ht hu tu d
  obtain ⟨bi,bj⟩ := ends hi hj ij a
  obtain ⟨bt,bu⟩ := ends ht hu tu d
  let A := fun w => w = i ∨ w = j
  have sub : ∀ w, A w → B w := fun _ h => h.elim (fun e => e.symm ▸ bi) (fun e => e.symm ▸ bj)
  have two := count_lt (S := fun w => w = i) (T := A) (fun _ h => .inl h)
    (.inr rfl : A j) (fun e => Q.loopless i (e ▸ ij))
  rw [count_singleton] at two
  have allB (w) (bw : B w) : A w := by
    apply Classical.byContradiction
    intro miss
    have := count_lt sub bw miss
    omega
  rcases allB t bt with rfl|rfl <;> rcases allB u bu with rfl|rfl
  · exact (Q.loopless _ tu).elim
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact (Q.loopless _ tu).elim

theorem ticket_digits (joint : Bool) (k : K4Free Q) (m : Minimal Q) (xy : Q.adj x y)
    (hi : degree Q x ≤ 12) :
    demand joint Q x y ≤ 9 ∧ supply joint Q x y ≤ 9 := by
  have deg : (commons Q x y).length + 4 ≤ degree Q x := codegree k m x y xy
  have b : (choices joint Q x y).length ≤ 9 := by
    unfold choices
    dsimp only
    split
    · next h =>
      rw [subsets_length]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) h.2) (by decide)
    · rw [List.length_cons,List.length_map]
      omega
  unfold demand supply
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact ⟨Nat.le_trans (List.length_filter_le ..) b,Nat.le_trans (List.length_filter_le ..) b⟩

/-- For the three masks 32, 96, 48, changing mask 96 to mask 80
preserves the pair size and common-neighbour support but loses its
single-start justification. The row origin is checked in replay.py. -/
theorem changed_common_subset :
    let offered := fun A : Set67 => ∃ B ∈ ([[5],[5,6],[4,5]] : List (List V)),
      ∀ t, A t → t ∈ B
    let old : Set67 := fun t => t = 5 ∨ t = 6
    let changed : Set67 := fun t => t = 4 ∨ t = 6
    old ∈ subsets [4,5,6] ∧ changed ∈ subsets [4,5,6] ∧ offered old ∧ ¬ offered changed := by
  dsimp only
  refine ⟨(in_subsets ..).mpr ?_,(in_subsets ..).mpr ?_,⟨[5,6],by simp,?_⟩,?_⟩
  · rintro t (rfl|rfl) <;> simp
  · rintro t (rfl|rfl) <;> simp
  · rintro t (rfl|rfl) <;> simp
  · rintro ⟨B,b,h⟩
    have h4 := h 4 (.inl rfl)
    have h6 := h 6 (.inr rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl | rfl | rfl
    · exact (by decide : (4 : V) ∉ [5]) h4
    · exact (by decide : (4 : V) ∉ [5,6]) h4
    · exact (by decide : (6 : V) ∉ [4,5]) h6


/-! The two-star test. When the common set has four positions, the three
exclusive positions have to form a path. Its middle p gives a bipartition
of the partial link, and a common position adjacent to p can be flipped
in one orientation. -/

private def PartialStar (Q : Host) (x y : V) (c : Paint) (a : V → Bool) : Prop :=
  ∀ i j, Q.adj x i → Q.adj x j → i ≠ y → j ≠ y → Q.adj i j →
    ¬ (a i = c i j ∧ c i j = a j)

private theorem recolour {c : Paint} {a : V → Bool}
    (h : Good (minus Q x) c)
    (ok : ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j →
      ¬ (a i = c i j ∧ c i j = a j)) :
    ∃ g, Good Q g ∧ (∀ i, g x i = a i) ∧ (∀ i j, i ≠ x → j ≠ x → g i j = c i j) := by
  let f : Paint := fun i j => if i = x then a j else if j = x then a i else c i j
  have away (i j) (ix : i ≠ x) (jx : j ≠ x) : f i j = c i j := by simp [f,ix,jx]
  have sym (i j) : f i j = f j i := by
    by_cases u : i = x <;> by_cases v : j = x <;> simp [f,u,v,h.1 i j]
  have star (i j) (xi : Q.adj x i) (ij : Q.adj i j) (jx : Q.adj j x) :
      ¬ (f x i = f i j ∧ f i j = f j x) := by
    have ix : i ≠ x := fun e => Q.loopless _ (e ▸ xi)
    have ne : j ≠ x := fun e => Q.loopless _ (e ▸ jx)
    rw [sym j x,away i j ix ne]
    simpa only [f,if_true] using ok i j xi (Q.symm jx) ij
  refine ⟨f,⟨sym,?_⟩,fun _ => if_pos rfl,away⟩
  rintro i j l ij jl li ⟨p,q⟩
  by_cases u : i = x
  · subst i; exact star j l ij jl li ⟨p,q⟩
  by_cases v : j = x
  · subst j; exact star l i jl li ij ⟨q,(p.trans q).symm⟩
  by_cases w : l = x
  · subst l; exact star i j li ij jl ⟨(p.trans q).symm,p⟩
  rw [away i j u v,away j l v w] at p
  rw [away j l v w,away l i w u] at q
  exact h.2 i j l ⟨ij,u,v⟩ ⟨jl,v,w⟩ ⟨li,w,u⟩ ⟨p,q⟩

private theorem blocked {c : Paint} {a b : V → Bool}
    (m : Minimal Q) (h : Good (minus (minus Q x) y) c)
    (u : PartialStar Q x y c a) (v : PartialStar Q y x c b) (color : Bool) :
    ∃ t, Q.adj x t ∧ Q.adj y t ∧ a t = color ∧ b t = color := by
  obtain ⟨g,G,gy,away⟩ := recolour (a := b) h
    (fun i j yi yj ij => v i j yi.1 yj.1 yi.2.2 yj.2.2 ij.1)
  apply Classical.byContradiction
  intro no
  let a' := fun i => if i = y then color else a i
  suffices ok : ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j →
      ¬ (a' i = g i j ∧ g i j = a' j) by
    obtain ⟨f,good,_⟩ := recolour G ok
    exact m.1 ⟨f,good⟩
  rintro i j xi xj ij ⟨p,q⟩
  by_cases iy : i = y
  · subst i
    have jy : j ≠ y := fun e => Q.loopless _ (e ▸ ij)
    simp only [a',if_true,if_neg jy,gy] at p q
    exact no ⟨j,xj,ij,(p.trans q).symm,p.symm⟩
  by_cases jy : j = y
  · subst j
    rw [G.1 i y] at p q
    simp only [a',if_true,if_neg iy,gy] at p q
    exact no ⟨i,xi,Q.symm ij,p.trans q,q⟩
  simp only [a',if_neg iy,if_neg jy,away i j iy jy] at p q
  exact u i j xi xj iy jy ij ⟨p,q⟩

private theorem three_unique (S : Set67) (small : count S ≤ 3) {a b c d : V}
    (ha : S a) (hb : S b) (hc : S c) (hd : S d)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  let T := fun z => z = a ∨ z = b
  let R := fun z => T z ∨ z = c
  have t := count_lt (S := fun z => z = a) (T := T) (fun _ h => .inl h)
    (.inr rfl : T b) (Ne.symm ab)
  rw [count_singleton] at t
  have r := count_lt (S := T) (T := R) (fun _ h => .inl h)
    (.inr rfl : R c) (fun h => h.elim (Ne.symm ac) (Ne.symm bc))
  have sub : ∀ z, R z → S z := by rintro z ((rfl|rfl)|rfl) <;> assumption
  apply Classical.byContradiction
  intro miss
  have := count_lt sub hd (fun h => miss (or_assoc.mp h))
  omega

private theorem star_pivot (k : K4Free Q) (m : Minimal Q) (xy : Q.adj x y)
    (d : degree Q x = 8) (many : 4 ≤ count (fun i => Q.adj x i ∧ Q.adj y i)) :
    ∃ p, prescribed Q y x p ∧
      ∀ t, prescribed Q y x t → t ≠ p → Q.adj p t := by
  let A := prescribed Q y x
  let C := fun i => Q.adj x i ∧ Q.adj y i
  have small : count A ≤ 3 := by
    let B := fun i => Q.adj x i ∧ i ≠ y
    have r := count_disjoint_le (S := A) (T := C) (U := B)
      (fun _ h => ⟨h.1,h.2.1⟩)
      (fun _ h => ⟨h.1,fun e => Q.loopless _ (e ▸ h.2)⟩)
      (fun _ h s => h.2.2 s.2)
    have s := count_lt (S := B) (T := Q.adj x) (fun _ h => h.1) xy (fun h => h.2 rfl)
    change 4 ≤ count C at many
    unfold degree at d
    omega
  have ne {i j} (e : Q.adj i j) : i ≠ j := fun h => Q.loopless _ (h ▸ e)
  by_cases path : ∃ p i j, A p ∧ A i ∧ A j ∧ Q.adj p i ∧ Q.adj p j ∧ i ≠ j
  · obtain ⟨p,i,j,hp,hi,hj,pi,pj,ij⟩ := path
    refine ⟨p,hp,?_⟩
    intro t ht tn
    rcases (three_unique A small hp hi hj ht (ne pi) (ne pj) ij).resolve_left tn with rfl|rfl
    · exact pi
    · exact pj
  have unique {p i j} (hp : A p) (hi : A i) (hj : A j)
      (pi : Q.adj p i) (pj : Q.adj p j) : i = j :=
    Classical.byContradiction fun ij => path ⟨p,i,j,hp,hi,hj,pi,pj,ij⟩
  have internal {i j} (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (eq : decide (Q.adj y i) = decide (Q.adj y j)) : A i ∧ A j := by
    have iff := decide_eq_decide.mp eq
    have miss : ¬ Q.adj y i := fun yi => k x y i j xy xi xj ⟨yi,ij,Q.symm (iff.mp yi)⟩
    have miss' : ¬ Q.adj y j := fun yj => miss (iff.mpr yj)
    exact ⟨⟨xi,fun e => miss' (e ▸ ij),miss⟩,⟨xj,fun e => miss (e ▸ Q.symm ij),miss'⟩⟩
  exfalso
  apply WitnessCore.no_split m (show support Q x from ⟨y,xy⟩)
  refine ⟨fun t => decide (Q.adj y t),?_⟩
  intro i j a b xi xj ij e xa xb ab f
  obtain ⟨hi,hj⟩ := internal xi xj ij e
  obtain ⟨ha,hb⟩ := internal xa xb ab f
  by_cases ia : i = a
  · subst a; exact .inl ⟨rfl,unique hi hj hb ij ab⟩
  by_cases ja : j = a
  · subst a; exact .inr ⟨unique hj hi hb (Q.symm ij) ab,rfl⟩
  rcases three_unique A small hi hj ha hb (ne ij) ia ja with rfl|rfl|rfl
  · exact .inr ⟨rfl,unique hi hj ha ij (Q.symm ab)⟩
  · exact .inl ⟨unique hj hi ha (Q.symm ij) (Q.symm ab),rfl⟩
  · exact (Q.loopless _ ab).elim

private noncomputable def OnSide (Q : Host) (p t : V) := decide (Q.adj p t)

private structure Pivot (Q : Host) (x y p : V) : Prop where
  side : ∀ i j, Q.adj x i → Q.adj x j → i ≠ y → j ≠ y → Q.adj i j →
    OnSide Q p i ≠ OnSide Q p j
  leaf : ∀ t i, Q.adj x t → Q.adj y t → OnSide Q p t = true →
    Q.adj x i → i ≠ y → Q.adj t i → i = p

private theorem pivot (k : K4Free Q) (m : Minimal Q) (xy : Q.adj x y)
    (d : degree Q x = 8) (many : 4 ≤ count (fun i => Q.adj x i ∧ Q.adj y i)) :
    ∃ p, Pivot Q x y p := by
  obtain ⟨p,hp,adj⟩ := star_pivot k m xy d many
  have common {i j} (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (yi : Q.adj y i) (yj : Q.adj y j) : False :=
    k x y i j xy xi xj ⟨yi,ij,Q.symm yj⟩
  have forbid {i j} (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (pi : Q.adj p i) (pj : Q.adj p j) : False :=
    k x p i j hp.1 xi xj ⟨pi,ij,Q.symm pj⟩
  refine ⟨p,?_,?_⟩
  · intro i j xi xj iy jy ij eq
    have iff : Q.adj p i ↔ Q.adj p j := decide_eq_decide.mp eq
    have ni : ¬ Q.adj p i := fun pi => forbid xi xj ij pi (iff.mp pi)
    have nj : ¬ Q.adj p j := fun pj => ni (iff.mpr pj)
    have yi : Q.adj y i := Classical.byContradiction (fun miss =>
      ni (adj i ⟨xi,iy,miss⟩ (fun e => nj (e ▸ ij))))
    exact nj (adj j ⟨xj,jy,common xi xj ij yi⟩ (fun e => ni (e ▸ Q.symm ij)))
  · intro t i xt yt pt xi iy ti
    exact Classical.byContradiction fun ip =>
      forbid xt xi ti (of_decide_eq_true pt) (adj i ⟨xi,iy,common xt xi ti yt⟩ ip)

private noncomputable def spoke (Q : Host) (p : V) (side c : Bool) (t : V) :=
  if OnSide Q p t = side then c else !c

private theorem spoke_eq {p t : V} {side c : Bool} :
    spoke Q p side c t = c ↔ OnSide Q p t = side := by
  unfold spoke
  split <;> simp_all

private theorem Pivot.partialStar {p : V} (h : Pivot Q x y p)
    (c : Paint) (s b : Bool) : PartialStar Q x y c (spoke Q p s b) := by
  rintro i j xi xj iy jy ij ⟨u,v⟩
  apply h.side i j xi xj iy jy ij
  have eq := u.trans v
  unfold spoke at eq
  cases si : OnSide Q p i <;> cases sj : OnSide Q p j <;> cases s <;> simp [si,sj] at eq ⊢

private theorem Pivot.flip {p a : V} {c : Paint} (h : Pivot Q x y p)
    (sym : ∀ i j, c i j = c j i) (xa : Q.adj x a) (ya : Q.adj y a)
    (pa : OnSide Q p a = true) :
    PartialStar Q x y c (fun t => if t = a then !(c a p) else spoke Q p true (c a p) t) := by
  rintro i j xi xj iy jy ij ⟨u,v⟩
  by_cases ia : i = a
  · subst i
    have := h.leaf a j xa ya pa xj jy ij
    subst j
    simp at u
  by_cases ja : j = a
  · subst j
    have := h.leaf a i xa ya pa xi iy (Q.symm ij)
    subst i
    rw [sym p a] at v
    simp at v
  exact h.partialStar c true (c a p) i j xi xj iy jy ij
    ⟨by simpa [ia] using u,by simpa [ja] using v⟩

private theorem two_members (T : Set67) {a b : V} (ta : T a) (tb : T b)
    (ne : a ≠ b) : 2 ≤ count T := by
  have l := count_lt (S := fun i => i = a) (T := T) (fun _ e => e.symm ▸ ta) tb (Ne.symm ne)
  rw [count_singleton] at l
  exact l

theorem twoLight (k : K4Free Q) (m : Minimal Q) (y z : V) (yz : Q.adj y z)
    (dy : degree Q y = 8) (dz : degree Q z = 8) :
    count (fun i => Q.adj y i ∧ Q.adj z i) ≤ 3 := by
  apply Nat.le_of_not_gt
  intro many
  have many' : 4 ≤ count (fun i => Q.adj z i ∧ Q.adj y i) := by
    rw [show (fun i => Q.adj z i ∧ Q.adj y i) = (fun i => Q.adj y i ∧ Q.adj z i) from
      funext fun _ => propext and_comm]
    exact many
  obtain ⟨p,hp⟩ := pivot k m yz dy many
  obtain ⟨q,hq⟩ := pivot k m (Q.symm yz) dz many'
  obtain ⟨c,g⟩ := m.2 (minus (minus Q y) z) ((cut_sub ..).trans (cut_sub ..))
    (fun rev => (rev yz).2.2 rfl)
  let C := fun t => Q.adj y t ∧ Q.adj z t
  have all (s t : Bool) : ∃ i, C i ∧ OnSide Q p i = s ∧ OnSide Q q i = t := by
    obtain ⟨i,yi,zi,a,b⟩ := blocked m g (hp.partialStar c s true) (hq.partialStar c t true) true
    exact ⟨i,⟨yi,zi⟩,spoke_eq.mp a,spoke_eq.mp b⟩
  obtain ⟨a,ca,pa,qa⟩ := all true true
  obtain ⟨b,cb,pb,qb⟩ := all true false
  obtain ⟨d,cd,pd,qd⟩ := all false true
  obtain ⟨e,ce,pe,qe⟩ := all false false
  obtain ⟨t,yt,zt,pt,qt⟩ := blocked m g (hp.flip g.1 ca.1 ca.2 pa)
    (hq.partialStar c true (c a p)) (c a p)
  have ta : t ≠ a := by intro eq; subst t; simp at pt
  rw [if_neg ta,spoke_eq] at pt
  rw [spoke_eq] at qt
  let L := fun i => C i ∧ OnSide Q p i = true
  let R := fun i => C i ∧ OnSide Q p i = false
  let B := fun i => L i ∧ OnSide Q q i = true
  have two := two_members B (a := t) (b := a) ⟨⟨⟨yt,zt⟩,pt⟩,qt⟩ ⟨⟨ca,pa⟩,qa⟩ ta
  have three := count_lt (S := B) (T := L) (fun _ h => h.1) (v := b) ⟨cb,pb⟩
    (fun h => Bool.noConfusion (qb.symm.trans h.2))
  have right := two_members R (a := d) (b := e) ⟨cd,pd⟩ ⟨ce,pe⟩
    (fun eq => Bool.noConfusion (qd.symm.trans (eq.symm ▸ qe)))
  have bound := count_disjoint_le (S := L) (T := R) (U := C)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h r => Bool.noConfusion (h.2.symm.trans r.2))
  have upper : count C + 4 ≤ degree Q y := codegree k m y z yz
  omega

end Erdos151.Order67.Floor125
