import General93Masks
import General93Top
import General93Sum

/-! Transfer a witness response to the finite test and transport the resulting inequalities back. -/

/-
# Internal incidence mass of a firm partition

Colour by membership in the first part. A firm link must leave at
least two distinct unordered edges inside the two colour classes.
-/

namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.GeneralAllowance PaidDeletion
open scoped Classical

/-- The mass of a set counts each of its unordered edges twice. -/
theorem firm_mass93 {Q : SimpleGraph (Fin 67)} {A B : Finset (Fin 67)}
    (hard : Firm Q (A ∪ B)) (dis : Disjoint A B) : 2 < mass Q A + mass Q B := by
  by_contra! small
  rw [restrict_edge_mass,restrict_edge_mass] at small
  unfold graphEdgeCount at small
  let E := (restrict Q A).edgeFinset ∪ (restrict Q B).edgeFinset
  have few : E.card ≤ 1 :=
    (card_union_le _ _).trans (by omega)
  let paint (x : Fin 67) := decide (x ∈ A)
  have inside (x y) (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B)
      (e : Q.Adj x y) (eq : paint x = paint y) : s(x,y) ∈ E := by
    have same : x ∈ A ↔ y ∈ A := decide_eq_decide.mp eq
    rcases mem_union.mp hx with xa | xb
    · exact mem_union_left _ (mem_edgeFinset.mpr
        (show (restrict Q A).Adj x y from ⟨e,xa,same.mp xa⟩))
    · have ny : y ∉ A := fun ya => disjoint_left.mp dis (same.mpr ya) xb
      exact mem_union_right _ (mem_edgeFinset.mpr
        (show (restrict Q B).Adj x y from ⟨e,xb,(mem_union.mp hy).resolve_left ny⟩))
  apply hard
  refine ⟨paint,?_⟩
  intro x y u v hx hy e a hu hv r b
  exact Sym2.eq_iff.mp (card_le_one.mp few _ (inside x y hx hy e a) _ (inside u v hu hv r b))

end Erdos151.GeneralLower.Order27

namespace Erdos151.GeneralLower.Order27.Link93

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates PaidDeletion
open Erdos151.Order67.PathRank
open private pack reads from order67_lean.pathrank.Numbering
open scoped Classical

noncomputable section

variable {R : SimpleGraph (Fin 67)} {x : Fin 67} {r : List ℕ}
  (f : Frame (toOrderGraph R) x r) {A B : Finset (Fin 67)}

def enc (A : Finset (Fin 67)) : ℕ :=
  pack ((List.finRange r.length).filter fun i => decide (f.f i ∈ A))

private theorem pack_lt {k} (l : List (Fin k)) : pack l < 2^k := by
  induction l with
  | nil => exact Nat.two_pow_pos _
  | cons i l ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

theorem enc_bound (A : Finset (Fin 67)) : enc f A < 2^r.length := pack_lt _

theorem enc_bit (A : Finset (Fin 67)) (i : Fin r.length) :
    (enc f A).testBit i.val = true ↔ f.f i ∈ A := by
  simp [enc, reads]

def decoded (a : ℕ) : Finset (Fin 67) :=
  ((List.finRange r.length).filter fun i => a.testBit i.val).toFinset.image f.f

theorem dec_bit (a : ℕ) (i : Fin r.length) :
    f.f i ∈ decoded f a ↔ a.testBit i.val = true := by
  constructor
  · intro hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp hi
    have e := f.inj eq
    subst j
    simpa using hj
  · intro hi
    exact mem_image.mpr ⟨i,by simp [hi],rfl⟩

theorem dec_sub (a : ℕ) : decoded f a ⊆ R.neighborFinset x := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact (mem_neighborFinset _ _ _).mpr (f.adj i)

private theorem frame_ext (left : A ⊆ R.neighborFinset x) (right : B ⊆ R.neighborFinset x)
    (atSlot : ∀ i, f.f i ∈ A ↔ f.f i ∈ B) : A = B := by
  ext y
  by_cases h : y ∈ R.neighborFinset x
  · obtain ⟨i,rfl⟩ := f.onto y ((mem_neighborFinset _ _ _).mp h)
    exact atSlot i
  exact ⟨fun t => (h (left t)).elim, fun t => (h (right t)).elim⟩

theorem dec_enc (h : A ⊆ R.neighborFinset x) : decoded f (enc f A) = A :=
  frame_ext f (dec_sub f _) h (fun i => (dec_bit f _ i).trans (enc_bit f A i))

theorem full_dec : decoded f (full r) = R.neighborFinset x := by
  apply frame_ext f (dec_sub f _) (Subset.refl _)
  intro i
  rw [dec_bit]
  have hi : f.f i ∈ R.neighborFinset x := (mem_neighborFinset _ _ _).mpr (f.adj i)
  simp [full, Nat.testBit_two_pow_sub_one, i.isLt, hi]

theorem dec_and (a b : ℕ) : decoded f (a &&& b) = decoded f a ∩ decoded f b := by
  apply frame_ext f (dec_sub f _) (inter_subset_left.trans (dec_sub f a))
  intro i
  rw [mem_inter, dec_bit, dec_bit, dec_bit, Nat.testBit_and, Bool.and_eq_true]

private theorem dec_or (a b : ℕ) : decoded f (a ||| b) = decoded f a ∪ decoded f b := by
  apply frame_ext f (dec_sub f _) (union_subset (dec_sub f a) (dec_sub f b))
  intro i
  rw [mem_union, dec_bit, dec_bit, dec_bit, Nat.testBit_or, Bool.or_eq_true]

private theorem dec_diff (a b : ℕ) (sub : decoded f b ⊆ decoded f a) :
    decoded f (a ^^^ b) = decoded f a \ decoded f b := by
  apply frame_ext f (dec_sub f _) (sdiff_subset.trans (dec_sub f a))
  intro i
  have hi : b.testBit i.val = true → a.testBit i.val = true :=
    fun hb => (dec_bit f a i).mp (sub ((dec_bit f b i).mpr hb))
  rw [mem_sdiff, dec_bit, dec_bit, dec_bit, Nat.testBit_xor]
  revert hi
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

private theorem dec_complement (a : ℕ) :
    decoded f (full r ^^^ a) = R.neighborFinset x \ decoded f a := by
  rw [dec_diff f (full r) a (by rw [full_dec]; exact dec_sub f a), full_dec]

theorem dec_nine (k : R.CliqueFree 4) (m : Minimal R) :
    decoded f (nine r (enc f (Order27.lights R (R.neighborFinset x)))
      (enc f (large R (R.neighborFinset x)))) = (R.neighborFinset x).filter
        (fun y => R.degree y = 9) := by
  rw [nine, dec_complement, dec_or,
    dec_enc f (show Order27.lights R (R.neighborFinset x) ⊆ R.neighborFinset x from
      filter_subset _ _),
    dec_enc f (show large R (R.neighborFinset x) ⊆ R.neighborFinset x from filter_subset _ _)]
  ext y
  by_cases h : y ∈ R.neighborFinset x
  · have lo := minimum k m (neighbors_in R x h)
    simp only [mem_sdiff, mem_union, Order27.lights, large, mem_filter, h, true_and]
    omega
  simp [Order27.lights, large, h]

theorem num_dec (a : ℕ) : num r a = (decoded f a).card := by
  have inj : Function.Injective f.f := fun _ _ e => f.inj e
  have nd : ((List.finRange r.length).filter fun i => a.testBit i.val).Nodup :=
    (List.nodup_finRange r.length).sublist List.filter_sublist
  rw [num, bits, List.countP_eq_length_filter, decoded, card_image_of_injective _ inj,
    List.toFinset_card_of_nodup nd]

theorem into_dec (a : ℕ) (i : Fin r.length) :
    intoM r a i = degIn R (decoded f a) (f.f i) := by
  have eq : decoded f (r.get i &&& a) = (decoded f a).filter (R.Adj (f.f i)) := by
    apply frame_ext f (dec_sub f _) ((filter_subset _ _).trans (dec_sub f a))
    intro j
    rw [mem_filter, dec_bit, dec_bit, Nat.testBit_and, Bool.and_eq_true, f.row]
    exact and_comm
  rw [intoM, num_dec f, eq, degIn]

theorem edges_dec (a b : ℕ) :
    (edges r a b : ℤ) = cutMass R (decoded f a) (decoded f b) := by
  have allSlots : (List.finRange r.length).toFinset = univ := by ext; simp
  rw [edges, ← List.sum_toFinset _ (List.nodup_finRange r.length), allSlots,
    ← sum_filter, Nat.cast_sum, cutMass]
  apply sum_bij (fun i _ => f.f i)
  · exact fun i hi => (dec_bit f a i).mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ e => f.inj e
  · intro y hy
    obtain ⟨i,rfl⟩ := f.onto y ((mem_neighborFinset _ _ _).mp (dec_sub f a hy))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(dec_bit f a i).mp hy⟩,rfl⟩
  · intro i _
    rw [into_dec f, valence]

theorem cut_good (sub : A ⊆ R.neighborFinset x) (hard : Firm R (R.neighborFinset x \ A)) :
    GoodCut r (enc f A) := by
  intro c
  let s := full r ^^^ enc f A
  let a := s &&& c
  let b := s ^^^ a
  have side : decoded f a ⊆ decoded f s := by
    unfold a
    rw [dec_and]
    exact inter_subset_left
  have diff : decoded f b = decoded f s \ decoded f a := dec_diff f s a side
  have cover : decoded f a ∪ decoded f b = R.neighborFinset x \ A := by
    rw [diff, union_sdiff_of_subset side]
    unfold s
    rw [dec_complement, dec_enc f sub]
  have dis : Disjoint (decoded f a) (decoded f b) := by
    rw [diff]
    exact sdiff_disjoint.symm
  have low := firm_mass93 (Q := R) (by rw [cover]; exact hard) dis
  change 2 < cutMass R (decoded f a) (decoded f a) + cutMass R (decoded f b) (decoded f b) at low
  rw [← edges_dec f, ← edges_dec f] at low
  change 2 < edges r a a + edges r b b
  omega

end
end Erdos151.GeneralLower.Order27.Link93

/-
# Realizing the order-23 link rows

Number the link of a supported root using the existing shape censuses.
All masks in a row refer to that same numbering. The two responses at a
position inherit their bounds from the actual failed prescription.
-/
namespace Erdos151.GeneralLower.Order27.Link93

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates PaidDeletion
open Erdos151.Order67.PathRank
open scoped Classical

noncomputable section

variable {R : SimpleGraph (Fin 67)} {x : Fin 67} {r : List ℕ}

section
open Erdos151.Order67 Erdos151.Order67.LowerDensity

private theorem numbered
    (smallCases : ∀ c ∈ Small.cases89, Valid c.rows)
    (tenCases : ∀ c ∈ Ten.cases10, Valid c.rows)
    (k : R.CliqueFree 4) (m : Minimal R) (hx : x ∈ sites R) (hi : R.degree x ≤ 10) :
    ∃ rows, Valid rows ∧ Nonempty (Frame (toOrderGraph R) x rows) := by
  have free := order_free k
  have ml := minimal_iff_orderMinimal.mp m
  have d := degree_transport R x
  have low := minimum k m hx
  have root := R13.root_strong free ml (WitnessCore.support_iff_degree_pos.mpr
    (show 0 < Reduction.degree (toOrderGraph R) x by omega))
  by_cases t : Reduction.degree (toOrderGraph R) x = 10
  · obtain ⟨c,hc,⟨g⟩⟩ := Ten.numberBase Ten.Case.rows Ten.cases10 free root
      (fun _ e => ml.two_triangles e) (Master.ten_census _ t)
    exact ⟨c.rows,tenCases _ hc,⟨⟨g.f,g.inj,g.adj,g.onto,g.row⟩⟩⟩
  obtain ⟨c,hc,⟨g⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 free root
    (fun _ e => ml.two_triangles e) (Master.small_census _ root.1 (by omega))
  exact ⟨c.rows,smallCases _ hc,⟨⟨g.f,g.inj,g.adj,g.onto,g.row⟩⟩⟩

private theorem diamond_limit (k : R.CliqueFree 4) (m : Minimal R)
    (d : R.degree x = 8) {y : Fin 67} (xy : R.Adj x y) (dy : R.degree y = 8) :
    degIn R (lights R (R.neighborFinset x)) y ≤ 1 := by
  have b := Master.small_diamond (order_free k) (minimal_iff_orderMinimal.mp m)
    x y xy ((degree_transport R x).trans d) ((degree_transport R y).trans dy)
  rw [orderCount_eq_gcount,gcount] at b
  unfold degIn
  apply le_trans (card_le_card ?_) b
  intro z hz
  obtain ⟨mem,yz⟩ := mem_filter.mp hz
  obtain ⟨xz,dz⟩ := mem_filter.mp mem
  exact Erdos151.GeneralLower.Relabel.mem_set.mpr
    ⟨(mem_neighborFinset _ _ _).mp xz,yz,(degree_transport R z).trans dz⟩

end

variable (f : Frame (toOrderGraph R) x r)

include f in
private theorem frame_length : r.length = R.degree x :=
  (f.chart (fun _ => False) [] []).size.trans (degree_transport R x)

private theorem enc_one (v : Fin r.length) : enc f {f.f v} = 2^v.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < r.length
  · let i : Fin r.length := ⟨j,h⟩
    rw [Bool.eq_iff_iff,Nat.testBit_two_pow,decide_eq_true_eq]
    change (enc f {f.f v}).testBit i.val = true ↔ _
    rw [enc_bit,mem_singleton]
    have same : f.f i = f.f v ↔ i = v := ⟨fun e => f.inj e,congrArg f.f⟩
    rw [same,Fin.ext_iff]
    have : i.val = j := rfl
    omega
  have step : 2^r.length ≤ (2^j : ℕ) := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)
  rw [Nat.testBit_eq_false_of_lt ((enc_bound f {f.f v}).trans_le step),
    Nat.testBit_eq_false_of_lt ((Nat.pow_lt_pow_right (by decide) v.isLt).trans_le step)]

private theorem enc_nonempty {A : Finset (Fin 67)} (ne : enc f A ≠ 0) : A.Nonempty := by
  by_contra empty
  apply ne
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases h : j < r.length
  · exact Bool.eq_false_iff.mpr fun e => empty ⟨_,(enc_bit f A ⟨j,h⟩).mp e⟩
  exact Nat.testBit_eq_false_of_lt ((enc_bound f A).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))

private theorem kept_row {v : Fin r.length} (a : Kept R (R.neighborFinset x) (f.f v)) :
    ∃ z, Keep r (enc f (lights R (R.neighborFinset x))) v z := by
  refine ⟨enc f a.gone,enc_bound f _,(enc_bit f _ _).mpr a.selected,?_,?_,?_⟩
  · rw [num_dec f,dec_enc f a.loss,frame_length f]
    have := a.space
    rwa [card_neighborFinset_eq_degree] at this
  · intro i j gone light edge
    obtain ⟨hj,d⟩ := mem_filter.mp ((enc_bit f _ j).mp light)
    exact (enc_bit f _ _).mpr (a.spread _ ((enc_bit f _ _).mp gone) _ hj d
      ((f.row i j).mp edge))
  · rw [← enc_one f v]
    apply cut_good f (singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr (f.adj v)))
    rw [sdiff_singleton_eq_erase]
    exact a.after

private theorem lost_row (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (small : R.edgeFinset.card ≤ 106)
    {v : Fin r.length} (a : Lost R (R.neighborFinset x) (f.f v)) :
    ∃ z, Loss r (enc f (lights R (R.neighborFinset x)))
      (enc f (large R (R.neighborFinset x))) v z := by
  let H := R.neighborFinset x
  let L := lights R H
  let T := large R H
  change Lost R H (f.f v) at a
  obtain ⟨A,s,off,bill⟩ := a
  let Z := H \ A
  have zs : Z ⊆ R.neighborFinset x := sdiff_subset
  have ls : L ⊆ R.neighborFinset x := filter_subset _ _
  have ts : T ⊆ R.neighborFinset x := filter_subset _ _
  have light : L ⊆ Z := by
    intro i hi
    obtain ⟨mem,d⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem,fun h => ?_⟩
    have p := s.pay i h
    unfold wt at p
    omega
  have atPos (i) : f.f i ∈ H := (mem_neighborFinset _ _ _).mpr (f.adj i)
  refine ⟨enc f Z,enc_bound f _,(enc_bit f _ _).mpr (mem_sdiff.mpr ⟨atPos v,off⟩),?_,?_,?_⟩
  · exact fun i hi => (enc_bit f Z i).mpr (light ((enc_bit f L i).mp hi))
  · intro i keep
    have pos := atPos i
    have mem : f.f i ∈ A := by
      by_contra no
      exact Bool.eq_false_iff.mp keep ((enc_bit f Z i).mpr (mem_sdiff.mpr ⟨pos,no⟩))
    have pay : 1 + degIn R Z (f.f i) ≤ wt R (f.f i) := s.pay _ mem
    have up := top _ (neighbors_in R x pos)
    unfold wt at pay
    rw [into_dec f,dec_enc f zs]
    split
    · omega
    next h =>
      have low : ¬10 ≤ R.degree (f.f i) :=
        fun d => h ((enc_bit f T i).mpr (mem_filter.mpr ⟨pos,d⟩))
      omega
  · have lit : lights R Z = L := by
      exact Subset.antisymm (filter_subset_filter _ zs)
        (fun i hi => mem_filter.mpr ⟨light hi,(mem_filter.mp hi).2⟩)
    have ten : Z ∩ T = large R Z := by
      ext i
      simp only [T,large,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,zs h.1,h.2⟩⟩
    have weight := weight_balance (zs.trans (neighbors_in R x)) k m top
    rw [lit] at weight
    have internal := edges_dec f (enc f Z) (enc f Z)
    rw [dec_enc f zs] at internal
    change (edges r (enc f Z) (enc f Z) : ℤ) = mass R Z at internal
    have size : H.card = r.length :=
      (card_neighborFinset_eq_degree ..).trans (frame_length f).symm
    change 120 + lossBill R H Z ≤ 2 * (R.edgeFinset.card : ℤ) at bill
    rw [lossBill,size] at bill
    change 120 + 2*r.length + 16*num r (enc f Z) + 2*num r (enc f Z &&& enc f T) ≤
      212 + 2*num r (enc f L) + edges r (enc f Z) (enc f Z)
    simp only [num_dec f,dec_and f,dec_enc f zs,dec_enc f ls,dec_enc f ts,ten]
    omega

/-- The link price, light-edge restriction and response alternatives
all hold with the masks of the actual light and ten sets. -/
theorem actual_row (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (small : R.edgeFinset.card ≤ 106)
    (lim : Envelope R 1) (hx : x ∈ sites R) :
    Row r (enc f (lights R (R.neighborFinset x))) (enc f (large R (R.neighborFinset x))) := by
  let H := R.neighborFinset x
  let L := lights R H
  let T := large R H
  have ls : L ⊆ R.neighborFinset x := filter_subset _ _
  have ts : T ⊆ R.neighborFinset x := filter_subset _ _
  have size := frame_length f
  refine ⟨enc_bound f _,enc_bound f _,?_,?_,?_,?_⟩
  · intro i light
    have d := (mem_filter.mp ((enc_bit f L i).mp light)).2
    apply Bool.eq_false_iff.mpr
    intro high
    have := (mem_filter.mp ((enc_bit f T i).mp high)).2
    omega
  · have h := weight_balance (neighbors_in R x) k m top
    rw [card_neighborFinset_eq_degree] at h
    change load R H + L.card = R.degree x + T.card at h
    have min := minimum k m hx
    have max := top x hx
    have price := (lim x hx).1
    change load R H + 2 ≤ limit94 (R.degree x) + 2*1 at price
    change r.length + num r (enc f T) ≤ num r (enc f L) +
      (if r.length = 8 then 15 else if r.length = 9 then 13 else if enc f T = 0 then 10 else 9)
    rw [num_dec f,dec_enc f ts,num_dec f,dec_enc f ls]
    rcases show R.degree x = 8 ∨ R.degree x = 9 ∨ R.degree x = 10 by omega with d|d|d
    · rw [if_pos (size.trans d)]
      norm_num [d,limit94] at price
      omega
    · rw [if_neg (by omega : r.length ≠ 8),if_pos (size.trans d)]
      norm_num [d,limit94] at price
      omega
    rw [if_neg (by omega : r.length ≠ 8),if_neg (by omega : r.length ≠ 9)]
    norm_num [d,limit94] at price
    split
    · omega
    next ne =>
      have high : load R H ≤ 7+2*1 := (lim x hx).2 d (enc_nonempty f ne)
      omega
  · intro len i light
    have d := (mem_filter.mp ((enc_bit f L i).mp light)).2
    rw [into_dec f,dec_enc f ls]
    exact diamond_limit k m (size.symm.trans len) (f.adj i) d
  · intro v
    have ok := responds67 k m (fun i hi => (top i hi).trans (by decide)) x
    rcases ok.outcomes k m (f.f v) ((mem_neighborFinset _ _ _).mpr (f.adj v)) with yes|no
    · obtain ⟨a⟩ := yes
      exact .inl (kept_row f (v := v) a)
    exact .inr (lost_row f k m top small (v := v) no)

private def RealGoal (R : SimpleGraph (Fin 67)) (x : Fin 67) : Prop :=
  let H := R.neighborFinset x
  let B := H.filter (fun y => R.degree y = 9)
  let L := lights R H
  let T := large R H
  if R.degree x = 8 then mass R H + 54 ≤ 2*cutMass R B T + 15*mass R T
  else if R.degree x = 9 then mass R H + 2*cutMass R L T ≤ 12 + 4*(T.card : ℤ)
  else mass R H + 4*(B.card : ℤ) + 15*cutMass R L T ≤ 80

private theorem real_goal (k : R.CliqueFree 4) (m : Minimal R)
    (h : Goal r (enc f (lights R (R.neighborFinset x))) (enc f (large R (R.neighborFinset x)))) :
    RealGoal R x := by
  have ls : lights R (R.neighborFinset x) ⊆ R.neighborFinset x := filter_subset _ _
  have ts : large R (R.neighborFinset x) ⊆ R.neighborFinset x := filter_subset _ _
  dsimp only [Goal] at h
  rw [frame_length f] at h
  dsimp only [RealGoal]
  split_ifs at h ⊢
  all_goals
    have g := Int.ofNat_le.mpr h
    push_cast at g
    simp only [edges_dec f,num_dec f,full_dec f,dec_nine f k m,dec_enc f ls,dec_enc f ts] at g
    exact g

/-- Apply the two finite link tables to one minimal witness. Each row
and every ordered triangle count is taken in that same graph. -/
theorem links23
    (smallCases : ∀ c ∈ Erdos151.Order67.LowerDensity.Small.cases89, Valid c.rows)
    (tenCases : ∀ c ∈ Erdos151.Order67.LowerDensity.Ten.cases10, Valid c.rows)
    {R : SimpleGraph (Fin 67)} (k : R.CliqueFree 4) (m : Minimal R)
    (q : order R = 23) (top : ∀ i ∈ sites R, R.degree i ≤ 10) (lim : Envelope R 1) :
    False := by
  have small := edge23_ceiling k m lim q top
  have local_bound (i) (hi : i ∈ sites R) : RealGoal R i := by
    obtain ⟨rows,valid,⟨g⟩⟩ := numbered smallCases tenCases k m hi (top i hi)
    exact real_goal g k m (valid _ _ (actual_row g k m top small lim hi))
  apply sum_links_93 k m q top small
  all_goals
    intro i hi d
    simpa only [RealGoal,d,if_true,if_neg (show (9 : ℕ) ≠ 8 by decide),
      if_neg (show (10 : ℕ) ≠ 8 by decide),if_neg (show (10 : ℕ) ≠ 9 by decide)]
      using local_bound i hi

end
end Erdos151.GeneralLower.Order27.Link93
