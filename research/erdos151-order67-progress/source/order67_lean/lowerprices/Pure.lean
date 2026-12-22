import order67_lean.lowerprices.UnitsCover
import order67_lean.lowerprices.Columns
import order67_lean.lowerprices.Domain

/-! Pure-root rows in Order67Lower.private. The contact statements below
are unpriced. All linear combinations and rate checks use signed integers. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical

/-- Only nonzero lower-bound prices are stored. z is the minimum of
den*C − num*D in the original private-root enumeration. -/
def allowed (p : Key) (i : PrivateRate) : Bool :=
  let row := fun (d n : Nat) (z : Int) => i.den == d && i.num == n && i.z == z
  p.pure && decide (0 < i.price) &&
    ((p.b == 11 && (row 1 2 122 || row 3 1 (if p.t ≤ 6 then 435 else 432) ||
      row 2 1 286 || row 1 1 136)) ||
     (p.b == 12 && (row 1 2 156 || row 1 1 162)) ||
     (p.b == 13 && row 1 2 186))

def PrivOK (c : Book) : Prop :=
  ∀ p ∈ groups, ∀ i ∈ (c.rates p).priv, allowed p i = true

noncomputable def noContact (G : Host) (v : V) : Nat :=
  count fun x => x ≠ v ∧ ¬ G.adj v x ∧ ¬ ∃ y, Bare G v y ∧ Bare G y x

/-- For a pure high root, only bare neighbours contribute. -/
noncomputable def privateContact (G : Host) (v : V) : Int :=
  4 * ((highCount G : Int) - highBare G v - 1) +
    Exterior41.total fun y => keep (Bare G v y) (2 * ((bareDegree G y : Int) - highBare G y))

noncomputable def privateDeficit (G : Host) (v : V) : Int :=
  Exterior41.total fun y => keep (Bare G v y)
    (max 0 (14 - (bareDegree G v : Int) - bareDegree G y + highBare G y))

/-- Graph lemmas about one pure root, with the same zero outsiders and
deficit in every estimate. -/
structure PrivateRoot (G : Host) (v : V) : Prop where
  base : 4 * (66 - (bareDegree G v : Int)) -
    2 * bareDegree G v * (14 - (bareDegree G v : Int)) +
    2 * privateDeficit G v - 4 * noContact G v ≤ privateContact G v
  zero11 : bareDegree G v = 11 → noContact G v ≤ 8
  floor11 : bareDegree G v = 11 → 146 ≤ privateContact G v
  lift11 : bareDegree G v = 11 → highBare G v ≤ 6 ∨ 6 ≤ noContact G v →
    148 ≤ privateContact G v
  seven11 : bareDegree G v = 11 → 7 ≤ noContact G v → 150 ≤ privateContact G v
  zero12 : bareDegree G v = 12 → noContact G v ≤ 3
  floor12 : bareDegree G v = 12 → 166 ≤ privateContact G v
  lift12 : bareDegree G v = 12 → noContact G v = 3 → 168 ≤ privateContact G v
  zero13 : bareDegree G v = 13 → noContact G v = 0

def PureRows (G : Host) : Prop :=
  ∀ v, degree G v = bareDegree G v → 11 ≤ bareDegree G v → PrivateRoot G v

variable {G : Host} {c : Book}

private theorem one_bound (pr : PureRows G) (v : V) (i : PrivateRate)
    (ok : allowed (key G v) i = true) :
    i.z + (i.num : Int) * privateDeficit G v ≤ (i.den : Int) * privateContact G v := by
  simp only [allowed,key,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨pure,_⟩,branches⟩ := ok
  have large : 11 ≤ bareDegree G v := by
    rcases branches with ((⟨e,_⟩|⟨e,_⟩)|⟨e,_⟩) <;> omega
  have h := pr v pure large
  have base := h.base
  rcases branches with ((⟨b,q⟩|⟨b,q⟩)|⟨b,q⟩)
  · have z := h.zero11 b
    have f := h.floor11 b
    have u := h.lift11 b
    have w := h.seven11 b
    rw [b] at base
    rcases q with (((⟨⟨d,n⟩,r⟩|⟨⟨d,n⟩,r⟩)|⟨⟨d,n⟩,r⟩)|⟨⟨d,n⟩,r⟩) <;>
      rw [d,n,r] <;> omega
  · have z := h.zero12 b
    have f := h.floor12 b
    have u := h.lift12 b
    rw [b] at base
    rcases q with (⟨⟨d,n⟩,r⟩|⟨⟨d,n⟩,r⟩) <;> rw [d,n,r] <;> omega
  · have z := h.zero13 b
    rw [b] at base
    obtain ⟨⟨d,n⟩,r⟩ := q
    rw [d,n,r]
    omega

private theorem aggregate (v : V) (i : PrivateRate) :
    privateV (highCount G) (key G v) i +
      Exterior41.total (fun y => keep (Bare G v y) (privateB (key G v) (key G y) i)) =
    (i.den : Int) * privateContact G v - i.z - (i.num : Int) * privateDeficit G v := by
  unfold privateContact privateDeficit privateV
  rw [Int.mul_add,← Int.mul_assoc,← total_mul,← total_mul]
  have eq :
      Exterior41.total (fun y => keep (Bare G v y) (privateB (key G v) (key G y) i)) =
      Exterior41.total (fun y => (i.den : Int) * keep (Bare G v y)
        (2 * ((bareDegree G y : Int) - highBare G y))) -
      Exterior41.total (fun y => (i.num : Int) * keep (Bare G v y)
        (max 0 (14 - (bareDegree G v : Int) - bareDegree G y + highBare G y))) := by
    rw [← total_sub]
    apply total_congr
    intro y
    by_cases e : Bare G v y <;> simp [keep,e,privateB,key,Int.mul_assoc]
    exact Int.mul_left_comm _ _ _
  rw [eq]
  simp only [key]
  omega

private theorem many_bound (pr : PureRows G) (v : V) (r : List PrivateRate)
    (ok : ∀ i ∈ r, allowed (key G v) i = true) :
    0 ≤ (r.map fun i => (i.price : Int) * privateV (highCount G) (key G v) i).sum +
      Exterior41.total (fun y => keep (Bare G v y)
        ((r.map fun i => (i.price : Int) * privateB (key G v) (key G y) i).sum)) := by
  induction r with
  | nil => simp [keep]
  | cons i is ih =>
    have nonneg := one_bound pr v i (ok i (List.mem_cons_self ..))
    have one : 0 ≤ (i.price : Int) *
        (privateV (highCount G) (key G v) i +
          Exterior41.total (fun y => keep (Bare G v y) (privateB (key G v) (key G y) i))) := by
      rw [aggregate]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    rw [Int.mul_add,← total_mul] at one
    have rest := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    have add (P : Prop) (a b : Int) :
        keep P ((i.price : Int) * a + b) = (i.price : Int) * keep P a + keep P b := by
      by_cases h : P <;> simp [keep,h]
    simp only [List.map_cons,List.sum_cons,add,total_add]
    omega

theorem private_bound (pr : PureRows G) (ok : PrivOK c) (v : V) (hv : key G v ∈ groups) :
    0 ≤ ps (c.rates (key G v)) (privateV (highCount G) (key G v)) +
      Exterior41.total (fun y => keep (Bare G v y)
        (ps (c.rates (key G v)) (privateB (key G v) (key G y)))) :=
  many_bound pr v _ (ok _ hv)

namespace Pure
variable {S : Set67} {v x : V}
private theorem bare_rev {x y : V} (e : Bare G x y) : Bare G y x :=
  ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩

private theorem indep_bare (G : Host) (v : V) : Independent G (Bare G v) :=
  fun _ _ a b e => a.2 ⟨_,G.symm b.1,G.symm e⟩

private theorem join {A U : Set67} (cap : Cap G)
    (a : Independent G A) (u : Independent G U) (dis : ∀ y, A y → ¬ U y)
    (cross : ∀ y z, A y → U z → ¬ Bare G y z) : count A + count U ≤ 13 := by
  apply Nat.le_trans (count_disjoint_le (U := fun x => A x ∨ U x)
    (fun _ h => Or.inl h) (fun _ h => Or.inr h) dis)
  apply cap
  constructor
  · rintro i (ai|ui) j (aj|uj) l (al|ul) t
    · exact a i j ai aj t.1
    · exact a i j ai aj t.1
    · exact a l i al ai t.2.2
    · exact u j l uj ul t.2.1
    · exact a j l aj al t.2.1
    · exact u l i ul ui t.2.2
    · exact u i j ui uj t.1
    · exact u i j ui uj t.1
  · rintro i (ai|ui) j (aj|uj) e
    · exact a i j ai aj e.1
    · exact cross _ _ ai uj e
    · exact cross _ _ aj ui (bare_rev e)
    · exact u i j ui uj e.1

def zeros (G : Host) (v : V) : Set67 :=
  fun x => x ≠ v ∧ ¬ G.adj v x ∧ ¬ ∃ y, Bare G v y ∧ Bare G y x

private def bounded (G : Host) (S : Set67) (n : Nat) : Prop :=
  ∀ U, (∀ x, U x → S x) → Independent G U → count U ≤ n

private theorem zeroBound (cap : Cap G) (v : V) :
    bounded G (zeros G v) (13 - bareDegree G v) := by
  intro U sub ind
  have j := join cap (indep_bare G v) ind
    (fun y e u => (sub y u).2.1 e.1)
    (fun y z a u e => (sub z u).2.2 ⟨_,a,e⟩)
  unfold bareDegree
  omega

private def anti (G : Host) (S : Set67) (x : V) : Set67 :=
  fun y => S y ∧ y ≠ x ∧ ¬ G.adj x y

private theorem splitSize (G : Host) (S : Set67) (x : V) :
    count S ≤ 1 + into G S x + count (anti G S x) := by
  let T := fun y => y = x ∨ (S y ∧ G.adj x y)
  have left : count T ≤ count (fun y => y = x) + into G S x := count_cover_le fun _ h => h
  have right : count S ≤ count T + count (anti G S x) := by
    apply count_cover_le
    intro y sy
    by_cases e : y = x
    · exact Or.inl (Or.inl e)
    by_cases a : G.adj x y
    · exact Or.inl (Or.inr ⟨sy,a⟩)
    exact Or.inr ⟨sy,e,a⟩
  rw [count_singleton] at left
  omega

private theorem antiBound {n : Nat} (h : bounded G S (n+1)) (sx : S x) :
    bounded G (anti G S x) n := by
  intro U sub ind
  let T := fun y => y = x ∨ U y
  have big : count U < count T :=
    count_lt (fun _ a => Or.inr a) (Or.inl rfl : T x) (fun u => (sub x u).2.1 rfl)
  have sm : count T ≤ n + 1 := by
    apply h
    · rintro y (rfl|u)
      · exact sx
      exact (sub y u).1
    · rintro y z (rfl|a) (rfl|b) e
      · exact G.loopless _ e
      · exact (sub z b).2.2 e
      · exact (sub y a).2.2 (G.symm e)
      · exact ind _ _ a b e
  omega

private theorem empty (h : bounded G S 0) : count S = 0 := by
  apply count_empty
  intro x sx
  have a := h (fun y => y = x) (fun _ e => e.symm ▸ sx)
    (by rintro i j rfl rfl; exact G.loopless _)
  rw [count_singleton] at a
  omega

private theorem tfBound {n m : Nat} (b : bounded G S n)
    (tf : WitnessCore.TriangleFreeOn G S)
    (sub : ∀ x, S x → count (anti G S x) ≤ m) :
    count S ≤ 1+n+m := by
  by_cases has : ∃ x, S x
  · obtain ⟨x,sx⟩ := has
    have a : into G S x ≤ n := b _ (fun _ h => h.1)
      (fun y t sy st edge => tf x y t sx sy.1 st.1 ⟨sy.2,edge,G.symm st.2⟩)
    have := sub x sx
    have := splitSize G S x
    omega
  · rw [count_empty (fun x sx => has ⟨x,sx⟩)]
    omega

private theorem tfOne (b : bounded G S 1) (tf : WitnessCore.TriangleFreeOn G S) :
    count S ≤ 2 := tfBound (m := 0) b tf (fun _ sx => Nat.le_of_eq (empty (antiBound b sx)))

private theorem tfTwo (b : bounded G S 2) (tf : WitnessCore.TriangleFreeOn G S) :
    count S ≤ 5 := tfBound (m := 2) b tf (fun _ sx =>
      tfOne (antiBound b sx) (fun i j l ai aj al => tf i j l ai.1 aj.1 al.1))

private theorem fourOne (h4 : K4Free G) (b : bounded G S 1) : count S ≤ 3 := by
  by_cases has : ∃ x, S x
  · obtain ⟨x,sx⟩ := has
    have a : into G S x ≤ 2 := tfOne
      (S := fun y => S y ∧ G.adj x y)
      (fun U sub => b U fun y h => (sub y h).1)
      (fun i j l ai aj al => h4 x i j l ai.2 aj.2 al.2)
    have := empty (antiBound b sx)
    have := splitSize G S x
    omega
  · rw [count_empty (fun x sx => has ⟨x,sx⟩)]
    omega

/-- In an exceptional nine-set every induced degree would be five,
contradicting the even sum of degrees. -/
private theorem fourTwo (h4 : K4Free G) (b : bounded G S 2) : count S ≤ 8 := by
  apply Nat.le_of_not_gt
  intro big
  have val (x) (sx : S x) : count S = 9 ∧ into G S x = 5 := by
    have a : into G S x ≤ 5 := tfTwo
      (S := fun y => S y ∧ G.adj x y)
      (fun U sub => b U fun y h => (sub y h).1)
      (fun i j l ai aj al => h4 x i j l ai.2 aj.2 al.2)
    have := fourOne h4 (antiBound b sx)
    have := splitSize G S x
    omega
  have eq : twice (cut G S) = count S * (5:Int) := by
    rw [← sum_degree,← total_keep]
    apply total_congr
    intro x
    by_cases sx : S x
    · rw [inside_degree sx,(val x sx).2]
      simp [keep,sx]
    · have z : degree (cut G S) x = 0 := count_empty fun _ a => sx a.2.1
      simp [z,keep,sx]
  have ex : ∃ x, S x := by
    apply Classical.byContradiction
    intro none
    have := count_empty (S := S) fun x a => none ⟨x,a⟩
    omega
  obtain ⟨x,sx⟩ := ex
  rw [twice_edges,(val x sx).1] at eq
  omega

theorem zero11 (h4 : K4Free G) (cap : Cap G) (b : bareDegree G v = 11) :
    noContact G v ≤ 8 := by
  have bound := zeroBound cap v
  rw [b] at bound
  exact fourTwo h4 bound

theorem zero12 (h4 : K4Free G) (cap : Cap G) (b : bareDegree G v = 12) :
    noContact G v ≤ 3 := by
  have bound := zeroBound cap v
  rw [b] at bound
  exact fourOne h4 bound

theorem zero13 (cap : Cap G) (b : bareDegree G v = 13) :
    noContact G v = 0 := by
  have bound := zeroBound cap v
  rw [b] at bound
  exact empty bound


private theorem anchor (pure : degree G v = bareDegree G v) (a : G.adj v x) :
    Bare G v x := by
  have z : degree (marked G) v = 0 := by have := degree_split G v; omega
  refine ⟨a,fun h => ?_⟩
  have := WitnessCore.support_iff_degree_pos.mp (show WitnessCore.support (marked G) v from ⟨x,a,h⟩)
  omega

/-- Low outsiders with exactly one bare contact, at y. -/
private def single (G : Host) (v y x : V) : Prop :=
  Pay.lowOut G v x ∧ Pay.B G v x = 1 ∧ G.adj v y ∧ Bare G x y

private theorem single_bound (cap : Cap G) {y : V} (e : Bare G v y) :
    (count (single G v y) : Int) ≤ 14 - (bareDegree G v : Int) ∧
    (count (single G v y) : Int) ≤ (bareDegree G y : Int) - highBare G y := by
  let A := fun z => Bare G v z ∧ z ≠ y
  have size : bareDegree G v ≤ count A + count (fun z => z = y) := by
    refine count_cover_le fun z a => ?_
    by_cases h : z = y
    · exact Or.inr h
    · exact Or.inl ⟨a,h⟩
  rw [count_singleton] at size
  have ind : Independent G A := fun _ _ a b => indep_bare G v _ _ a.1 b.1
  have privateInd : Independent G (single G v y) :=
    fun _ _ a b => indep_bare G y _ _ (bare_rev a.2.2.2) (bare_rev b.2.2.2)
  have pay := join cap ind privateInd (fun _ a b => b.1.1.2 a.1.1) (by
    intro z x az sx zx
    have lt : count (fun w => w = y) < Pay.B G v x := by
      refine count_lt (fun w h => ?_) (v := z) ⟨az.1.1,bare_rev zx⟩ az.2
      subst w
      exact ⟨e.1,sx.2.2.2⟩
    rw [count_singleton,sx.2.1] at lt
    omega)
  have spare : count (single G v y) + highBare G y ≤ bareDegree G y :=
    count_disjoint_le (fun _ a => bare_rev a.2.2.2) (fun _ b => b.1)
      (fun _ a b => a.1.2 b.2)
  omega

private theorem sum_single (cap : Cap G) (pure : degree G v = bareDegree G v) :
    Exterior41.total (fun y => (count (single G v y) : Int)) + privateDeficit G v ≤
      (bareDegree G v : Int) * (14 - (bareDegree G v : Int)) := by
  change _ ≤ (count (Bare G v) : Int) * _
  unfold privateDeficit
  rw [← total_add,← total_keep]
  apply Exterior41.total_le
  intro y
  by_cases e : Bare G v y
  · have pay := single_bound cap e
    simp only [keep,e,if_true]
    omega
  · have z : count (single G v y) = 0 := count_empty (fun _ sx => e (anchor pure sx.2.2.1))
    simp [keep,e,z]

private theorem count_single (G : Host) (v x : V) :
    keep (Pay.lowOut G v x) 4 ≤
      4 * keep (zeros G v x) 1 + 2 * keep (Pay.lowOut G v x) (Pay.B G v x : Int) +
      2 * Exterior41.total (fun y => keep (single G v y x) 1) := by
  rw [indicator]
  by_cases o : Pay.lowOut G v x
  · by_cases b : Pay.B G v x = 0
    · have z : zeros G v x := by
        refine ⟨o.1.1,o.1.2,?_⟩
        rintro ⟨y,a,t⟩
        have le : count (fun z => z = y) ≤ Pay.B G v x := by
          apply count_mono
          rintro _ rfl
          exact ⟨a.1,bare_rev t⟩
        rw [count_singleton,b] at le
        omega
      simp [keep,o,z,b]; omega
    by_cases c : Pay.B G v x = 1
    · have enough : Pay.B G v x ≤ count (fun y => single G v y x) :=
        count_mono (fun _ h => ⟨o,c,h⟩)
      rw [c] at enough ⊢
      simp only [keep,o,if_true]
      have mul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr enough) (show (0:Int) ≤ 2 by decide)
      simp only [Int.natCast_one] at mul ⊢
      split <;> apply Int.le_trans _ (Int.add_le_add_left mul _) <;> decide
    simp only [keep,o,if_true]
    split <;> omega
  simp only [keep,o,if_false]
  split <;> omega

private theorem low_contacts (cap : Cap G) (pure : degree G v = bareDegree G v) :
    (count (Pay.lowOut G v) : Int) * 4 + 2 * privateDeficit G v ≤
    4 * noContact G v + 2 * Pay.clipBare G v +
      2 * ((bareDegree G v : Int) * (14 - (bareDegree G v : Int))) := by
  have h := Exterior41.total_le (count_single G v)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun x y => keep (single G v y x) 1)] at h
  simp only [indicator] at h
  have sum := sum_single cap pure
  change _ ≤ 4 * (count (zeros G v) : Int) + _ + _
  rw [Pay.clipBare_eq]
  omega

private theorem noMarks (pure : degree G v = bareDegree G v) :
    ∀ x, ¬ (marked G).adj v x := fun _ e => (anchor pure e.1).2 e.2

private theorem marked_zero (pure : degree G v = bareDegree G v) :
    Pay.highMarked G v = 0 := count_empty (fun _ a => noMarks pure _ a.1)

private theorem contact_eq (pure : degree G v = bareDegree G v) (large : 11 ≤ bareDegree G v) :
    privateContact G v =
      4 * ((highCount G : Int) - Pay.highBare G v - 1) + 2 * Pay.clipBare G v := by
  have h : high G v := by unfold high; omega
  unfold privateContact Pay.clipBare
  rw [← total_mul]
  apply congrArg (fun q : Int => 4 * ((highCount G : Int) - highBare G v - 1) + q)
  apply total_congr
  intro y
  by_cases e : G.adj v y
  · simp only [keep,h,e,anchor pure e,not_true_eq_false,and_false,if_false,if_true,Int.sub_zero]; rfl
  · simp [keep,e,show ¬ Bare G v y from fun b => e b.1]

theorem base (cap : Cap G) (pure : degree G v = bareDegree G v)
    (large : 11 ≤ bareDegree G v) :
    4 * (66 - (bareDegree G v : Int)) -
      2 * bareDegree G v * (14 - (bareDegree G v : Int)) +
      2 * privateDeficit G v - 4 * noContact G v ≤ privateContact G v := by
  have h : high G v := by unfold high; omega
  have eq := Pay.lowOut_eq G v
  simp only [marked_zero pure,keep,h,not_true_eq_false,if_false] at eq
  have low := low_contacts cap pure
  rw [contact_eq pure large,Int.mul_assoc 2]
  omega

private theorem clip {k : V → Nat} (L : Links G k)
    (floor : Pay.Floors G (fun x => Exterior41.total (L.u x)))
    (pure : degree G v = bareDegree G v) (large : 11 ≤ bareDegree G v) :
    (clipFloor (highCount G) (bareDegree G v) (bareDegree G v) (highBare G v) : Int) ≤
      privateContact G v := by
  have z : Exterior41.total (L.u v) = 0 :=
    (total_congr (fun y => L.off (noMarks pure y))).trans total_zero
  have h : high G v := by unfold high; omega
  have lo := floor.heavyClip v (by omega)
  unfold Pay.clipResidual Pay.clipSupply at lo
  simp only [pure,z,keep,h,if_true,marked_zero pure] at lo
  rw [contact_eq pure large]
  change (clipFloor _ _ _ (Pay.highBare G v) : Int) ≤ _
  omega

/-- The remaining local lifts at unusually many uncovered outsiders.
The ordinary floors follow from the same clipped rows as the repair proof. -/
structure Lifts (G : Host) : Prop where
  six : ∀ v, degree G v = bareDegree G v → bareDegree G v = 11 →
    noContact G v = 6 → 148 ≤ privateContact G v
  seven : ∀ v, degree G v = bareDegree G v → bareDegree G v = 11 →
    7 ≤ noContact G v → 150 ≤ privateContact G v
  three : ∀ v, degree G v = bareDegree G v → bareDegree G v = 12 →
    noContact G v = 3 → 168 ≤ privateContact G v

theorem of_lifts {k : V → Nat} (h4 : K4Free G) (cap : Cap G) (L : Links G k)
    (floor : Pay.Floors G (fun x => Exterior41.total (L.u x))) (lift : Lifts G) :
    PureRows G := by
  intro v pure large
  have c := clip L floor pure large
  refine ⟨base cap pure large,zero11 h4 cap,?_,?_,lift.seven v pure,zero12 h4 cap,
    ?_,lift.three v pure,zero13 cap⟩
  · intro b
    simp only [b,clipFloor,ne_eq,not_true_eq_false,if_false] at c
    split at c <;> omega
  · intro b t
    by_cases a : highBare G v ≤ 6
    · simpa [clipFloor,b,a] using c
    by_cases m : noContact G v = 6
    · exact lift.six v pure b m
    have := lift.seven v pure b (by omega)
    omega
  · intro b
    simpa [clipFloor,b] using c

end Pure
end Erdos151.Order67.LowerPrices
