import order67_lean.master.Heavy
import order67_lean.lowerprices.Pure

/-! A pure twelve with three uncovered outsiders. The support argument
follows Order67G11PureTwelvePairs.lean. The local low-outsider accounting
specializes the private helpers from lowerprices/Pure.lean. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
variable {G : Host} {v x y a b c : V}

private theorem bare_rev {x y : V} (e : Bare G x y) : Bare G y x :=
  ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩

private theorem indep_bare (G : Host) (v : V) : Independent G (Bare G v) :=
  fun _ _ a b e => a.2 ⟨_,G.symm b.1,G.symm e⟩

private theorem anchor (pure : degree G v = bareDegree G v) (a : G.adj v x) :
    Bare G v x := by
  have z : degree (marked G) v = 0 := by have := degree_split G v; omega
  refine ⟨a,fun h => ?_⟩
  have := WitnessCore.support_iff_degree_pos.mp (show WitnessCore.support (marked G) v from ⟨x,a,h⟩)
  omega

/-- Low outsiders with exactly one bare contact, at y. -/
private def single (G : Host) (v y x : V) : Prop :=
  Pay.lowOut G v x ∧ Pay.B G v x = 1 ∧ G.adj v y ∧ Bare G x y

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

private theorem noMarks (pure : degree G v = bareDegree G v) :
    ∀ x, ¬ (marked G).adj v x := fun _ e => (anchor pure e.1).2 e.2

private theorem marked_zero (pure : degree G v = bareDegree G v) :
    Pay.highMarked G v = 0 := count_empty (fun _ a => noMarks pure _ a.1)

private theorem contact_eq (pure : degree G v = bareDegree G v) (large : 9 ≤ bareDegree G v) :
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

private theorem sum_bound (pure : degree G v = bareDegree G v) (large : 11 ≤ bareDegree G v) :
    4 * (66 - (bareDegree G v : Int)) ≤ privateContact G v + 4 * noContact G v +
      2 * Exterior41.total (fun y => (count (single G v y) : Int)) := by
  have highV : high G v := by unfold high; omega
  have eq := Pay.lowOut_eq G v
  simp only [marked_zero pure,keep,highV,not_true_eq_false,if_false] at eq
  have h := Exterior41.total_le (count_single G v)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun x y => keep (single G v y x) 1)] at h
  simp only [indicator] at h
  rw [contact_eq pure (by omega),Pay.clipBare_eq]
  change _ ≤ _ + 4 * (count (zeros G v) : Int) + _
  omega

private theorem card_pair (a b : V) (ne : a ≠ b) :
    2 ≤ count (fun x => x = a ∨ x = b) := by
  have h : count (fun x => x = a) + count (fun x => x = b) ≤ count (fun x => x = a ∨ x = b) :=
    count_disjoint_le (fun _ e => .inl e) (fun _ e => .inr e)
      (fun _ e f => ne (e.symm.trans f))
  rwa [count_singleton,count_singleton] at h

private theorem triple {S : Set67} (size : 3 ≤ count S) :
    ∃ a b c, S a ∧ S b ∧ S c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have pos : ∃ a, S a := by
    apply Classical.byContradiction
    intro h
    rw [count_empty (fun _ t => h ⟨_,t⟩)] at size
    omega
  obtain ⟨a,ha⟩ := pos
  have diff : ∃ b, S b ∧ a ≠ b := by
    apply Classical.byContradiction
    intro h
    have s : count S ≤ count (fun x => x = a) :=
      count_mono fun _ t => Eq.symm (Classical.byContradiction fun n => h ⟨_,t,n⟩)
    rw [count_singleton] at s
    omega
  obtain ⟨b,hb,n⟩ := diff
  apply Classical.byContradiction
  intro h
  have s : count S ≤ count (fun x => x = a) + count (fun x => x = b) := by
    apply count_cover_le
    intro c t
    by_cases e : a = c
    · exact .inl e.symm
    exact .inr (Eq.symm (Classical.byContradiction fun f => h ⟨a,b,c,ha,hb,t,n,e,f⟩))
  rw [count_singleton,count_singleton] at s
  omega

private theorem combine {A R : Set67} (cap : Cap G)
    (ind : Independent G A) (ok : Safe G R) (dis : ∀ x, A x → ¬ R x)
    (nob : ∀ i x, A i → R x → ¬ Bare G i x)
    (cross : ∀ i x y, A i → R x → R y → ¬ Tri G i x y) :
    count A + count R ≤ 13 := by
  apply Nat.le_trans (count_disjoint_le (U := fun x => A x ∨ R x)
    (fun _ h => Or.inl h) (fun _ h => Or.inr h) dis)
  apply cap
  constructor
  · rintro i (ai|ri) j (aj|rj) l (al|rl) t
    · exact ind i j ai aj t.1
    · exact ind i j ai aj t.1
    · exact ind l i al ai t.2.2
    · exact cross i j l ai rj rl t
    · exact ind j l aj al t.2.1
    · exact cross j l i aj rl ri t.rotate
    · exact cross l i j al ri rj t.rotate.rotate
    · exact ok.1 i ri j rj l rl t
  · rintro i (ai|ri) j (aj|rj) e
    · exact ind i j ai aj e.1
    · exact nob _ _ ai rj e
    · exact nob _ _ aj ri (bare_rev e)
    · exact ok.2 i ri j rj e

private theorem pair_safe (G : Host) (a b : V) (h : ¬ Bare G a b) :
    Safe G (fun x => x = a ∨ x = b) := by
  constructor
  · rintro _ (rfl|rfl) _ (rfl|rfl) _ (rfl|rfl) t <;>
      first | exact G.loopless _ t.1 | exact G.loopless _ t.2.1 | exact G.loopless _ t.2.2
  · rintro _ (rfl|rfl) _ (rfl|rfl) e <;>
      first | exact G.loopless _ e.1 | exact h e | exact h (bare_rev e)

private theorem zero_pair (cap : Cap G) (d : bareDegree G v = 12)
    (ha : zeros G v a) (hb : zeros G v b) (n : a ≠ b) (h : ¬ Bare G a b) :
    G.adj a b ∧ ∃ i, Bare G v i ∧ G.adj i a ∧ G.adj i b := by
  apply Classical.byContradiction
  intro no
  have bound := combine cap (indep_bare G v) (pair_safe G a b h)
    (by
      rintro _ e (rfl|rfl)
      · exact ha.2.1 e.1
      · exact hb.2.1 e.1)
    (by
      rintro i _ e (rfl|rfl) f
      · exact ha.2.2 ⟨i,e,f⟩
      · exact hb.2.2 ⟨i,e,f⟩)
    (by
      rintro i _ _ e (rfl|rfl) (rfl|rfl) t
      · exact G.loopless _ t.2.1
      · exact no ⟨t.2.1,i,e,t.1,G.symm t.2.2⟩
      · exact no ⟨G.symm t.2.1,i,e,G.symm t.2.2,t.1⟩
      · exact G.loopless _ t.2.1)
  have contrary : bareDegree G v + 2 ≤ 13 :=
    Nat.le_trans (Nat.add_le_add_left (card_pair a b n) _) bound
  omega

private theorem zero_adj (cap : Cap G) (d : bareDegree G v = 12)
    (ha : zeros G v a) (hb : zeros G v b) (n : a ≠ b) : G.adj a b := by
  by_cases e : Bare G a b
  · exact e.1
  exact (zero_pair cap d ha hb n e).1

private theorem pack {T : Set67} (h4 : K4Free G) (cap : Cap G) (d : bareDegree G v = 12)
    (e : Bare G v y) (sub : ∀ x, T x → zeros G v x) (near : ∀ x, T x → G.adj y x)
    (no : ∀ i, Bare G v i → i ≠ y → ∀ a b, T a → T b → ¬ Tri G i a b) :
    count (single G v y) + count T ≤ 2 := by
  let A := fun z => Bare G v z ∧ z ≠ y
  let R := fun x => single G v y x ∨ T x
  have size : bareDegree G v ≤ count A + count (fun z => z = y) := by
    refine count_cover_le fun z a => ?_
    by_cases h : z = y
    · exact Or.inr h
    exact Or.inl ⟨a,h⟩
  rw [count_singleton] at size
  have other : count (single G v y) + count T ≤ count R :=
    count_disjoint_le (fun _ f => Or.inl f) (fun _ f => Or.inr f)
      (fun x f t => (sub x t).2.2 ⟨y,e,bare_rev f.2.2.2⟩)
  have adj : ∀ x, R x → G.adj y x := fun x f =>
    f.elim (fun j => G.symm j.2.2.2.1) (near x)
  have ok : Safe G R := ⟨fun i a j b k c =>
    h4 y i j k (adj i a) (adj j b) (adj k c),fun i a j b f => f.2 ⟨y,adj i a,adj j b⟩⟩
  have cross : ∀ i j k, A i → R j → R k → ¬ Tri G i j k := by
    intro i j k ai rj rk t
    obtain p|p := rj
    · exact p.2.2.2.2 ⟨k,G.symm t.2.1,G.symm (adj k rk)⟩
    obtain q|q := rk
    · exact q.2.2.2.2 ⟨j,t.2.1,G.symm (near j p)⟩
    exact no i ai.1 ai.2 j k p q t
  have res := combine cap (A := A) (fun _ _ i j => indep_bare G v _ _ i.1 j.1) ok
    (by
      rintro i a (f|f)
      · exact f.1.1.2 a.1.1
      · exact (sub i f).2.1 a.1.1)
    (by
      rintro i z a (p|p) iz
      · have lt : count (fun w => w = y) < Pay.B G v z := by
          refine count_lt (fun w h => ?_) (v := i) ⟨a.1.1,bare_rev iz⟩ a.2
          subst w
          exact ⟨e.1,p.2.2.2⟩
        rw [count_singleton,p.2.1] at lt
        omega
      exact (sub z p).2.2 ⟨i,a.1,iz⟩) cross
  omega

private noncomputable def defect (G : Host) (v y : V) : Int :=
  keep (Bare G v y) 2 - count (single G v y)

private noncomputable def charge (G : Host) (v a b i : V) : Int :=
  keep (G.adj i a ∧ G.adj i b) (defect G v i)

private theorem nonneg (h4 : K4Free G) (cap : Cap G) (pure : degree G v = bareDegree G v)
    (d : bareDegree G v = 12) (i : V) : 0 ≤ defect G v i := by
  by_cases e : Bare G v i
  · have b := pack (T := fun _ => False) h4 cap d e
      (by simp) (by simp) (by simp)
    rw [defect,keep,if_pos e]
    omega
  · have z : count (single G v i) = 0 := count_empty (fun _ p => e (anchor pure p.2.2.1))
    simp [defect,keep,e,z]

private theorem pos (h4 : K4Free G) (cap : Cap G) (d : bareDegree G v = 12)
    (e : Bare G v y) (ha : zeros G v a) (ya : G.adj y a) : 1 ≤ defect G v y := by
  have res := pack (T := fun x => x = a) h4 cap d e (fun _ t => t.symm ▸ ha)
    (fun _ t => t.symm ▸ ya) (by rintro i _ _ _ _ rfl rfl t;exact G.loopless _ t.2.1)
  rw [count_singleton] at res
  rw [defect,keep,if_pos e]
  omega

private theorem charge_two (h4 : K4Free G) (cap : Cap G)
    (pure : degree G v = bareDegree G v) (d : bareDegree G v = 12)
    (ha : zeros G v a) (hb : zeros G v b) (n : a ≠ b) (ca : G.adj c a) (cb : G.adj c b) :
    2 ≤ Exterior41.total (charge G v a b) := by
  obtain ⟨_,y,e,ya,yb⟩ := zero_pair cap d ha hb n (fun f => f.2 ⟨c,ca,cb⟩)
  have lower : ∀ i, 0 ≤ charge G v a b i := by
    intro i
    unfold charge keep
    split
    · exact nonneg h4 cap pure d i
    exact Int.le_refl _
  have eq : charge G v a b y = defect G v y := if_pos ⟨ya,yb⟩
  by_cases other : ∃ i, Bare G v i ∧ i ≠ y ∧ G.adj i a ∧ G.adj i b
  · obtain ⟨i,t,ne,ia,ib⟩ := other
    have le : ∀ j, keep (j = i ∨ j = y) 1 ≤ charge G v a b j := by
      intro j
      by_cases h : j = i ∨ j = y
      · rw [keep,if_pos h]
        rcases h with rfl|rfl
        · rw [charge,keep,if_pos ⟨ia,ib⟩]
          exact pos h4 cap d t ha ia
        · rw [eq]
          exact pos h4 cap d e ha ya
      rw [keep,if_neg h] <;> exact lower _
    have sum := Exterior41.total_le le
    rw [indicator] at sum
    exact Int.le_trans (Int.ofNat_le.mpr (card_pair i y ne)) sum
  have q := pack (T := fun x => x = a ∨ x = b) h4 cap d e
    (by rintro _ (rfl|rfl); exact ha;exact hb)
    (by rintro _ (rfl|rfl); exact ya;exact yb)
    (by
      rintro i hi ne _ _ (rfl|rfl) (rfl|rfl) t
      · exact G.loopless _ t.2.1
      · exact other ⟨i,hi,ne,t.1,G.symm t.2.2⟩
      · exact other ⟨i,hi,ne,G.symm t.2.2,t.1⟩
      · exact G.loopless _ t.2.1)
  have h : count (single G v y) + 2 ≤ 2 :=
    Nat.le_trans (Nat.add_le_add_left (card_pair a b n) _) q
  have le : ∀ j, keep (j = y) 2 ≤ charge G v a b j := by
    intro j
    by_cases h' : j = y
    · subst j
      rw [keep,if_pos rfl,eq,defect,keep,if_pos e]
      omega
    rw [keep,if_neg h']
    exact lower j
  have sum := Exterior41.total_le le
  rw [total_keep,count_singleton] at sum
  exact sum

/-- Three zero-contact outsiders form a triangle. Each of its three edges
costs at least two units, and K₄-freeness prevents sharing an anchor. -/
theorem pure_three (h4 : K4Free G) (cap : Cap G) (v : V)
    (pure : degree G v = bareDegree G v) (d : bareDegree G v = 12)
    (z : noContact G v = 3) : 168 ≤ privateContact G v := by
  obtain ⟨a,b,c,ha,hb,hc,n,m,l⟩ := triple (S := zeros G v) (Nat.le_of_eq z.symm)
  have ab := zero_adj cap d ha hb n
  have ac := zero_adj cap d ha hc m
  have bc := zero_adj cap d hb hc l
  have xy := charge_two h4 cap pure d ha hb n (G.symm ac) (G.symm bc)
  have xz := charge_two h4 cap pure d ha hc m (G.symm ab) bc
  have yz := charge_two h4 cap pure d hb hc l ab ac
  have bound : ∀ i, charge G v a b i + charge G v a c i + charge G v b c i ≤
      defect G v i := by
    intro i
    have h := nonneg h4 cap pure d i
    have no := fun (ia : G.adj i a) (ib : G.adj i b) (ic : G.adj i c) =>
      h4 i a b c ia ib ic ⟨ab,bc,G.symm ac⟩
    by_cases ia : G.adj i a
    · by_cases ib : G.adj i b
      · simp [charge,keep,ia,ib,show ¬G.adj i c from no ia ib]
      · by_cases ic : G.adj i c <;> simp [charge,keep,ia,ib,ic,h]
    · by_cases ib : G.adj i b <;> by_cases ic : G.adj i c <;> simp [charge,keep,ia,ib,ic,h]
  have total := Exterior41.total_le bound
  rw [total_add,total_add] at total
  change Exterior41.total (charge G v a b) + Exterior41.total (charge G v a c) +
    Exterior41.total (charge G v b c) ≤
    Exterior41.total (fun i => keep (Bare G v i) 2 - (count (single G v i) : Int)) at total
  rw [total_sub,total_keep] at total
  have sc : count (Bare G v) = 12 := d
  rw [sc] at total
  have := sum_bound pure (by omega)
  omega

/-- The heavy rows involve only bare edges. In particular the choice of
retained sets and all marked income disappear. -/
structure PureFloors (G : Host) : Prop where
  raw : ∀ v, degree G v = bareDegree G v → 9 ≤ bareDegree G v →
    (rawFloor (bareDegree G v) (bareDegree G v) (highBare G v) : Int) ≤ 2 * Pay.rawBare G v
  clip : ∀ v, degree G v = bareDegree G v → 9 ≤ bareDegree G v → bareDegree G v ≤ 12 →
    (bareDegree G v = 11 → 2 ≤ noContact G v) →
    (bareDegree G v = 12 → 1 ≤ noContact G v ∧ noContact G v ≤ 2) →
    (clipFloor (highCount G) (bareDegree G v) (bareDegree G v) (highBare G v) : Int) ≤
      privateContact G v

private theorem clipped (h4 : K4Free G) (cap : Cap G) (rows : PureFloors G)
    (p : degree G v = bareDegree G v) (lo : 9 ≤ bareDegree G v) :
    (clipFloor (highCount G) (bareDegree G v) (bareDegree G v) (highBare G v) : Int) ≤
      privateContact G v := by
  have pos : 0 ≤ privateDeficit G v := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply Exterior41.total_le
    intro i
    unfold keep
    split <;> omega
  have hi := degree_le h4 cap v
  by_cases e : bareDegree G v = 13
  · have b := Pure.base cap p (by omega)
    rw [e,Pure.zero13 cap e] at b
    rw [e,show clipFloor (highCount G) 13 13 (highBare G v) = 186 from rfl]
    omega
  by_cases t : bareDegree G v = 12
  · have z := Pure.zero12 h4 cap t
    by_cases a : noContact G v = 3
    · rw [t,show clipFloor (highCount G) 12 12 (highBare G v) = 166 from rfl]
      have := pure_three h4 cap v p t a
      omega
    by_cases a : noContact G v = 0
    · have b := Pure.base cap p (by omega)
      rw [t,a] at b
      rw [t,show clipFloor (highCount G) 12 12 (highBare G v) = 166 from rfl]
      omega
    exact rows.clip v p lo (by omega) (by omega) (by omega)
  by_cases a : bareDegree G v = 11 ∧ noContact G v ≤ 1
  · have b := Pure.base cap p (by omega)
    rw [a.1] at b
    simp only [a.1,clipFloor,ne_eq,not_true_eq_false,if_false]
    split <;> omega
  exact rows.clip v p lo (by omega) (by omega) (by omega)

theorem heavy_residuals {r : V → Nat} (h4 : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (L : Links G r) (rows : PureFloors G) (v : V) (lo : 9 ≤ bareDegree G v) :
    0 ≤ Pay.rawResidual G (fun x => Exterior41.total (L.u x)) v ∧
    0 ≤ Pay.clipResidual G (fun x => Exterior41.total (L.u x)) v := by
  have d := degree_le h4 cap v
  have := degree_split G v
  have p : degree G v = bareDegree G v := heavy_pure h4 stop (by omega)
  have z : Exterior41.total (L.u v) = 0 :=
    (total_congr (fun y => L.off (noMarks p y))).trans total_zero
  have h : high G v := by unfold high; omega
  have a := rows.raw v p lo
  have b := clipped h4 cap rows p lo
  rw [contact_eq p lo] at b
  unfold Pay.rawResidual Pay.clipResidual Pay.rawSupply Pay.clipSupply
  simp only [p,z,keep,h,if_true,marked_zero p]
  change (rawFloor _ _ (Pay.highBare G v) : Int) ≤ _ at a
  change (clipFloor _ _ _ (Pay.highBare G v) : Int) ≤ _ at b
  omega

/-- Degree-eleven lifts still needed after charging the clipped rows.
The cases with contact 146 require at least seven high bare neighbours. -/
structure PureEleven (G : Host) : Prop where
  at146 : ∀ v, degree G v = bareDegree G v → bareDegree G v = 11 →
    6 ≤ noContact G v → noContact G v ≤ 8 → 7 ≤ highBare G v →
    privateDeficit G v ≤ 2 * noContact G v - 4 → privateContact G v ≠ 146
  at148 : ∀ v, degree G v = bareDegree G v → bareDegree G v = 11 →
    7 ≤ noContact G v → noContact G v ≤ 8 →
    privateDeficit G v ≤ 2 * noContact G v - 3 → privateContact G v ≠ 148

private theorem low_eleven {k : V → Nat} (L : Links G k)
    (floor : Pay.Floors G (fun x => Exterior41.total (L.u x)))
    (pure : degree G v = bareDegree G v) (d : bareDegree G v = 11) :
    146 ≤ privateContact G v ∧
    (highBare G v ≤ 6 → 148 ≤ privateContact G v) ∧
    privateContact G v % 2 = 0 := by
  have z : Exterior41.total (L.u v) = 0 :=
    (total_congr (fun y => L.off (noMarks pure y))).trans total_zero
  have h : high G v := by unfold high; omega
  have lo := floor.heavyClip v (by omega)
  unfold Pay.clipResidual Pay.clipSupply at lo
  simp only [pure,z,keep,h,if_true,marked_zero pure] at lo
  rw [contact_eq pure (by omega)]
  change _ - (clipFloor _ _ _ (Pay.highBare G v) : Int) ≥ _ at lo
  simp only [d,clipFloor,ne_eq,not_true_eq_false,if_false] at lo
  change _ ∧ (Pay.highBare G v ≤ 6 → _) ∧ _
  split at lo <;> omega

theorem pure_lifts {k : V → Nat} (h4 : K4Free G) (cap : Cap G) (L : Links G k)
    (floor : Pay.Floors G (fun x => Exterior41.total (L.u x)))
    (rest : PureEleven G) : Pure.Lifts G := by
  have basic (v : V) (p : degree G v = bareDegree G v) (d : bareDegree G v = 11)
      (lo : 6 ≤ noContact G v) : 148 ≤ privateContact G v := by
    obtain ⟨m,t,even⟩ := low_eleven L floor p d
    have b := Pure.base cap p (by omega)
    rw [d] at b
    by_cases h : highBare G v ≤ 6
    · exact t h
    by_cases e : privateContact G v = 146
    · exact (rest.at146 v p d lo (Pure.zero11 h4 cap d) (by omega) (by omega) e).elim
    omega
  refine ⟨fun v p d h => basic v p d (by omega),?_,pure_three h4 cap⟩
  intro v p d lo
  have m := basic v p d (by omega)
  have even := (low_eleven L floor p d).2.2
  have b := Pure.base cap p (by omega)
  rw [d] at b
  by_cases e : privateContact G v = 148
  · exact (rest.at148 v p d lo (Pure.zero11 h4 cap d) (by omega) e).elim
  omega

end Erdos151.Order67.Master
