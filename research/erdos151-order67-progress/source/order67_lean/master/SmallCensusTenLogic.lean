import order67_lean.master.SmallCensusTenCheck

/-! Soundness of ten-link branching. Choose a permutation maximising
the binary upper triangle. A rejected branch would strictly improve
that quantity. Every accepted leaf gives the full matrix, including
the permutation needed by the price table. -/
namespace Erdos151.Order67.Master
open Reduction
open LowerDensity.Ten (Case cases10)
open TenTree
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def ix (i j : I) := 10*i.val+j.val

private theorem index_eq {i j u v : I} (e : ix i j = ix u v) : i = u ∧ j = v := by
  unfold ix at e
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private theorem gather_bit (f : I → Nat) (q : Nat) :
    (gather f).testBit q = true ↔ ∃ i, (f i).testBit q = true := by
  simp only [gather,Nat.testBit_or,Bool.or_eq_true,I,Fin.exists_fin_succ,Fin.exists_fin_zero]
  simp only [or_assoc,or_false]
  rfl

private theorem row_bit (q : Nat) : row.testBit q = true ↔ ∃ i : I, 10*i.val = q := by
  simp only [row,gather_bit,Nat.testBit_two_pow,decide_eq_true_eq]

private theorem ones_bit (q : Nat) : ones.testBit q = decide (q < 10) :=
  Nat.testBit_two_pow_sub_one 10 q

private theorem gathered_bit (f : I → Nat) (i j : I) :
    pair (gather fun a => ((f a &&& ones) <<< (10*a.val))) i j = true ↔
      (f i).testBit j.val = true := by
  simp only [pair,gather_bit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_and,ones_bit]
  constructor
  · rintro ⟨a,la,t,lt⟩
    have e : i = a := Fin.ext (by omega)
    subst a
    simpa using t
  intro t
  exact ⟨i,by omega,by simpa using t,by simp⟩

private theorem shuffled (x w : Nat) (i j : I) :
    pair (shuffle x w) i j = true ↔ pair x (src w i) (src w j) = true := by
  let z := gather fun a => ((x >>> (10*(src w a).val)) &&& ones) <<< (10*a.val)
  have at_z (j : I) : z.testBit (10*i.val+j.val) = true ↔
      x.testBit (10*(src w i).val+j.val) = true := by
    change pair (gather fun a => ((x >>> (10*(src w a).val)) &&& ones) <<< (10*a.val)) i j = true ↔ _
    rw [gathered_bit (fun a => x >>> (10*(src w a).val)) i j,Nat.testBit_shiftRight]
  change pair (gather fun b => ((z >>> (src w b).val) &&& row) <<< b.val) i j = true ↔ _
  simp only [pair,gather_bit,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq,row_bit]
  constructor
  · rintro ⟨a,ha,t,b,hb⟩
    have eq := index_eq (i:=i) (j:=j) (u:=b) (v:=a) (by unfold ix; omega)
    obtain ⟨rfl,rfl⟩ := eq
    apply (at_z _).mp
    convert t using 1
    congr 1
    omega
  intro t
  refine ⟨j,by omega,?_,i,by omega⟩
  convert (at_z (src w j)).mpr t using 1
  congr 1
  omega

private theorem full_perm {p : Nat} (h : full p = true) : Function.Surjective (src p) := by
  intro i
  have t := congrArg (fun z : Nat => z.testBit i.val) (beq_iff_eq.mp h)
  rw [ones_bit,decide_eq_true i.isLt] at t
  obtain ⟨j,m⟩ := (gather_bit _ _).mp t
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at m
  exact ⟨j,Fin.ext m⟩

private theorem upper_ix {q : Nat} (h : upper.testBit q = true) : ∃ i j, q = ix i j := by
  simp only [upper,gather_bit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    ones_bit,Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at h
  obtain ⟨i,h,t⟩ := h
  have small : q - 10*i.val < 10 := by
    apply Classical.byContradiction
    intro e
    simp [e,show ¬ q - 10*i.val < i.val+1 by omega] at t
  exact ⟨i,⟨_,small⟩,by simp [ix]; omega⟩

private noncomputable def enc (f : I → I → Prop) : Nat := by
  exact upper &&& gather fun i => gather fun j => if f i j then 2^(ix i j) else 0

private theorem enc_bit {f : I → I → Prop} {i j : I} :
    (enc f).testBit (ix i j) = true ↔ upper.testBit (ix i j) = true ∧ f i j := by
  simp only [enc,Nat.testBit_and,Bool.and_eq_true,gather_bit]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,h⟩
    split at h
    · obtain ⟨rfl,rfl⟩ := index_eq (of_decide_eq_true (by rwa [Nat.testBit_two_pow] at h) :
        ix a b = ix i j)
      assumption
    · simp at h
  · exact fun h => ⟨i,j,by simp [h]⟩

private theorem extend {b : Nat} {i j : I} {P : I → I → Prop}
    (old : ∀ x y, pair b x y = true → P x y)
    (p : P i j) (q : P j i) : ∀ x y, pair (put b i j) x y = true → P x y := by
  intro x y h
  simp only [pair,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact old x y h
  · obtain ⟨rfl,rfl⟩ := index_eq (show ix i j = ix x y from h)
    exact p
  · obtain ⟨rfl,rfl⟩ := index_eq (show ix j i = ix x y from h)
    exact q

private theorem cut_inside (s : Nat) (i j : I) (e : s.testBit i.val = s.testBit j.val) :
    pair (cut s) i j = true := by
  rw [pair,cut,gather_bit]
  refine ⟨i,?_⟩
  rw [Nat.testBit_shiftLeft]
  simp only [Nat.add_sub_cancel_left,decide_eq_true (by omega : 10*i.val ≤ 10*i.val+j.val),
    Bool.true_and]
  rw [e]
  cases eq : s.testBit j.val <;> simp [Nat.testBit_xor,eq,ones_bit]

private theorem packed_limit (c : Case) (q : Nat) (hq : 100 ≤ q) :
    (pack c).testBit q = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [pack,gather_bit,Nat.testBit_shiftLeft,Nat.testBit_and,ones_bit,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,_,t⟩ := h
  omega

private def rowsCode (cs : List Case) := cs.foldr (fun c n => pack c ||| (n <<< 100)) 0

private theorem rows_bit (cs : List Case) (k q : Nat) (hk : k < cs.length) (hq : q < 100) :
    (rowsCode cs).testBit (100*k+q) = (pack cs[k]).testBit q := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    change (pack c ||| (rowsCode cs <<< 100)).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    cases k with
    | zero => simp [show ¬ 100 ≤ q by omega]
    | succ k =>
      have step : 100*(k+1)+q-100 = 100*k+q := by omega
      rw [packed_limit _ _ (by omega),Bool.false_or,decide_eq_true (by omega),
        Bool.true_and,step,ih k (by simpa using hk)]
      rfl

private theorem atlas_row {k : Nat} (hk : k < 882) :
    ∃ c ∈ cases10, ∃ h : c.rows.length = 10, ∀ i j : I,
      pair (atRow atlas k) i j = (c.rows.get (Fin.cast h.symm i)).testBit j.val := by
  have len : cases10.length = 882 := by decide +kernel
  have good : cases10.all (fun c => c.rows.length == 10) = true := by decide +kernel
  have lt : k < cases10.length := by omega
  let c := cases10[k]
  have mem : c ∈ cases10 := List.getElem_mem lt
  have size := beq_iff_eq.mp (List.all_eq_true.mp good c mem)
  refine ⟨c,mem,size,?_⟩
  intro i j
  have q : 10*i.val+j.val < 100 := by omega
  rw [pair,atRow,Nat.testBit_and,grid,Nat.testBit_two_pow_sub_one,
    decide_eq_true q,Bool.and_true,Nat.testBit_shiftRight]
  change (rowsCode cases10).testBit _ = _
  rw [rows_bit cases10 k _ lt q]
  apply Bool.eq_iff_iff.mpr
  change pair (pack c) i j = true ↔ _
  rw [pack,gathered_bit (fun u => c.rows[u.val]?.getD 0) i j]
  rw [List.getElem?_eq_getElem (show i.val < c.rows.length by omega)]
  rfl

private noncomputable def measure (L : Graph I) (e : Equiv.Perm I) :=
  enc (fun i j => L.adj (e i) (e j))

private theorem walk (L : Graph I) (sh : LowerDensity.Ten.Shape L) (e : Equiv.Perm I)
    (best : ∀ f, measure L f ≤ measure L e) (t : Plan) {y n : Nat}
    (yes : ∀ i j, pair y i j = true → L.adj (e i) (e j))
    (no : ∀ i j, pair n i j = true → ¬ L.adj (e i) (e j))
    (ok : test atlas y n t = true) :
    ∃ c ∈ cases10, Nonempty (LowerDensity.Ten.Relabel L c.rows) := by
  induction t generalizing y n with
  | fork i j l r ih ik =>
    rw [test,Bool.and_eq_true] at ok
    by_cases h : L.adj (e i) (e j)
    · exact ih (extend yes h (L.symm h)) no ok.1
    · exact ik yes (extend no h (fun q => h (L.symm q))) ok.2
  | reject w =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    let f := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (full_perm ok.1))
    exfalso
    apply ok.2.not_ge
    refine le_trans ?_ ((best (f.trans e)).trans ?_)
    · apply Nat.le_of_testBit
      intro q h
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      obtain ⟨i,j,rfl⟩ := upper_ix h.2
      exact enc_bit.mpr ⟨h.2,yes _ _ ((shuffled y w i j).mp h.1)⟩
    · apply Nat.le_of_testBit
      intro q h
      have hu : upper.testBit q = true := by
        unfold measure enc at h
        rw [Nat.testBit_and,Bool.and_eq_true] at h
        exact h.1
      obtain ⟨i,j,rfl⟩ := upper_ix hu
      have miss : n.testBit (ix i j) = false :=
        Bool.eq_false_iff.mpr fun p => no i j p (enc_bit.mp h).2
      simp [Nat.testBit_xor,Nat.testBit_and,hu,miss]
  | triangle i j k =>
    simp only [test,Bool.and_eq_true] at ok
    exact (sh.triangle _ _ _ ⟨yes _ _ ok.1.1,yes _ _ ok.2,L.symm (yes _ _ ok.1.2)⟩).elim
  | near s a b =>
    exfalso
    apply sh.cut
    let side := fun z => s.testBit (e.symm z).val
    have same {u v} (h : L.adj u v) (eq : side u = side v) :
        (u = e a ∧ v = e b) ∨ (u = e b ∧ v = e a) := by
      obtain ⟨i,rfl⟩ := e.surjective u
      obtain ⟨j,rfl⟩ := e.surjective v
      simp only [side,e.symm_apply_apply] at eq
      rw [test,beq_iff_eq] at ok
      have hit := cut_inside s i j eq
      have both : pair (put n a b &&& cut s) i j = true := ok.symm ▸ hit
      simp only [pair,Nat.testBit_and,Bool.and_eq_true] at both
      have choice := both.1
      simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at choice
      rcases choice with (hn | h₁) | h₂
      · exact (no i j hn h).elim
      · obtain ⟨rfl,rfl⟩ := index_eq (show ix a b = ix i j from h₁)
        exact .inl ⟨rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := index_eq (show ix b a = ix i j from h₂)
        exact .inr ⟨rfl,rfl⟩
    refine ⟨side,?_⟩
    intro i j k l _ _ h hi _ _ r hr
    rcases same h hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases same r hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  | tiny i =>
    rw [test,decide_eq_true_eq] at ok
    let F := fun j => !(pair n i j)
    let D := ((List.finRange 10).filter F).map e
    have nd : D.Nodup := ((List.nodup_finRange 10).filter F).map e.injective
    have up : degree L (e i) ≤ D.length := by
      rw [← count_eq_length (S := fun x => x ∈ D) D nd (fun _ => Iff.rfl)]
      apply count_mono
      intro v hv
      obtain ⟨j,rfl⟩ := e.surjective v
      have miss : pair n i j = false := Bool.eq_false_iff.mpr (fun h => no _ _ h hv)
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _, by simp [F,miss]⟩,rfl⟩
    unfold D at up
    rw [List.length_map] at up
    exact (ok.not_ge ((sh.minimum (e i)).trans up)).elim
  | profile p k =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hk⟩,total⟩,link⟩ := ok
    have recorded (i j : I) : pair y i j = true ↔ L.adj (e i) (e j) := by
      refine ⟨yes i j,fun h => ?_⟩
      have inc : ((y ||| n) &&& grid).testBit (ix i j) = true := by
        rw [total,grid,Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by unfold ix; omega)
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at inc
      exact inc.1.resolve_right (fun t => no i j t h)
    obtain ⟨c,hc,len,read⟩ := atlas_row hk
    have onto := full_perm hp
    have inj := (Finite.surjective_iff_bijective.mp onto).1
    refine ⟨c,hc,⟨⟨fun i => e (src p (Fin.cast len i)),?_,?_,?_⟩⟩⟩
    · intro i j h
      have key := congrArg (fun t : I => t.val) (inj (e.injective h))
      exact Fin.ext key
    · intro j
      obtain ⟨u,hu⟩ := onto (e.symm j)
      exact ⟨Fin.cast len.symm u,by simp [hu]⟩
    intro i j
    have z := read (Fin.cast len i) (Fin.cast len j)
    simp only [Fin.cast_cast,Fin.cast_refl,Fin.val_cast,id_eq] at z
    rw [← z,← link,shuffled,recorded]

theorem ten_from_tree (h : ∃ t, test atlas 0 loops t = true) : LowerDensity.Ten.Census := by
  rintro _ rfl L sh
  obtain ⟨t,ok⟩ := h
  obtain ⟨e,_,best⟩ := Finset.exists_max_image Finset.univ (measure L) Finset.univ_nonempty
  refine walk L sh e (fun f => best f (Finset.mem_univ _)) t (by simp [pair]) ?_ ok
  intro i j hit
  simp only [pair,loops,gather_bit,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  obtain ⟨u,eq⟩ := hit
  have same : i = j := Fin.ext (by omega)
  subst j
  exact L.loopless _

end Erdos151.Order67.Master
