import order67_lean.pathrank.Rank
import order67_lean.pathrank.Endpoints

/-! The eight- and nine-centre price test uses all masks
of every seed. No conclusion about a prescribed path is needed. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

/-- Four bits per entry at offsets 0 through 511. The next two proofs
check this accelerator against the original row-count function. -/
private def lookup (n : Nat) : Nat :=
  (0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * n)) &&& 15

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem lookup8 : ∀ n : Fin 256, lookup n.val = bits 8 n.val := by decide +kernel
private theorem lookup9 : ∀ n : Fin 512, lookup n.val = bits 9 n.val := by decide +kernel

private def fast (d n : Nat) :=
  if d = 8 ∧ n < 256 then lookup n else if d = 9 ∧ n < 512 then lookup n else bits d n

private theorem fast_eq (d n : Nat) : fast d n = bits d n := by
  unfold fast
  split
  · rename_i h
    rw [h.1]
    exact lookup8 ⟨n,h.2⟩
  split
  · rename_i h
    rw [h.1]
    exact lookup9 ⟨n,h.2⟩
  rfl

private def part (d m a i : Nat) : Nat :=
  if m.testBit i == (d == 8) then (tenPrice (fast d a) (fast d (a &&& m))).toNat else 0

private def sumPrice (d m : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, i => part d m a i + sumPrice d m as (i+1)

def Group.tenNet (g : Group) (m : Nat) : Int :=
  let c : Int := sumPrice g.rows.length m g.rows 0
  if g.rows.length = 8 then c else -c

noncomputable def Group.ordered (g : Group) : Int :=
  ((List.finRange g.rows.length).map fun i => (bits g.rows.length (g.rows.get i) : Int)).sum

noncomputable def Group.tenCheck (g : Group) : Bool :=
  g.masks.all fun m =>
    decide (52 * g.ordered - g.tenNet m ≤ 488 + 1680 * ((g.rows.length : Int) - 8))

private def orient (d : Nat) (n : Nat) : Int :=
  if d = 8 then (n : Int) else -(n : Int)

private theorem sumPrice_eq (d m : Nat) (s : List Nat) (i : Nat) :
    orient d (sumPrice d m s i) =
    ((List.finRange s.length).map fun j => orient d (part d m (s.get j) (i+j.val))).sum := by
  induction s generalizing i with
  | nil => simp [sumPrice,orient]
  | cons a s ih =>
    have add (x y : Nat) : orient d (x + y) = orient d x + orient d y := by
      unfold orient
      split <;> omega
    rw [sumPrice,add,ih,show List.finRange (a :: s).length =
      0 :: (List.finRange s.length).map Fin.succ from List.finRange_succ,List.map_cons,List.sum_cons,
      List.map_map]
    simp only [Function.comp_def,Fin.val_zero,Nat.add_zero,List.get_cons_zero,Fin.val_succ,
      Nat.add_assoc, Nat.add_comm 1]
    rfl

variable {X : Set67} {Q : Host} {v : V} {g : Group} {m : Nat}

private theorem perm_sum {s t : List Int} (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons x _ h => rw [List.sum_cons,List.sum_cons,h]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem transport (a : Chart Q v g m X) (f : V → Int) :
    ((List.finRange g.rows.length).map (f ∘ a.f)).sum = neighbours Q f v := by
  have h := perm_sum (a.allPerm.map f)
  rw [List.map_map] at h
  rw [h]
  unfold neighbours Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons w ws ih => by_cases e : Q.adj v w <;> simp [e,keep] at ih ⊢ <;> omega

/-- Path positions count as heavy, even when their degree drops below eight. -/
theorem Chart.mark (a : Chart Q v g m X)
    (lo : ∀ w, outsideSet Q X w → 8 ≤ degree Q w) (i : Fin g.rows.length) :
    m.testBit i.val = true ↔ ¬ outsideLight Q X (a.f i) := by
  rw [a.label]
  unfold outsideLight
  by_cases e : X (a.f i)
  · simp [e]
  have d := lo _ ⟨⟨v,Q.symm (a.adj i)⟩,e⟩
  simp [e]
  omega

private theorem at_row (a : Chart Q v g m X) (out : ¬ X v)
    (lo : ∀ w, outsideSet Q X w → 8 ≤ degree Q w) (i : Fin g.rows.length) :
    orient g.rows.length (part g.rows.length m (g.rows.get i) i.val) =
      tenSigned Q X v (a.f i) := by
  have b : m.testBit i.val = decide (¬ outsideLight Q X (a.f i)) := by
    apply Bool.eq_iff_iff.mpr
    rw [a.mark lo, decide_eq_true_eq]
  have h : bits g.rows.length (g.rows.get i &&& m) =
      count (fun z => Q.adj v z ∧ Q.adj (a.f i) z ∧ ¬ outsideLight Q X z) := by
    unfold bits
    rw [List.countP_eq_length_filter, ← List.length_map (f := a.f)]
    apply List.Perm.length_eq
    apply a.perm _ _ (fun _ t => t.1)
    intro j
    simp only [Nat.testBit_and,Bool.and_eq_true,a.row,a.mark lo,a.adj,true_and]
  have pr : tenPrice (fast g.rows.length (g.rows.get i))
      (fast g.rows.length (g.rows.get i &&& m)) = tenFee Q X v (a.f i) := by
    rw [fast_eq,fast_eq,a.codegree,h]
    simp only [joint,and_true,tenFee,into]
  have nonneg := (tenFee_bounds Q X v (a.f i)).1
  unfold part
  rw [pr,b]
  have be (c : Nat) : (c == 8) = decide (c = 8) := by
    apply Bool.eq_iff_iff.mpr
    simp
  have eq : outsideLight Q X v ↔ degree Q v = 8 := by simp [outsideLight,out]
  by_cases e : degree Q v = 8 <;> by_cases t : outsideLight Q X (a.f i) <;>
    simp [orient,a.size,be,e,t,tenSigned,keep,eq,Int.toNat_of_nonneg nonneg]

theorem Chart.ten_transfer (a : Chart Q v g m X) (out : ¬ X v)
    (lo : ∀ w, outsideSet Q X w → 8 ≤ degree Q w) :
    g.tenNet m = tenAdjustment Q X v := by
  change orient _ (sumPrice _ _ _ _) = _
  unfold tenAdjustment
  rw [sumPrice_eq,← transport a]
  simp only [Nat.zero_add,at_row a out lo,Function.comp_def]

theorem Chart.ordered_transfer (a : Chart Q v g m X) :
    g.ordered = linkPairs Q v := by
  rw [link_into,← transport a]
  unfold Group.ordered
  simp only [a.codegree,joint,and_true,into,Function.comp_def]

def TenOnly (Q : Host) (X : Set67) : Prop :=
  ∀ w, ¬ X w → degree Q w = 10 → 52 * linkPairs Q w - tenAdjustment Q X w ≤ 3848

def RawCover (Q : Host) (X : Set67) : Prop :=
  ∀ w, outsideSet Q X w → degree Q w ≤ 9 →
    ∃ g ∈ book, ∃ m ∈ g.masks, Nonempty (Chart Q w g m X)

theorem CatalogueCover.raw (cov : CatalogueCover Q) : RawCover Q (fun _ => False) := by
  intro v h d
  obtain ⟨g,hg,m,hm,a,_⟩ := cov v h.1 d
  exact ⟨g,hg,m,hm,⟨a⟩⟩

private theorem from_check (checkedAll : book.all Group.tenCheck = true)
    (lo : ∀ w, outsideSet Q X w → 8 ≤ degree Q w) (cov : RawCover Q X)
    (ten : TenOnly Q X) : TenSmall Q X := by
  intro w hw top
  by_cases h : degree Q w = 10
  · have := ten w hw.2 h
    rw [h]
    omega
  obtain ⟨g,hg,m,hm,⟨a⟩⟩ := cov w hw (by omega)
  have all := List.all_eq_true.mp checkedAll g hg
  unfold Group.tenCheck at all
  have test := of_decide_eq_true (List.all_eq_true.mp all m hm)
  rw [a.ordered_transfer,a.ten_transfer hw.2 lo,a.size] at test
  exact test

/-- Keep the kernel decisions small even when a single link has many masks. -/
private theorem combineChecks {s : List Group} (n : Nat)
    (a : (s.take n).all Group.tenCheck = true)
    (b : (s.drop n).all Group.tenCheck = true) : s.all Group.tenCheck = true := by
  rw [← List.take_append_drop n s, List.all_append, a, b]
  rfl

private theorem s0_0 : (batch0.take 5).all Group.tenCheck = true := by decide +kernel
private theorem s0_1 : ((batch0.drop 5).take 7).all Group.tenCheck = true := by decide +kernel
private theorem s0_2 : ((batch0.drop 12).take 8).all Group.tenCheck = true := by decide +kernel
private theorem s0_3 : ((batch0.drop 20).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s0_4 : (batch0.drop 23).all Group.tenCheck = true := by decide +kernel
private theorem slack0 : batch0.all Group.tenCheck = true := by
  apply combineChecks 5
  · exact s0_0
  apply combineChecks 7
  · exact s0_1
  apply combineChecks 8
  · exact s0_2
  apply combineChecks 3
  · exact s0_3
  exact s0_4

private theorem s1_0 : (batch1.take 2).all Group.tenCheck = true := by decide +kernel
private theorem s1_1 : ((batch1.drop 2).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s1_2 : ((batch1.drop 3).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s1_3 : ((batch1.drop 6).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s1_4 : (batch1.drop 8).all Group.tenCheck = true := by decide +kernel
private theorem slack1 : batch1.all Group.tenCheck = true := by
  apply combineChecks 2
  · exact s1_0
  apply combineChecks 1
  · exact s1_1
  apply combineChecks 3
  · exact s1_2
  apply combineChecks 2
  · exact s1_3
  exact s1_4

private theorem s2_0 : (batch2.take 4).all Group.tenCheck = true := by decide +kernel
private theorem s2_1 : ((batch2.drop 4).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s2_2 : ((batch2.drop 6).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s2_3 : ((batch2.drop 9).take 5).all Group.tenCheck = true := by decide +kernel
private theorem s2_4 : ((batch2.drop 14).take 7).all Group.tenCheck = true := by decide +kernel
private theorem s2_5 : (batch2.drop 21).all Group.tenCheck = true := by decide +kernel
private theorem slack2 : batch2.all Group.tenCheck = true := by
  apply combineChecks 4
  · exact s2_0
  apply combineChecks 2
  · exact s2_1
  apply combineChecks 3
  · exact s2_2
  apply combineChecks 5
  · exact s2_3
  apply combineChecks 7
  · exact s2_4
  exact s2_5

private theorem s3_0 : (batch3.take 4).all Group.tenCheck = true := by decide +kernel
private theorem s3_1 : ((batch3.drop 4).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s3_2 : ((batch3.drop 6).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s3_3 : ((batch3.drop 7).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s3_4 : (batch3.drop 8).all Group.tenCheck = true := by decide +kernel
private theorem slack3 : batch3.all Group.tenCheck = true := by
  apply combineChecks 4
  · exact s3_0
  apply combineChecks 2
  · exact s3_1
  apply combineChecks 1
  · exact s3_2
  apply combineChecks 1
  · exact s3_3
  exact s3_4

private theorem s4_0 : (batch4.take 1).all Group.tenCheck = true := by decide +kernel
private theorem s4_1 : ((batch4.drop 1).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s4_2 : ((batch4.drop 2).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s4_3 : ((batch4.drop 3).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s4_4 : ((batch4.drop 5).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s4_5 : (batch4.drop 8).all Group.tenCheck = true := by decide +kernel
private theorem slack4 : batch4.all Group.tenCheck = true := by
  apply combineChecks 1
  · exact s4_0
  apply combineChecks 1
  · exact s4_1
  apply combineChecks 1
  · exact s4_2
  apply combineChecks 2
  · exact s4_3
  apply combineChecks 3
  · exact s4_4
  exact s4_5

private theorem s5_0 : (batch5.take 3).all Group.tenCheck = true := by decide +kernel
private theorem s5_1 : ((batch5.drop 3).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s5_2 : ((batch5.drop 6).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s5_3 : ((batch5.drop 8).take 11).all Group.tenCheck = true := by decide +kernel
private theorem s5_4 : (batch5.drop 19).all Group.tenCheck = true := by decide +kernel
private theorem slack5 : batch5.all Group.tenCheck = true := by
  apply combineChecks 3
  · exact s5_0
  apply combineChecks 3
  · exact s5_1
  apply combineChecks 2
  · exact s5_2
  apply combineChecks 11
  · exact s5_3
  exact s5_4

private theorem s6_0 : (batch6.take 3).all Group.tenCheck = true := by decide +kernel
private theorem s6_1 : ((batch6.drop 3).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s6_2 : ((batch6.drop 5).take 9).all Group.tenCheck = true := by decide +kernel
private theorem s6_3 : ((batch6.drop 14).take 7).all Group.tenCheck = true := by decide +kernel
private theorem s6_4 : (batch6.drop 21).all Group.tenCheck = true := by decide +kernel
private theorem slack6 : batch6.all Group.tenCheck = true := by
  apply combineChecks 3
  · exact s6_0
  apply combineChecks 2
  · exact s6_1
  apply combineChecks 9
  · exact s6_2
  apply combineChecks 7
  · exact s6_3
  exact s6_4

private theorem s7_0 : (batch7.take 3).all Group.tenCheck = true := by decide +kernel
private theorem s7_1 : ((batch7.drop 3).take 5).all Group.tenCheck = true := by decide +kernel
private theorem s7_2 : ((batch7.drop 8).take 5).all Group.tenCheck = true := by decide +kernel
private theorem s7_3 : ((batch7.drop 13).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s7_4 : (batch7.drop 14).all Group.tenCheck = true := by decide +kernel
private theorem slack7 : batch7.all Group.tenCheck = true := by
  apply combineChecks 3
  · exact s7_0
  apply combineChecks 5
  · exact s7_1
  apply combineChecks 5
  · exact s7_2
  apply combineChecks 1
  · exact s7_3
  exact s7_4

private theorem s8_0 : (batch8.take 13).all Group.tenCheck = true := by decide +kernel
private theorem s8_1 : ((batch8.drop 13).take 10).all Group.tenCheck = true := by decide +kernel
private theorem s8_2 : ((batch8.drop 23).take 8).all Group.tenCheck = true := by decide +kernel
private theorem s8_3 : ((batch8.drop 31).take 2).all Group.tenCheck = true := by decide +kernel
private theorem s8_4 : (batch8.drop 33).all Group.tenCheck = true := by decide +kernel
private theorem slack8 : batch8.all Group.tenCheck = true := by
  apply combineChecks 13
  · exact s8_0
  apply combineChecks 10
  · exact s8_1
  apply combineChecks 8
  · exact s8_2
  apply combineChecks 2
  · exact s8_3
  exact s8_4

private theorem s9_0 : (batch9.take 3).all Group.tenCheck = true := by decide +kernel
private theorem s9_1 : ((batch9.drop 3).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s9_2 : ((batch9.drop 6).take 6).all Group.tenCheck = true := by decide +kernel
private theorem s9_3 : ((batch9.drop 12).take 7).all Group.tenCheck = true := by decide +kernel
private theorem s9_4 : (batch9.drop 19).all Group.tenCheck = true := by decide +kernel
private theorem slack9 : batch9.all Group.tenCheck = true := by
  apply combineChecks 3
  · exact s9_0
  apply combineChecks 3
  · exact s9_1
  apply combineChecks 6
  · exact s9_2
  apply combineChecks 7
  · exact s9_3
  exact s9_4

private theorem s10_0 : (batch10.take 5).all Group.tenCheck = true := by decide +kernel
private theorem s10_1 : ((batch10.drop 5).take 8).all Group.tenCheck = true := by decide +kernel
private theorem s10_2 : ((batch10.drop 13).take 14).all Group.tenCheck = true := by decide +kernel
private theorem s10_3 : ((batch10.drop 27).take 4).all Group.tenCheck = true := by decide +kernel
private theorem s10_4 : (batch10.drop 31).all Group.tenCheck = true := by decide +kernel
private theorem slack10 : batch10.all Group.tenCheck = true := by
  apply combineChecks 5
  · exact s10_0
  apply combineChecks 8
  · exact s10_1
  apply combineChecks 14
  · exact s10_2
  apply combineChecks 4
  · exact s10_3
  exact s10_4

private theorem s11_0 : (batch11.take 9).all Group.tenCheck = true := by decide +kernel
private theorem s11_1 : ((batch11.drop 9).take 9).all Group.tenCheck = true := by decide +kernel
private theorem s11_2 : ((batch11.drop 18).take 3).all Group.tenCheck = true := by decide +kernel
private theorem s11_3 : ((batch11.drop 21).take 1).all Group.tenCheck = true := by decide +kernel
private theorem s11_4 : (batch11.drop 22).all Group.tenCheck = true := by decide +kernel
private theorem slack11 : batch11.all Group.tenCheck = true := by
  apply combineChecks 9
  · exact s11_0
  apply combineChecks 9
  · exact s11_1
  apply combineChecks 3
  · exact s11_2
  apply combineChecks 1
  · exact s11_3
  exact s11_4

private theorem s12_0 : (batch12.take 3).all Group.tenCheck = true := by decide +kernel
private theorem s12_1 : ((batch12.drop 3).take 20).all Group.tenCheck = true := by decide +kernel
private theorem s12_2 : ((batch12.drop 23).take 12).all Group.tenCheck = true := by decide +kernel
private theorem s12_3 : (batch12.drop 35).all Group.tenCheck = true := by decide +kernel
private theorem slack12 : batch12.all Group.tenCheck = true := by
  apply combineChecks 3
  · exact s12_0
  apply combineChecks 20
  · exact s12_1
  apply combineChecks 12
  · exact s12_2
  exact s12_3

theorem checkedSlack : book.all Group.tenCheck = true := by
  simp only [book, List.all_append, slack0, slack1, slack2, slack3, slack4, slack5, slack6,
    slack7, slack8, slack9, slack10, slack11, slack12, Bool.and_self]

theorem RawCover.small (cov : RawCover Q X) (lo : ∀ w, outsideSet Q X w → 8 ≤ degree Q w)
    (ten : TenOnly Q X) : TenSmall Q X := from_check checkedSlack lo cov ten

theorem tenSmallQ (lo : MinEight Q) (cov : CatalogueCover Q) (ten : TenOnly Q (fun _ => False)) :
    TenSmall Q (fun _ => False) := cov.raw.small (fun w hw => lo w hw.1) ten

#print axioms checkedSlack
#print axioms tenSmallQ

end Erdos151.Order67.PathRank
