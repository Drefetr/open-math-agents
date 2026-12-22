import order67_lean.master.PathCost22

/-! For a free-edge fee with p common neighbours, the first affine bound
saves 22 per heavy common neighbour. Transfer this saving along the two
prescribed edges. At a light prescribed position the whole receipt is
absent, covering any savings lost at the other endpoint. A second line
is sharper on the small endpoint links. -/
namespace Erdos151.Order67.Master.Fee30
open Reduction Exterior41 PathRank LowerDensity
open scoped Classical
open private joint_same cost bill flow from order67_lean.master.PathTransfer
variable {Q H M : Host} {v x y z i j w : V}

noncomputable def offset (M : Host) (w : V) : Int := keep (outsideLight M (fun _ => False) w) 22

private noncomputable def adjusted (d : Int) (M : Host) (w j : V) : Int :=
  d + offset M w - offset M j

private noncomputable def rebate (H M : Host) (X : Set67) (d : Int) (w i : V) : Int :=
  Exterior41.total (fun j => keep (X j ∧ H.adj w j ∧ H.adj i j) (adjusted d M w j))

private def Lines (a b d : Int) := (a = 12 ∧ b = 66 ∧ d = 22) ∨ (a = -189 ∧ b = 133 ∧ d = 0)

private theorem prices {a b d : Int} (line : Lines a b d) (h j : Nat) (lo : 2 ≤ h)
    (hi : j ≤ h) :
    tenPrice h j + d * j ≤ a + b * h ∧ (d+22) * h ≤ a + b * h := by
  rcases line with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold tenPrice <;> split <;> omega

private theorem free_price (p : PathCore Q H v x y z)
    (s : PathExtension H M (pathSet x y z)) (e : H.adj w i) (off : ¬ pathSet x y z i)
    {a b d : Int} (line : Lines a b d) :
    rebate H M (pathSet x y z) d w i ≤
      a + b * (into H (H.adj w) i : Int) + flow M (pathSet x y z) w i := by
  let T := fun j => M.adj w j ∧ M.adj i j ∧ ¬ outsideLight M (fun _ => False) j
  let h := into H (H.adj w) i
  have hd : 0 ≤ d := by rcases line with r|r <;> omega
  have eq := joint_same (i := w) (j := i) s ⟨_,e⟩ ⟨_,H.symm e⟩ (.inr off)
  have lo : 2 ≤ h := by
    obtain ⟨r,t,ne,wr,ir,wt,it⟩ := p.two_triangles e (fun q => off q.2)
    have le : count (fun j => j = r) + count (fun j => j = t) ≤ h :=
      count_disjoint_le (fun _ u => u.symm ▸ And.intro wr ir)
        (fun _ u => u.symm ▸ And.intro wt it) (fun _ u v => ne (u.symm.trans v))
    rw [count_singleton,count_singleton] at le
    exact le
  have hi : count T ≤ h := by
    unfold h
    rw [← eq]
    exact count_mono fun _ t => ⟨t.1,t.2.1⟩
  have fee : tenFee M (fun _ => False) w i = tenPrice h (count T) := by
    unfold tenFee
    rw [eq]
  obtain ⟨first,second⟩ := prices line h (count T) lo hi
  rw [← fee] at first
  have pos := (tenFee_bounds M (fun _ => False) w i).1
  by_cases light : outsideLight M (fun _ => False) w
  · have cap : rebate H M (pathSet x y z) d w i ≤
        Exterior41.total (fun j => keep (H.adj w j ∧ H.adj i j) (d+22)) := by
      apply Exterior41.total_le
      intro j
      by_cases yj : H.adj w j ∧ H.adj i j
      · simp only [adjusted,offset,keep,if_pos light,if_pos yj]
        split
        · split <;> omega
        omega
      simp [keep,yj]
    rw [total_keep,Int.mul_comm] at cap
    change _ ≤ (d+22) * (h:Int) at cap
    change _ ≤ a + b * (h:Int) + _
    by_cases li : outsideLight M (fun _ => False) i <;>
      simp [flow,tenSigned,keep,off,light,li] <;> omega
  have cap : rebate H M (pathSet x y z) d w i ≤
      Exterior41.total (fun j => keep (T j) d) := by
    have low : d ≤ 22 := by rcases line with r|r <;> omega
    apply Exterior41.total_le
    intro j
    by_cases e : pathSet x y z j ∧ H.adj w j ∧ H.adj i j
    · by_cases lj : outsideLight M (fun _ => False) j
      · simp [keep,adjusted,offset,e,light,lj,T]
        omega
      have jt : T j := ⟨s.sub e.2.1,s.sub e.2.2,lj⟩
      simp [keep,adjusted,offset,e,light,lj,jt]
    simp only [keep,if_neg e]
    split <;> omega
  rw [total_keep,Int.mul_comm] at cap
  change _ ≤ a + b * (h:Int) + _
  by_cases li : outsideLight M (fun _ => False) i <;>
    simp [flow,tenSigned,keep,off,light,li] <;> omega

private theorem sum_rebate (X : Set67) (H M : Host) (w : V) (d : Int) :
    neighbours H (rebate H M X d w) w =
      neighbours H (fun j => keep (X j) (adjusted d M w j * (into H (H.adj w) j : Int))) w := by
  let f := fun i j => keep (X j ∧ H.adj w j ∧ H.adj w i ∧ H.adj j i) (adjusted d M w j)
  have eq : neighbours H (rebate H M X d w) w = Exterior41.total (fun i => Exterior41.total (f i)) := by
    apply total_congr
    intro i
    by_cases wi : H.adj w i
    · simp only [keep,if_pos wi,rebate]
      apply total_congr
      intro j
      have ij : H.adj i j ↔ H.adj j i := ⟨fun e => H.symm e,fun e => H.symm e⟩
      simp [f,keep,wi,ij]
    simp [f,keep,wi]
  rw [eq,transpose f]
  apply total_congr
  intro j
  by_cases hit : X j ∧ H.adj w j
  · simp only [f,hit.1,hit.2,true_and,total_keep]
    rw [keep,if_true,keep,if_true,Int.mul_comm]
    rfl
  by_cases xj : X j
  · have wj : ¬ H.adj w j := fun a => hit ⟨xj,a⟩
    simp [f,keep,wj]
  simp [f,keep,xj]

private noncomputable def charge (H M : Host) (X : Set67) (w : V) (a b d : Int) :=
  neighbours H (fun j => keep (X j) (a+(b+adjusted d M w j)*(into H (H.adj w) j : Int))) w

private theorem paid_fee (p : PathCore Q H v x y z)
    (s : PathExtension H M (pathSet x y z)) (hw : pathSet x y z w) {a b d : Int}
    (line : Lines a b d) :
    cost H M (pathSet x y z) w ≤ (52+b) * linkPairs H w + (a-156) * (degree H w : Int) +
      156 * degree (cut H (pathSet x y z)) w - charge H M (pathSet x y z) w a b d := by
  let X := pathSet x y z
  let F := fun i => keep (X i) (a+b*(into H (H.adj w) i : Int))
  have bd : neighbours H (fun i => F i + (-a) + (-b)*(into H (H.adj w) i : Int) +
      rebate H M X d w i) w ≤ bill H M X w := by
    apply neighbours_le
    intro i e
    by_cases xi : X i
    · have no (j : V) : ¬ (X j ∧ H.adj w j ∧ H.adj i j) := by
        rintro ⟨xj,wj,ij⟩
        have ne : ¬ H.adj z x := fun t => p.xz (H.symm t)
        rcases hw with rfl|rfl|rfl <;> rcases xi with rfl|rfl|rfl <;> rcases xj with rfl|rfl|rfl <;>
          first | exact H.loopless _ e | exact H.loopless _ wj | exact H.loopless _ ij |
            exact p.xz e | exact p.xz wj | exact p.xz ij | exact ne e | exact ne wj | exact ne ij
      change X w at hw
      simp [F,flow,keep,hw,xi,rebate,no]
    have h := free_price p s e xi line
    change rebate H M X d w i ≤ _ + flow M X w i at h
    simp only [F,keep,if_neg xi,Int.neg_mul]
    omega
  have combine : charge H M X w a b d = neighbours H F w + neighbours H (rebate H M X d w) w := by
    rw [sum_rebate,← neighbours_add]
    unfold charge
    apply congrArg (fun f => neighbours H f w)
    funext i
    by_cases t : X i <;> simp [F,keep,t,Int.add_mul,Int.add_assoc]
  rw [neighbours_add,neighbours_add,neighbours_add,neighbours_const,neighbours_mul,
    ← link_into,Int.mul_neg,Int.neg_mul,Int.mul_comm (degree H w : Int) a] at bd
  change cost H M X w ≤ _ + 156 * degree (cut H X) w - charge H M X w a b d
  rw [Int.add_mul,Int.sub_mul]
  unfold cost
  omega

private theorem charge_path (p : PathCore Q H v x y z) (w : V) (a b d : Int) :
    charge H M (pathSet x y z) w a b d =
      keep (H.adj w x) (a+(b+adjusted d M w x)*(into H (H.adj w) x : Int)) +
      keep (H.adj w y) (a+(b+adjusted d M w y)*(into H (H.adj w) y : Int)) +
      keep (H.adj w z) (a+(b+adjusted d M w z)*(into H (H.adj w) z : Int)) := by
  rw [← p.total_path (fun i => keep (H.adj w i)
    (a+(b+adjusted d M w i)*(into H (H.adj w) i : Int)))]
  unfold charge neighbours
  apply total_congr
  intro i
  by_cases h : H.adj w i <;> by_cases g : pathSet x y z i <;> simp [keep,h,g]

def left (d : Int) : Int := 370 * ((d-1)^2/4+1) - 345*(d-1)
def middle (c d : Int) : Int := (236-c) * (d*d/4) + c * ((d-2)^2/4) - 144*(d-2)

open private end_pairs middle_pairs from order67_lean.master.PathBill20

private theorem bill30 (p : PathCore Q H v x y z) (k : K4Free H)
    (s : PathExtension H M (pathSet x y z)) :
    let val := cost H M (pathSet x y z) x + cost H M (pathSet x y z) y + cost H M (pathSet x y z) z
    val ≤ end20 (degree H x) + middle 176 (degree H y) + end20 (degree H z) ∧
    val ≤ left (degree H x) + middle 221 (degree H y) + left (degree H z) := by
  have xx : pathSet x y z x := .inl rfl
  have yy : pathSet x y z y := .inr (.inl rfl)
  have zz : pathSet x y z z := .inr (.inr rfl)
  have a := end_pairs p k xx p.xy (by
    rintro i e (rfl|rfl|rfl)
    · exact (H.loopless _ e).elim
    · rfl
    · exact (p.xz e).elim)
  have c := end_pairs p k zz (H.symm p.yz) (by
    rintro i e (rfl|rfl|rfl)
    · exact (p.xz (H.symm e)).elim
    · rfl
    exact (H.loopless _ e).elim)
  have b := middle_pairs p k
  have m := link_mantel k y
  have main : Lines 12 66 22 := .inl ⟨rfl,rfl,rfl⟩
  have alt : Lines (-189) 133 0 := .inr ⟨rfl,rfl,rfl⟩
  have u := paid_fee p s xx main
  have t := paid_fee p s yy main
  have r := paid_fee p s zz main
  have u' := paid_fee p s xx alt
  have r' := paid_fee p s zz alt
  have yx : ¬ H.adj z x := fun e => p.xz (H.symm e)
  have eq (j) : into H (H.adj j) y = into H (H.adj y) j := by
    unfold into
    congr 1
    funext i
    exact propext And.comm
  obtain ⟨hx,hy,hz⟩ := p.cut_degrees
  simp only [hx,hy,hz,charge_path p,keep,H.loopless,p.xy,p.yz,H.symm p.xy,H.symm p.yz,
    p.xz,yx,if_true,if_false,eq x,eq z,adjusted,Int.add_mul,Int.sub_mul] at u t r u' r'
  dsimp only [end20,left,middle]
  constructor <;> omega

end Erdos151.Order67.Master.Fee30
