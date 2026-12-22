import order67_lean.comparisonfloors.Lifts

namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey

/-- Sum the exact two-sided deletion identity on P. -/
theorem squares (F : Host) (P : Set67) :
    total (fun x => keep (P x) (mass F (link F P x) P)) =
    total (fun x => keep (P x) ((into F P x : Int) * into F P x)) := by
  let Q := cut F P
  let d := fun x => (degree Q x : Int)
  apply Eq.trans _ ((balance Q d).trans _)
  · apply total_congr
    intro x
    unfold mass neighbours
    rw [take_out]
    apply total_congr
    intro y
    by_cases h : P y
    · have eq : d y = (into F P y : Int) := by unfold d Q; rw [inside_degree h]
      have iff : Q.adj x y ↔ P x ∧ link F P x y :=
        ⟨fun t => ⟨t.2.1,t.2.2,t.1⟩,fun t => ⟨t.2.2,t.1,t.2.1⟩⟩
      rw [propext iff,eq]
      by_cases u : P x <;> simp [keep,u]
      split <;> split <;> first | rfl | exact (by contradiction) | grind
    · have off : ¬ Q.adj x y := fun a => h a.2.2
      simp [keep,link,h,off]
  · apply total_congr
    intro x
    by_cases h : P x
    · simp [d,Q,keep,h,inside_degree h]
    · simp [d,Q,keep,h,degree_cut_off h]

def charge (row : List Nat) (n d : Nat) : Int :=
  2 * ((d : Int)*d + val row (n-1-d)) - (n : Int)*d

theorem summed {s n : Nat} {row : List Nat} (prev : Valid s row)
    {F : Host} (tf : TF F) {P : Set67} (b : Bound F P (s+1)) (sz : count P = n) :
    total (fun x => keep (P x) (charge row n (into F P x))) ≤ 0 := by
  let a := fun x => keep (P x) (mass F (link F P x) P)
  let q := fun x => keep (P x) ((into F P x : Int) * into F P x)
  have hi : total (fun x => keep (P x) (charge row n (into F P x))) ≤
      total (fun x => keep (P x) (mass F P P) + 2*(q x-a x) -
        (n : Int)*keep (P x) (into F P x : Int)) := by
    apply total_le
    intro x
    by_cases h : P x
    · have split := split_size h F
      have child := prev (n-1-into F P x) F tf _ (shrink b h) (by omega)
      have := far_identity tf h
      simp only [q,a,keep,if_pos h,charge]
      omega
    · simp [q,a,keep,h]
  rw [total_sub,total_add,total_keep,total_mul,total_sub,total_mul,sz,
    show total a = total q from squares F P,Int.sub_self,Int.mul_zero,Int.add_zero] at hi
  change _ ≤ _ - (n : Int)*mass F P P at hi
  rwa [Int.sub_self] at hi

/-- A per-degree price supporting a weighted comparison. -/
def price (s n : Nat) (row : List Nat) (penalty : Nat → Int) (k a b c : Int) : Bool :=
  (List.range (s+2)).all fun i =>
    decide (c ≤ b * (k * (i : Int) - penalty i) + a * charge row n i)

noncomputable def bill (F : Host) (P : Set67) (penalty : Nat → Int) :=
  total (fun x => keep (P x) (penalty (into F P x)))

theorem weighted {s n : Nat} {row : List Nat} (prev : Valid s row)
    {F : Host} (tf : TF F) {P : Set67} (cap : Bound F P (s+1)) (sz : count P = n)
    {penalty : Nat → Int} {k a b c : Int} (apos : 0 ≤ a)
    (ok : price s n row penalty k a b c = true) :
    (n : Int) * c ≤ b * (k * mass F P P - bill F P penalty) := by
  have h : total (fun x => keep (P x) c) ≤ total (fun x =>
      b * (k * keep (P x) (into F P x : Int) - keep (P x) (penalty (into F P x))) +
        a * keep (P x) (charge row n (into F P x))) := by
    apply total_le
    intro x
    by_cases hx : P x
    · have d := deg_upper tf cap x
      have p := List.all_eq_true.mp ok (into F P x) (List.mem_range.mpr (by omega))
      simp only [keep,if_pos hx]
      exact of_decide_eq_true p
    · simp [keep,hx]
  rw [total_keep,sz,total_add,total_mul,total_sub,total_mul,total_mul] at h
  have z := Int.mul_le_mul_of_nonneg_left (summed prev tf cap sz) apos
  rw [Int.mul_zero] at z
  apply Int.le_trans h
  unfold bill mass
  omega

def short (k d : Nat) : Int := ((k-d : Nat) : Int)

theorem deficitAt {F : Host} {P : Set67} {x : V} (hx : P x) (k : Nat) :
    (k : Int)*(into F P x : Int) - mass F (link F P x) P + short k (into F P x) ≤
      bill F P (short k) := by
  have eq := total_keep (fun i => i = x) (short k (into F P x))
  rw [count_singleton] at eq
  change _ = 1 * _ at eq
  rw [Int.one_mul] at eq
  rw [← eq,Int.mul_comm (k : Int),show (into F P x : Int) = (count (link F P x) : Int) from rfl,
    ← total_keep]
  unfold bill mass
  rw [← total_sub,← total_add]
  apply total_le
  intro i
  by_cases e : i = x
  · subst i
    have off : ¬ link F P x x := fun t => F.loopless _ t.2
    simp [keep,off,hx]
  by_cases hi : link F P x i
  · simp only [keep,if_pos hi,if_pos hi.1,if_neg e,short]
    omega
  · simp only [keep,if_neg hi,if_neg e,short]
    split <;> omega

def deficitTest (s n m k : Nat) (r : List Nat) (w t c budget : Int) : Bool :=
  decide (0 < w ∧ 0 ≤ t ∧ 2*m < n*k ∧
    t*(2*(m : Int))-(n : Int)*c < w*(budget+1)) &&
  price s n r (fun d => w * short k d) t 1 1 c &&
  (List.range k).all fun d =>
    decide ((m : Int) < (val r (n-1-d) : Int) + (k : Int)*d - budget + short k d)

/-- Bound the total shortfall below k, then charge the root and its neighbours
against that same budget. If no small root fits, the average degree is too low. -/
theorem liftDeficit {s n m k : Nat} {r : List Nat} {w t c budget : Int} (p : Valid s r)
    (ok : deficitTest s n m k r w t c budget = true) : Floor (s+1) n (m+1) := by
  simp only [deficitTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos,nonneg,avg,strict⟩,line⟩,small⟩ := ok
  intro F tf P cap sz
  apply Classical.byContradiction
  intro no
  have even := mass_edges F P
  have hi : mass F P P ≤ 2*(m : Int) := by omega
  have sum := weighted p tf cap sz (by decide : (0 : Int) ≤ 1) line
  have eq : bill F P (fun d => w * short k d) = w * bill F P (short k) := by
    unfold bill
    rw [← total_mul]
    apply total_congr
    intro x
    by_cases h : P x <;> simp [keep,h]
  rw [eq,Int.one_mul] at sum
  have mul := Int.mul_le_mul_of_nonneg_left hi nonneg
  have bound : bill F P (short k) ≤ budget := by
    apply Classical.byContradiction
    intro bad
    have := Int.mul_le_mul_of_nonneg_left (show budget+1 ≤ bill F P (short k) by omega) (Int.le_of_lt pos)
    omega
  have low (x) (hx : P x) : (k : Int) ≤ (into F P x : Int) := by
    apply Classical.byContradiction
    intro bad
    have size := split_size hx F
    have child := p (n-1-into F P x) F tf _ (shrink cap hx) (by omega)
    have id := far_identity tf hx
    have loss := deficitAt (F := F) hx k
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at small
    have := small (into F P x) (by omega)
    omega
  have z := uniform_lo F P k low
  rw [sz,← Int.natCast_mul] at z
  omega

theorem at51 {r : List Nat} (p : Valid 11 r)
    (ok : deficitTest 11 51 177 7 r 8 39 270 4 = true) : Floor 12 51 178 :=
  liftDeficit p ok

theorem nextSeed {s n b : Nat} {tail : List (Nat × Nat)}
    (h : Floor s n b) (t : Seeds s tail) : Seeds s ((n,b)::tail) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | u
  · exact h
  · exact t _ u

theorem noSeeds {s : Nat} : Seeds s [] := by simp [Seeds]

end Erdos151.Order67.ComparisonFloors
