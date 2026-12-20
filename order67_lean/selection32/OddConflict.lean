import order67_lean.selection32.Conflict
import order67_lean.selection32.Covering
import order67_lean.selection32.Insert
import order67_lean.selection32.Range

/-! The nonbipartite exterior-conflict case of CrossCoverage. Freeze the
three assignments on the offending row, then adapt complementary bits on
the at most two other crossings. -/
namespace Erdos151.Order67.Selection32.Conflict
open Reduction Exterior41
open scoped Classical

namespace Odd

variable {G H : Host} {v : V} {c : Triple} {L : Set67}

theorem five (tf : WitnessCore.TriangleFreeOn H L) (few : count L ≤ 5)
    (odd : ¬ Link.Bip H L) : count L = 5 := by
  obtain ⟨p,i,j,d⟩ := Link.defect tf (by omega) odd
  have := Link.partition L p
  have := d.two tf odd
  have := d.three tf odd
  omega

/-- At most two positions remain. Forced bits on an independent subset
extend to a proper cut of the remaining graph. -/
theorem pairCut (few : count L ≤ 2) (F : Set67) (f : V → Bool)
    (indep : ∀ x y, L x → L y → F x → F y → ¬ H.adj x y) :
    ∃ p : V → Bool, (∀ x, L x → F x → p x = f x) ∧
      ∀ x y, L x → L y → H.adj x y → p x ≠ p y := by
  by_cases has : ∃ x, L x ∧ F x
  · obtain ⟨x,hx,fx⟩ := has
    let p := fun y => if F y then f y else !f x
    refine ⟨p,fun y _ hy => by simp [p,hy],?_⟩
    have lone : count (fun y => L y ∧ y ≠ x) ≤ 1 := by
      have h := count_lt (S := fun y => L y ∧ y ≠ x) (fun _ a => a.1) hx (fun a => a.2 rfl)
      omega

    intro y z hy hz yz
    have pair : y = x ∨ z = x := by
      by_cases left : y = x
      · exact .inl left
      by_cases right : z = x
      · exact .inr right
      have e := one lone ⟨hy,left⟩ ⟨hz,right⟩
      exact (H.loopless z (e ▸ yz)).elim
    rcases pair with rfl|rfl
    · have no : ¬ F z := fun fz => indep _ _ hy hz fx fz yz
      simp [p,fx,no]
    · have no : ¬ F y := fun fy => indep _ _ hy hz fy fx yz
      simp [p,fx,no]
  · obtain ⟨x,y,h⟩ := Link.two_vertices few
    refine ⟨fun z => decide (z = x),fun z hz fz => (has ⟨z,hz,fz⟩).elim,?_⟩
    intro u w hu hw uw same
    have iff' := decide_eq_decide.mp same
    have eq : u = w := by
      by_cases a : u = x
      · exact a.trans (iff'.mp a).symm
      · exact ((h u hu).resolve_left a).trans ((h w hw).resolve_left (fun b => a (iff'.mpr b))).symm
    exact H.loopless w (eq ▸ uw)


def row (d : Labels (Cross G)) (v : V) : Set67 := fun i => d.L i ∧ d.left i = v

def rest (d : Labels (Cross G)) (v : V) : Set67 := fun i => d.L i ∧ d.left i ≠ v

variable {d : Labels (Cross G)}

theorem row_size (k : K4Free G) (cap : Cap G) (d : Labels (Cross G)) (v : V) :
    count (row d v) ≤ 5 := by
  have size : (count (row d v) : Int) ≤ total (fun x => keep (x = v) 5) := by
    have eq := d.account (fun i => decide (d.left i = v))
    simp only [Link.size,decide_eq_true_eq] at eq
    unfold row
    rw [eq]
    apply total_le
    intro x
    rw [indicator]
    by_cases h : x = v ∧ active G x
    · have low := Lower33.minJ k x h.2
      have high := degree_le k cap x
      have part := active_split h.2
      have le : count (fun y => Cross G x y ∧ d.left (d.tag x y) = v) ≤
          into (marked G) (complement (active G)) x := count_mono fun _ a => a.1.2
      simp only [keep,if_pos h.1]
      exact Int.le_trans (Int.ofNat_le.mpr le) (by omega)
    · rw [count_empty (by
        intro y e
        exact h ⟨(d.hit x y e.1).2.1.symm.trans e.2,e.1.1⟩)]
      unfold keep
      split <;> omega
  rw [total_keep,count_singleton] at size
  omega

theorem bad_row (d : Labels (Cross G)) (odd : ¬ Link.Bip (outer d) d.L) :
    ∃ v, ¬ Link.Bip (graph d) (row d v) := by
  apply Classical.byContradiction
  intro no
  have good (v : V) : Link.Bip (graph d) (row d v) :=
    Classical.byContradiction fun n => no ⟨v,n⟩
  apply odd
  let p := fun v => Classical.choose (good v)
  refine ⟨fun i => p (d.left i) i,?_⟩
  intro i j hi hj ij
  change p (d.left i) i ≠ p (d.left j) j
  rw [← ij.1]
  exact Classical.choose_spec (good (d.left i)) i j ⟨hi,rfl⟩ ⟨hj,ij.1.symm⟩ (.inl ij)


def lifted (d : Labels (Cross G)) (c : Triple) : Triple :=
  fun k i j => c k (d.right i) (d.right j)

/-- Permit the fixed exterior bits to be unrestricted outside mixed chords. -/
theorem freeze (k : K4Free G) (n : count (row d v) = 5)
    (adm : Admissible G (outside G) c) (need : Needed G (outside G) c) :
    ∃ u, Legal (graph d) (row d v) (lifted d c) u ∧ copies (row d v) u ≤ 7 := by
  have tf : WitnessCore.TriangleFreeOn (graph d) (row d v) :=
    fun i j l hi hj hl => triangleFree k d i j l hi.1 hj.1 hl.1
  have cov (i j) (hi : row d v i) (hj : row d v j) (e : (graph d).adj i j) :
      Covered (lifted d c) i j := by
    have eq := hi.2.trans hj.2.symm
    have xy := (e.resolve_right fun h => G.loopless _ (eq ▸ h.2)).2
    obtain ⟨active,oi,xi⟩ := d.valid i hi.1
    obtain ⟨_,oj,xj⟩ := d.valid j hj.1
    have yj : (marked G).adj (d.left i) (d.right j) := eq.symm ▸ xj
    exact need _ (fun h => h active) _ _ ⟨⟨xy,_,xi.1,yj.1⟩,oi,oj⟩ xi yj
  obtain ⟨u,leg,_,le⟩ := covering_extension tf (by omega) (lifted d c)
    (fun l i j => (adm l).1 _ _) cov
  rw [n] at le
  exact ⟨u,leg,le⟩


/-- An extra crossing that conflicts with this row has just one possible
third edge. Its endpoints are the two active labels. -/
def forced (d : Labels (Cross G)) (v : V) (i : V) :=
  G.adj (d.left i) v ∧ G.adj v (d.right i)

theorem independent (k : K4Free G) (d : Labels (Cross G)) (v : V)
    (i j : V) (hi : rest d v i) (hj : rest d v j)
    (fi : forced d v i) (fj : forced d v j) : ¬ (graph d).adj i j := by
  have a := (d.valid i hi.1).2.2.1
  have b := (d.valid j hj.1).2.2.1
  rintro (⟨e,h⟩|⟨e,h⟩)
  · exact k _ _ _ _ fi.1 a (e.symm ▸ b) ⟨fi.2,h,G.symm fj.2⟩
  · exact k _ _ _ _ (G.symm fi.2) (G.symm a) (G.symm (e.symm ▸ b)) ⟨G.symm fi.1,h,fj.1⟩

theorem must (i j : V) (hi : rest d v i) (hj : row d v j) (e : (graph d).adj i j) :
    forced d v i := by
  have h := e.resolve_left fun a => hi.2 (a.1.trans hj.2)
  have b := (d.valid j hj.1).2.2.1
  exact ⟨hj.2 ▸ h.2,by rw [← hj.2,h.1]; exact b⟩

noncomputable def glue (d : Labels (Cross G)) (v : V) (u : Spokes) (p : V → Bool) : Spokes :=
  fun i j => if d.left j = v then u i j else p j

def valid (d : Labels (Cross G)) (a : Paint) (c : Triple) (p : Spokes) :=
  Legal (graph d) d.L (fun l => chord d a (c l)) p


variable {u : Spokes} {p : V → Bool} {a : Paint}

theorem validGlue (h : Legal (graph d) (row d v) (lifted d c) u)
    (sym : ∀ x y, a x y = a y x)
    (force : ∀ i, rest d v i → forced d v i → p i = !(a (d.left i) v))
    (sep : ∀ i j, rest d v i → rest d v j → (graph d).adj i j → p i ≠ p j) :
    valid d a c (glue d v u p) := by
  intro l i j hi hj ij
  by_cases ai : d.left i = v
  · by_cases aj : d.left j = v
    · simpa only [glue,ai,aj,if_true,chord,lifted] using h l _ _ ⟨hi,ai⟩ ⟨hj,aj⟩ ij
    · have q := force j ⟨hj,aj⟩ (must j i ⟨hj,aj⟩ ⟨hi,ai⟩ ((graph d).symm ij))
      simp [glue,ai,aj,Ne.symm aj,chord,q,sym v (d.left j)]
  · by_cases aj : d.left j = v
    · have q := force i ⟨hi,ai⟩ (must i j ⟨hi,ai⟩ ⟨hj,aj⟩ ij)
      simp [glue,ai,aj,chord,q]
    · simp only [glue,if_neg ai,if_neg aj]
      exact fun bad => sep i j ⟨hi,ai⟩ ⟨hj,aj⟩ ij (bad.1.trans bad.2)


def charge (d : Labels (Cross G)) (v : V) (u : Spokes) (l : Fin 3) (j : V) : Nat :=
  if d.left j = v then if u l j then 2 else 0 else 1

private theorem charge_eq (d : Labels (Cross G)) (v : V) (u : Spokes) (l : Fin 3) :
    total (fun j => keep (d.L j) (charge d v u l j : Int)) =
      2 * (used (row d v) u l : Int) + count (rest d v) := by
  unfold used
  rw [← indicator, ← indicator, ← total_mul, ← total_add]
  apply total_congr
  intro j
  by_cases h : d.L j <;> by_cases e : d.left j = v <;> cases t : u l j <;>
    simp [keep,charge,row,rest,h,e,t]

theorem budget (n : count (row d v) = 5) (low : copies (row d v) u ≤ 7) :
    total (fun j => keep (d.L j)
      ((charge d v u 0 j : Int) + charge d v u 1 j + charge d v u 2 j)) ≤
      3 * (count d.L : Int) := by
  have split (j : V) :
      keep (d.L j) ((charge d v u 0 j : Int) + charge d v u 1 j + charge d v u 2 j) =
      keep (d.L j) (charge d v u 0 j) + keep (d.L j) (charge d v u 1 j) +
      keep (d.L j) (charge d v u 2 j) := by
    by_cases h : d.L j <;> simp [keep,h]
  simp only [split,total_add,charge_eq]
  have sep : count (row d v) + count (rest d v) ≤ count d.L :=
    count_disjoint_le (fun _ h => h.1) (fun _ h => h.1) (fun _ a b => b.2 a.2)
  unfold copies at low
  omega

end Odd


open Odd in
/-- A fixed budget at every crossing survives any fresh choice of symmetric
active bits. Restricting the resulting assignments keeps those costs on
all surviving crossings. Only the total over all three pairs is bounded. -/
theorem odd_pair {G : Host} {d : Labels (Cross G)} {c : Triple}
    (k : K4Free G) (cap : Cap G) (seven : count d.L ≤ 7)
    (odd : ¬ Link.Bip (outer d) d.L)
    (adm : Admissible G (outside G) c) (need : Needed G (outside G) c) :
    ∃ w : Fin 3 → V → Nat,
      (total (fun j => keep (d.L j) ((w 0 j : Int) + w 1 j + w 2 j)) ≤ 3 * (count d.L : Int)) ∧
      ∀ a : Paint, (∀ i j, a i j = a j i) → ∃ p q : Spokes,
        Legal (graph d) d.L (fun l => chord d a (c l)) p ∧
        Legal (graph d) d.L (fun l => chord d (fun x y => !a x y) (c l)) q ∧
        ∀ l j, d.L j → ((if p l j then 1 else 0 : Nat) + if q l j then 1 else 0) = w l j := by
  obtain ⟨v,bad⟩ := bad_row d odd
  have tf : WitnessCore.TriangleFreeOn (graph d) (row d v) :=
    fun i j l hi hj hl => triangleFree k d i j l hi.1 hj.1 hl.1
  have n := five tf (row_size k cap d v) bad
  obtain ⟨u,h,low⟩ := freeze k n adm need
  have sep : count (row d v) + count (rest d v) ≤ count d.L :=
    count_disjoint_le (fun _ e => e.1) (fun _ e => e.1) (fun _ r s => s.2 r.2)
  have few : count (rest d v) ≤ 2 := by omega
  refine ⟨charge d v u,budget n low,?_⟩
  intro a sym
  obtain ⟨p,force,cut⟩ := pairCut few (forced d v) (fun i => !(a (d.left i) v))
    (independent k d v)
  refine ⟨glue d v u p,glue d v u (Link.flip p),validGlue h sym force cut,?_,?_⟩
  · apply validGlue h
    · exact fun i j => congrArg Bool.not (sym i j)
    · intro i hi fi
      exact congrArg Bool.not (force i hi fi)
    · intro i j hi hj ij
      simpa [Link.flip] using cut _ _ hi hj ij
  · intro l j _
    by_cases e : d.left j = v <;> cases x : u l j <;> cases y : p j <;>
      simp [glue,Link.flip,charge,e,x,y]

end Erdos151.Order67.Selection32.Conflict
