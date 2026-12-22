import order67_lean.reduction.Invariants
import order67_lean.certificates.Root

/-! Oriented counts on labelled spanning relations. A deleted vertex becomes
an isolate. The live domain separately determines the order and independence cap. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates
open scoped Classical
noncomputable section

abbrev V := Fin 67
abbrev Net := Graph V
abbrev Domain := V → Prop
def allV : Domain := fun _ => True
def vertices (S : Domain) := (List.finRange 67).filter fun x => decide (S x)
def sigma (S : Domain) (f : V → Int) := sumBy f (vertices S)
def gate (P : Prop) (a : Int) : Int := if P then a else 0

variable {S T : Domain} {G H : Net}

@[simp] theorem mem_vertices (x : V) : x ∈ vertices S ↔ S x := by simp [vertices]
theorem size_vertices (S : Domain) : (vertices S).length = count S := rfl

theorem split_count (S T : Domain) :
    count (fun x => S x ∧ T x) + count (fun x => S x ∧ ¬T x) = count S := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.1) (fun _ h => h.1) (fun _ h k => k.2 h.2)
  · exact count_cover_le (fun x h => (Classical.em (T x)).imp (And.intro h) (And.intro h))

theorem sigma_congr (h : ∀ x, S x → f x = g x) : sigma S f = sigma S g := by
  unfold sigma
  suffices ∀ l : List V, (∀ x ∈ l, S x) → sumBy f l = sumBy g l from
    this _ (fun _ e => (mem_vertices _).mp e)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro hl
    rw [sumBy, sumBy, h x (hl x (by simp)), ih (fun u hu => hl u (by simp [hu]))]

theorem sigma_le {f g : V → Int} (h : ∀ x, S x → f x ≤ g x) : sigma S f ≤ sigma S g := by
  unfold sigma
  suffices ∀ l : List V, (∀ x ∈ l, S x) → sumBy f l ≤ sumBy g l from
    this _ (fun _ e => (mem_vertices _).mp e)
  intro l
  induction l with
  | nil => intro _; exact Int.le_refl _
  | cons x l ih =>
    intro hl
    exact Int.add_le_add (h x (hl x (by simp))) (ih (fun u hu => hl u (by simp [hu])))

theorem sigma_add (S : Domain) (f g : V → Int) :
    sigma S (fun x => f x + g x) = sigma S f + sigma S g := by
  unfold sigma
  induction vertices S with
  | nil => rfl
  | cons _ _ ih => rw [sumBy, sumBy, sumBy, ih]; omega

theorem sigma_mul (S : Domain) (a : Int) (f : V → Int) :
    sigma S (fun x => a * f x) = a * sigma S f := by
  unfold sigma
  induction vertices S with
  | nil => simp [sumBy]
  | cons _ _ ih => rw [sumBy, sumBy, ih, Int.mul_add]

theorem sigma_const (S : Domain) (a : Int) :
    sigma S (fun _ => a) = (count S : Int) * a := by
  rw [← size_vertices]
  unfold sigma
  induction vertices S with
  | nil => simp [sumBy]
  | cons _ _ ih =>
    rw [sumBy, ih, List.length_cons, Int.natCast_add, Int.add_mul, Int.natCast_one,
      Int.one_mul, Int.add_comm]

theorem mask (S : Domain) (f : V → Int) :
    sigma S f = sigma allV (fun x => gate (S x) (f x)) := by
  unfold sigma vertices
  conv => rhs; arg 2; rw [List.filter_eq_self.mpr (by intro _ _; exact decide_eq_true trivial)]
  induction List.finRange 67 with
  | nil => rfl
  | cons x l ih =>
    by_cases h : S x <;> simp [h, gate, sumBy, ih]

theorem sigma_split (S T : Domain) (f : V → Int) :
    sigma (fun x => S x ∧ T x) f + sigma (fun x => S x ∧ ¬T x) f = sigma S f := by
  rw [mask, mask (fun x => S x ∧ ¬T x), ← sigma_add, mask S]
  apply sigma_congr
  intro x _
  by_cases hs : S x <;> by_cases ht : T x <;> simp [gate,hs,ht]

theorem sigma_swap (S T : Domain) (f : V → V → Int) :
    sigma S (fun x => sigma T (f x)) = sigma T (fun y => sigma S (fun x => f x y)) := by
  unfold sigma
  induction vertices S with
  | nil =>
    change 0 = sigma T (fun _ => 0)
    simp [sigma_const]
  | cons x l ih =>
    rw [sumBy, ih]
    exact (sigma_add T (f x) (fun y => sumBy (fun u => f u y) l)).symm

def d (G : Net) (x : V) : Int := degree G x
def arc (G : Net) (x y : V) := gate (G.adj x y) 1
def hits (G : Net) (C : Domain) (x : V) := sigma C (arc G x)
def vol (G : Net) (C : Domain) := sigma C (d G)
def edges (G : Net) := sigma allV fun x =>
  sigma allV fun y => gate (x < y) (arc G x y)

theorem arc_symm (G : Net) (x y : V) : arc G x y = arc G y x := by
  simp [arc, show G.adj x y ↔ G.adj y x from ⟨G.symm, G.symm⟩]

theorem hits_count (G : Net) (C : Domain) (x : V) :
    hits G C x = (count fun y => G.adj x y ∧ C y : Int) := by
  rw [show (count fun y => G.adj x y ∧ C y : Int) =
      sigma (fun y => G.adj x y ∧ C y) (fun _ => 1) by rw [sigma_const, Int.mul_one]]
  unfold hits
  rw [mask, mask (fun y => G.adj x y ∧ C y)]
  apply sigma_congr
  intro y _
  by_cases h : C y <;> simp [arc,gate,h]

theorem hits_all (G : Net) (x : V) : hits G allV x = d G x := by
  simp [hits_count, allV, d, degree]

theorem handshake (G : Net) : vol G allV = 2 * edges G := by
  unfold edges vol
  rw [Int.two_mul]
  conv => rhs; lhs; rw [sigma_swap allV allV (fun x y => gate (x < y) (arc G x y))]
  rw [← sigma_add]
  apply sigma_congr
  intro x _
  rw [← hits_all, hits, ← sigma_add]
  apply sigma_congr
  intro y _
  rw [arc_symm G y x]
  rcases Nat.lt_trichotomy x.val y.val with h|h|h
  · simp [gate, show x < y from h, show ¬ (y < x) from Nat.not_lt.mpr (Nat.le_of_lt h)]
  · have : x = y := Fin.ext h
    subst y
    simp [gate,arc,G.loopless]
  · simp [gate, show y < x from h, show ¬ (x < y) from Nat.not_lt.mpr (Nat.le_of_lt h)]

def within (G : Net) (S : Domain) : Net where
  adj x y := G.adj x y ∧ S x ∧ S y
  symm h := ⟨G.symm h.1,h.2.2,h.2.1⟩
  loopless x h := G.loopless x h.1

def outside (G : Net) (x : V) : Domain := fun y => y ≠ x ∧ ¬G.adj x y
def On (G : Net) (S : Domain) := ∀ ⦃x y⦄, G.adj x y → S x
def Independent (G : Net) (S : Domain) := ∀ ⦃x y⦄, S x → S y → ¬G.adj x y
def TF (G : Net) := ∀ x y z, ¬ Tri G x y z
def Alpha (G : Net) (S : Domain) (k : Nat) :=
  ∀ T, (∀ x, T x → S x) → Independent G T → count T ≤ k

theorem vol_on (h : On G S) : vol G S = vol G allV := by
  unfold vol
  rw [mask]
  apply sigma_congr
  intro x _
  by_cases hx : S x
  · simp [gate,hx]
  · have z : degree G x = 0 := count_empty fun _ e => hx (h e)
    simp [gate, hx, d, z]

/-- Restrict the second index of the incidence sum to the neighbours of x. -/
theorem neighbour_sum (G : Net) (x : V) (f : V → Int) :
    sigma (G.adj x) f = sigma allV (fun y => arc G x y * f y) := by
  rw [mask]
  apply sigma_congr
  intro y _
  by_cases h : G.adj x y <;> simp [arc, gate,h]

theorem squares (G : Net) :
    sigma allV (fun x => vol G (G.adj x)) = sigma allV (fun y => d G y * d G y) := by
  unfold vol
  simp only [neighbour_sum]
  rw [sigma_swap allV allV (fun x y => arc G x y * d G y)]
  apply sigma_congr
  intro y _
  have e : (fun x => arc G x y * d G y) = (fun x => d G y * arc G y x) := by
    funext x
    rw [arc_symm, Int.mul_comm]
  rw [e, sigma_mul, ← hits_all G y]
  rfl

/-- The closed neighbourhood removes exactly those edges with one end in F.
For an endpoint in C count the whole degree, then count all ends back in C. -/
theorem loss (le : Reduction.Sub G H) (v : V) (ind : Independent H (H.adj v)) (C : Domain) :
    vol G C = vol (within G (outside H v)) C +
      sigma (H.adj v) (fun x => gate (C x) (d G x) + hits G C x) := by
  let F := H.adj v
  let A := within G (outside H v)
  have term (x y : V) : arc G x y = arc A x y +
      (gate (F x) (arc G x y) + gate (F y) (arc G y x)) := by
    rw [arc_symm G y x]
    by_cases e : G.adj x y
    · have ne : ¬ (F x ∧ F y) := fun h => ind h.1 h.2 (le e)
      by_cases fx : F x
      · have fy := fun hy => ne ⟨fx,hy⟩
        simp [A,within,outside,arc,gate,e,show H.adj v x from fx, F,
          show ¬H.adj v y from fy]
      by_cases fy : F y
      · simp [A,within,outside,arc,gate,e,show ¬H.adj v x from fx, F,
          show H.adj v y from fy]
      have nx : x ≠ v := by intro z; subst x; exact fy (le e)
      have ny : y ≠ v := by intro z; subst y; exact fx (H.symm (le e))
      simp [A,within,outside,arc,gate,e,nx,ny,F,show ¬H.adj v x from fx,show ¬H.adj v y from fy]
    · simp [arc, A, within, e,gate]
  have row (x : V) :
      d G x = d A x + (gate (F x) (d G x) + sigma F (fun y => arc G y x)) := by
    rw [← hits_all, ← hits_all A, hits, hits, mask F]
    have k : gate (F x) (sigma allV (arc G x)) =
        sigma allV (fun y => gate (F x) (arc G x y)) := by
      by_cases h : F x <;> simp [gate,h,sigma_const]
    rw [k, ← sigma_add, ← sigma_add]
    exact sigma_congr fun y _ => term x y
  have k : sigma C (fun x => gate (F x) (d G x)) =
      sigma F (fun x => gate (C x) (d G x)) := by
    rw [mask, mask F]
    apply sigma_congr
    intro x _
    by_cases h : F x <;> simp [gate,h]
  unfold vol
  rw [sigma_congr (S := C) (fun x _ => row x), sigma_add, sigma_add, k,
      sigma_swap C F (fun x y => arc G y x), sigma_add F]
  rfl

end
end Erdos151.Order67.Host38
