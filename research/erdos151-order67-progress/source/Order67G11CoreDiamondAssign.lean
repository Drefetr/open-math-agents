import Order67G11CoreDiamondFrame

/-! The same exterior colouring is used in the four link instances. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {x y z w : Fin n} {O : Fin n → Prop}

structure Instance where
  bank : List Nat
  X : List (List Nat)
  Z : List (List Nat)
  F : List Nat
  bankOK' : bankOK bank = true
  centerOK' : centerOK X F = true
  leafOK' : leafOK Z F = true
  test : ∀ y ∈ allowed8, localOK bank X Z (fun i j => i != j && Nine.atBit y i j) = true

theorem checked (d : Instance) (ch : Chart Q x 8) (i j : V)
    (ij : Q.Adj (ch.f i) (ch.f j)) (di : deg (R ch) i ≤ 3) (dj : deg (R ch) j ≤ 3) :
    shape d.bank d.Z (R ch) [i,j] [] i j 0 16 = true ∧
      ∀ k : V, j ≠ k → Q.Adj (ch.f i) (ch.f k) → deg (R ch) k ≤ 3 →
        shape d.bank d.X (R ch) [i,j,k] ((ports (R ch) [i,j,k] i).map (fun t => (t,0)))
          j k 1 32 = true := by
  have good : localOK d.bank d.X d.Z (R ch) = true := by
    obtain ⟨y,hy,eq⟩ := ch.allowed
    unfold R
    rw [eq]
    exact d.test y hy
  have q := List.all_eq_true.mp (List.all_eq_true.mp good i (List.mem_finRange _))
    j (List.mem_finRange _)
  have h := (at_R (ch:=ch)).mpr ij
  simp only [entry,h,Bool.not_true,decide_eq_false (show ¬4 ≤ deg (R ch) i by omega),
    decide_eq_false (show ¬4 ≤ deg (R ch) j by omega),Bool.false_or,Bool.and_eq_true] at q
  refine ⟨q.1,?_⟩
  intro k ne ik dk
  have h' := (at_R (ch:=ch)).mpr ik
  simpa only [show (j == k) = false from beq_eq_false_iff_ne.mpr ne,h',Bool.not_true,
    decide_eq_false (show ¬4 ≤ deg (R ch) k by omega),Bool.false_or] using
    List.all_eq_true.mp q.2 k (List.mem_finRange _)

def CenterRow (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (x y z w : Fin n)
    (c : Fin n → Fin n → Bool) (a : Nat) :=
  ∃ f, Fan Q O x c f ∧ (∀ u ∈ common Q O x y, f u = bit a 0) ∧
    Tracks (common Q O x z) f 1 a ∧ Tracks (common Q O x w) f 3 a

def LeafRow (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (z x y : Fin n)
    (c : Fin n → Fin n → Bool) (a : Nat) :=
  ∃ f, Fan Q O z c f ∧ Tracks (common Q O z x) f 0 a ∧ Tracks (common Q O z y) f 2 a

theorem get_center (inst : Instance) (core : Critical G Q)
    (dx : Q.degree x = 8) (dy : Q.degree y = 8) (dz : Q.degree z = 8) (dw : Q.degree w = 8)
    (xy : Q.Adj x y) (xz : Q.Adj x z) (xw : Q.Adj x w)
    (yz : Q.Adj y z) (yw : Q.Adj y w) (ne : z ≠ w)
    (ext : ∀ v, Q.Adj x v → (O v ↔ v ≠ y ∧ v ≠ z ∧ v ≠ w))
    (c : Fin n → Fin n → Bool) (sym : ∀ u v, c u v = c v u) :
    ∃ L ∈ inst.X, ∀ a ∈ L, CenterRow Q O x y z w c a := by
  obtain ⟨ch⟩ := chart_exists core (active_of_adj xy.symm) dx (by decide) plan8 checked8
  obtain ⟨i,rfl⟩ := ch.onto y xy
  obtain ⟨j,rfl⟩ := ch.onto z xz
  obtain ⟨k,rfl⟩ := ch.onto w xw
  have outside : Exterior ch [i,j,k] O := by
    intro t
    rw [ext _ (ch.adj t)]
    simp [ch.inj.eq_iff]
  have di := small_degree core ch dx i dy
  have dj := small_degree core ch dx j dz
  have dk := small_degree core ch dx k dw
  have jk : j ≠ k := ne ∘ congrArg ch.f
  have top := (checked inst ch i j yz di dj).2 k jk yw dk
  have pi := (port_count (D:=[i,j,k]) di (by simp : j ∈ [i,j,k])
    (at_R.mpr yz)).2 k (by simp) jk (at_R.mpr yw)
  have pj := (port_count (D:=[i,j,k]) dj (by simp : i ∈ [i,j,k]) (at_R.mpr yz.symm)).1
  have pk := (port_count (D:=[i,j,k]) dk (by simp : i ∈ [i,j,k]) (at_R.mpr yw.symm)).1
  obtain ⟨L,hL,u⟩ := actual_shape inst.bankOK' outside (unique_zero pi)
    (by intro a t h; obtain ⟨l,_,e⟩ := List.mem_map.mp h; cases e; decide)
    pj pk c sym top
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨f,hf,p,q,r⟩ := u a ha
  refine ⟨f,hf,?_,q,r⟩
  intro v hv
  rw [← port_image outside i] at hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  exact p l 0 (List.mem_map.mpr ⟨l,List.mem_toFinset.mp hl,rfl⟩)

theorem get_leaf (inst : Instance) (core : Critical G Q)
    (dx : Q.degree x = 8) (dy : Q.degree y = 8) (dz : Q.degree z = 8)
    (xy : Q.Adj x y) (xz : Q.Adj x z) (yz : Q.Adj y z)
    (ext : ∀ v, Q.Adj z v → (O v ↔ v ≠ x ∧ v ≠ y))
    (c : Fin n → Fin n → Bool) (sym : ∀ u v, c u v = c v u) :
    ∃ L ∈ inst.Z, ∀ a ∈ L, LeafRow Q O z x y c a := by
  obtain ⟨ch⟩ := chart_exists core (active_of_adj xz) dz (by decide) plan8 checked8
  obtain ⟨i,rfl⟩ := ch.onto x xz.symm
  obtain ⟨j,rfl⟩ := ch.onto y yz.symm
  have outside : Exterior ch [i,j] O := by
    intro t
    rw [ext _ (ch.adj t)]
    simp [ch.inj.eq_iff]
  have di := small_degree core ch dz i dx
  have dj := small_degree core ch dz j dy
  have top := (checked inst ch i j xy di dj).1
  have pi := (port_count (D:=[i,j]) di (by simp : j ∈ [i,j]) (at_R.mpr xy)).1
  have pj := (port_count (D:=[i,j]) dj (by simp : i ∈ [i,j]) (at_R.mpr xy.symm)).1
  obtain ⟨L,hL,u⟩ := actual_shape inst.bankOK' outside (P:=[]) (by simp [Unique])
    (by simp) pi pj c sym top
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨f,hf,_,q,r⟩ := u a ha
  exact ⟨f,hf,q,r⟩

#print axioms get_center
#print axioms get_leaf
end Erdos151.Order67.G11Core.Diamond
