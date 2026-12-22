import Order67G11PairEntries
import Order67G11PairGraph

/-! The local dual bound. The signed terms are identities for the same
root. The two nonnegative coefficients use the two deletion bounds. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph TriangleFloor
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

theorem other_degrees (x : Fin n) :
    (∑ y ∈ G.neighborFinset x, G.degree y) +
      (∑ y ∈ far G x, G.degree y) + G.degree x = 2*G.edgeFinset.card := by
  have cover : G.neighborFinset x ∪ far G x = univ.erase x := by
    ext y
    simp only [mem_union,mem_neighborFinset,mem_far,mem_erase,mem_univ,and_true]
    exact ⟨fun h => h.elim (fun e => e.ne.symm) And.left,
      fun ne => or_iff_not_imp_left.mpr fun miss => ⟨ne,miss⟩⟩
  have dis : Disjoint (G.neighborFinset x) (far G x) := by
    exact disjoint_left.mpr fun _ h k => ((mem_far G).mp k).2 ((G.mem_neighborFinset _ _).mp h)
  rw [← sum_union dis,cover, sum_erase_add _ _ (mem_univ x),G.sum_degrees_eq_twice_card_edges]

def rowProblem (s n e : Nat) (first second : List Nat) : Problem :=
  ⟨s+2,n,e,first,second⟩

theorem charge_le {p : Problem} (b : Book) (x : Fin n)
    (hs : (far G x).card = p.size (G.degree x))
    (hd : (∑ y ∈ G.neighborFinset x, G.degree y) +
      (∑ y ∈ far G x, G.degree y) + G.degree x = 2*p.edges)
    (hc : (∑ y ∈ far G x, common G x y) + G.degree x =
      ∑ y ∈ G.neighborFinset x, G.degree y)
    (h1 : (∑ y ∈ G.neighborFinset x, G.degree y) + p.floor (G.degree x) ≤ p.edges)
    (h2 : (∑ y ∈ far G x, p.penalty (G.degree x) (G.degree y - common G x y)) +
      p.size (G.degree x) * (∑ y ∈ G.neighborFinset x, G.degree y) ≤ p.size (G.degree x)*p.edges) :
    p.vertex b (G.degree x) +
      (∑ y ∈ G.neighborFinset x, p.adjacent b (G.degree x) (G.degree y)) +
      (∑ y ∈ far G x, p.distant b (G.degree x) (G.degree y) (common G x y)) ≤
    b.base + b.slope * G.degree x := by
  let k := b.rate (G.degree x)
  have d := congrArg (Int.ofNat) hd
  have c := congrArg (Int.ofNat) hc
  have r := Int.ofNat_le.mpr h1
  have t := Int.ofNat_le.mpr h2
  simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at d c r t
  simp only [Problem.vertex,Problem.adjacent,Problem.distant,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul,hs,card_neighborFinset_eq_degree]
  have l1 := mul_le_mul_of_nonneg_left r (Int.natCast_nonneg k.one)
  have l2 := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg k.two)
  have ed := congrArg (fun z : Int => k.degree * z) d
  have ec := congrArg (fun z : Int => k.common * z) c
  dsimp [k] at l1 l2 ed ec
  linarith only [l1,l2,ed,ec]

end Erdos151.Order67.G11.Pair
