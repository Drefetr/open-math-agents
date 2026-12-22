import Order67G11PairPrices

/-! Read a checked price on each vertex and on each undirected pair. -/
namespace Erdos151.Order67.G11.Pair
namespace Problem

structure Valid (p : Problem) (b : Book) (w : Nat → Nat) (target : Nat) : Prop where
  scale : 0 < b.scale
  budget : b.base * p.order + b.slope * (2*(p.edges : Int)) < (b.scale : Int) * ((target : Int) + 1)
  point : ∀ i, i ≤ p.cap → p.floor i ≤ p.edges → (b.scale : Int)*w i ≤ p.vertex b i
  edge : ∀ i j, i ≤ p.cap → j ≤ p.cap → p.floor i ≤ p.edges → p.floor j ≤ p.edges →
    0 < i → 0 < j → 0 ≤ p.adjacent b i j + p.adjacent b j i
  far : ∀ i j c, i ≤ p.cap → j ≤ p.cap → p.floor i ≤ p.edges → p.floor j ≤ p.edges →
    c ≤ min i j → i-c < p.cap → j-c < p.cap → 0 ≤ p.distant b i j c + p.distant b j i c

private theorem at_index {z i : Nat} {f : Nat → Bool}
    (ok : (List.range (z+1)).all f = true) (hi : i ≤ z) : f i = true :=
  List.all_eq_true.mp ok _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem sound {p : Problem} {b : Book} {w : Nat → Nat} {target : Nat}
    (ok : p.verify b w target = true) : p.Valid b w target := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have atRoot (i) (hi : i ≤ p.cap) (low : p.floor i ≤ p.edges) :=
    at_index ok.2 hi
  have pair {i j : Nat} (hi : i ≤ p.cap) (hj : j ≤ p.cap)
      (low : p.floor i ≤ p.edges) (low' : p.floor j ≤ p.edges) :
      p.checkPairs b i j = true := by
    have h := atRoot i hi low
    rw [checkRoot,if_pos low,Bool.and_eq_true] at h
    simpa only [if_pos low'] using at_index h.2 hj
  refine ⟨ok.1.1,ok.1.2,?_,?_,?_⟩
  · intro i hi low
    have h := atRoot i hi low
    rw [checkRoot,if_pos low,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  · intro i j hi hj low low' pi pj
    have h := pair hi hj low low'
    rw [checkPairs,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (h.1.resolve_left (Nat.ne_of_gt pi)).resolve_left (Nat.ne_of_gt pj)
  · intro i j c hi hj low low' hc a g
    have h := pair hi hj low low'
    rw [checkPairs,Bool.and_eq_true] at h
    have test := of_decide_eq_true (at_index h.2 hc)
    exact (test.resolve_left (Nat.not_le.mpr a)).resolve_left (Nat.not_le.mpr g)

end Problem
end Erdos151.Order67.G11.Pair
