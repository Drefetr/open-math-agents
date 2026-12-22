import order67_lean.master.DoubleIncidence36

/-! Two anchors, two other zeros and six disjoint users force fifteen
edges in the link. Their four losses leave room for only thirteen. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices Busy35
open scoped Classical
variable {G : Host} {x a b c p q : V} {R T : Set67}

private theorem lost_four (f : Facts G) (part : Exterior G)
    (hb : Pure.zeros G x b) (hc : Pure.zeros G x c) (tri : Reduction.Tri G a b c)
    (ap : (marked G).adj a p) (aq : (marked G).adj a q) (pq : p ≠ q)
    (bp : Reduction.Bare G x p) (bq : Reduction.Bare G x q) :
    loss G b + loss G c + loss G p + loss G q ≤ neighbours (marked G) (loss G) a := by
  have pt (v : V) : Exterior41.total (fun y => keep (y = v) (loss G v)) = loss G v := by
    rw [total_keep,count_singleton]; simp
  rw [← pt b,← pt c,← pt p,← pt q,← total_add,← total_add,← total_add]
  apply Exterior41.total_le
  intro y
  have bc : b ≠ c := fun e => G.loopless _ (e ▸ tri.2.1)
  have n1 : b ≠ p := fun e => hb.2.1 (e.symm ▸ bp.1)
  have n2 : b ≠ q := fun e => hb.2.1 (e.symm ▸ bq.1)
  have n3 : c ≠ p := fun e => hc.2.1 (e.symm ▸ bp.1)
  have n4 : c ≠ q := fun e => hc.2.1 (e.symm ▸ bq.1)
  by_cases yb : y = b
  · subst y; simp [keep,bc,n1,n2,tri.mark]
  by_cases yc : y = c
  · subst y; simp [keep,yb,n3,n4,(marked G).symm tri.marked_tri.2.2]
  by_cases yp : y = p
  · subst y; simp [keep,yb,yc,pq,ap]
  by_cases yq : y = q
  · subst y; simp [keep,yb,yc,yp,aq]
  by_cases ay : (marked G).adj a y
  · simpa [keep,yb,yc,yp,yq,ay] using (loss_nonneg f part ay)
  simp [keep,yb,yc,yp,yq,ay]

private theorem twelve_hits (ap : (marked G).adj a p) (aq : (marked G).adj a q)
    (pq : p ≠ q) (bp : Reduction.Bare G x p) (bq : Reduction.Bare G x q)
    (dis : ∀ i, R i → ¬ T i)
    (ru : ∀ i, R i → users G x a i) (tu : ∀ i, T i → users G x a i)
    (rr : ∀ i, R i → (G.adj i b ∨ G.adj i c) ∧ (G.adj i p ∨ G.adj i q))
    (tt : ∀ i, T i → G.adj i p ∧ G.adj i q) :
    (count R : Int)*2 + (count T : Int)*2 ≤
      mass G (users G x a) (anchors G x a) + mass G (users G x a) (others b c) := by
  have hp : anchors G x a p := ⟨bp,ap.1⟩
  have hq : anchors G x a q := ⟨bq,aq.1⟩
  unfold mass
  rw [← total_keep,← total_keep,← total_add,← total_add]
  apply Exterior41.total_le
  intro i
  by_cases r : R i
  · have m : 1 ≤ into G (others b c) i := by
      rcases (rr i r).1 with e|e
      · exact first_hit (.inl rfl) e
      exact first_hit (.inr rfl) e
    have n : 1 ≤ into G (anchors G x a) i := by
      rcases (rr i r).2 with e|e
      · exact first_hit hp e
      exact first_hit hq e
    simp only [keep,if_pos r,if_neg (dis i r),if_pos (ru i r)]
    omega
  by_cases t : T i
  · have n : count (fun j => j = p) + count (fun j => j = q) ≤
        into G (anchors G x a) i :=
      count_disjoint_le (fun _ e => e.symm ▸ And.intro hp (tt i t).1)
        (fun _ e => e.symm ▸ And.intro hq (tt i t).2)
        (fun _ e h => pq (e.symm.trans h))
    rw [count_singleton,count_singleton] at n
    simp only [keep,if_neg r,if_pos t,if_pos (tu i t)]
    omega
  by_cases u : users G x a i <;> simp [keep,r,t,u]
  omega

theorem tightZero (f : Facts G) (part : Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : Pure.zeros G x a) (hb : Pure.zeros G x b) (hc : Pure.zeros G x c)
    (tri : Reduction.Tri G a b c) (acore : degree G a = 13)
    (am : degree (marked G) a = 10) (atwo : highBare G a = 2)
    (ap : (marked G).adj a p) (aq : (marked G).adj a q) (pq : p ≠ q)
    (bp : Reduction.Bare G x p) (bq : Reduction.Bare G x q)
    (lb : 3 ≤ loss G b) (lc : 3 ≤ loss G c) (lp : 4 ≤ loss G p) (lq : 4 ≤ loss G q)
    (nr : count R = 4) (nt : count T = 2) (dis : ∀ i, R i → ¬ T i)
    (ru : ∀ i, R i → users G x a i) (tu : ∀ i, T i → users G x a i)
    (rr : ∀ i, R i → (G.adj i b ∨ G.adj i c) ∧ (G.adj i p ∨ G.adj i q))
    (tt : ∀ i, T i → G.adj i p ∧ G.adj i q) : False := by
  have bare : Reduction.bareDegree G a = 3 := by have := degree_split G a; omega
  have lower := link_count f.cap d ha hb hc tri
  have hits := twelve_hits ap aq pq bp bq dis ru tu rr tt
  have twice : linkPairs (marked G) a = 2 * linkEdges (marked G) a := twice_edges _
  have lost := lost_four f part hb hc tri ap aq pq bp bq
  have upper := triangle_supply_total35 f a
  rw [acore,bare,am,atwo,show LowerPrices.contacts 13 3 = 186 by decide] at upper
  unfold loss at lost lb lc lp lq
  omega

end Erdos151.Order67.Master.Spend36
