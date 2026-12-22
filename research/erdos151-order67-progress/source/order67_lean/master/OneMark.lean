import order67_lean.master.CaseData

/-! Adding a single mark creates exactly as many triangles as there are
common neighbours. Both endpoint and triangle counts are on Fin 67. -/
namespace Erdos151.Order67.Master.OneMark
open Reduction Exterior41 Omit
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {G Q M : Host}

private theorem extensional (e : ∀ x y, Q.adj x y ↔ M.adj x y) : Q = M := by
  have h : Q.adj = M.adj := funext fun x => funext fun y => propext (e _ _)
  cases Q; cases M; cases h; rfl

theorem only (s : Sub Q M) (gap : edges M = edges Q + 1) :
    ∃ x y, M.adj x y ∧ ¬ Q.adj x y ∧
      ∀ u v, M.adj u v → ¬ Q.adj u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have sub : edgeSet Q ⊆ edgeSet M := by
    intro p hp
    obtain ⟨h,e,lt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h,s e,lt⟩
  have h : (edgeSet M \ edgeSet Q).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card sub
    rw [← edge_count,← edge_count] at gap
    omega
  obtain ⟨⟨x,y⟩,eq⟩ := Finset.card_eq_one.mp h
  have mem := Finset.mem_sdiff.mp
    (show (x,y) ∈ edgeSet M \ edgeSet Q by rw [eq]; simp)
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp mem.1
  refine ⟨x,y,b,fun q => mem.2 (Finset.mem_filter.mpr ⟨a,q,c⟩),?_⟩
  have unique (u v : V) (uv : u < v) (adj : M.adj u v) (n : ¬ Q.adj u v) : u = x ∧ v = y := by
    have z : (u,v) ∈ edgeSet M \ edgeSet Q := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj,uv⟩,fun h => n (Finset.mem_filter.mp h).2.1⟩
    rw [eq,Finset.mem_singleton,Prod.mk.injEq] at z
    exact z
  intro u v adj n
  rcases lt_trichotomy u v with l|l|l
  · exact .inl (unique u v l adj n)
  · exact (M.loopless v (l ▸ adj)).elim
  exact .inr (unique v u l (M.symm adj) (fun h => n (Q.symm h))).symm

private theorem at_one (x : V) (f : V → Int) :
    Exterior41.total (fun y => keep (¬ y ≠ x) (f y)) = f x := by
  have eq (y : V) : keep (¬ y ≠ x) (f y) = keep (y = x) (f x) := by
    by_cases h : y = x <;> simp [h,keep]
  rw [total_congr eq,total_keep,count_singleton]
  simp

private theorem del_triangle (Q : Host) (x : V) :
    triangles (cut Q (fun y => y ≠ x)) + linkEdges Q x = triangles Q := by
  have t := independent_triangle_loss (Q := Q) (S := fun y => y ≠ x)
    (fun i j hi hj => by simp at hi hj; subst i; subst j; exact Q.loopless _)
  rwa [at_one] at t


structure Addition (Q M : Host) (x y : V) (S : Set67) : Prop where
  pair : x ≠ y
  pos : 1 ≤ count S
  subX : ∀ z, S z → Q.adj x z
  subY : ∀ z, S z → Q.adj y z
  ind : ∀ i j, S i → S j → ¬ Q.adj i j
  trianglesDiff : triangles M = triangles Q + count S
  off : ∀ i, i ≠ x → i ≠ y → degree M i = degree Q i

theorem change_triangles (k : K4Free G)
    (s : Sub Q (marked G)) (gap : edges (marked G) = edges Q + 1) :
    ∃ x y S, Addition Q (marked G) x y S := by
  let M := marked G
  obtain ⟨x,y,m,n,unique⟩ := only s gap
  have dif {u v} (a : M.adj u v) (p : u ≠ x) (q : v ≠ x) : Q.adj u v := by
    by_contra neg
    rcases unique u v a neg with h|h
    · exact p h.1
    exact q h.2
  have eq : cut Q (fun z => z ≠ x) = cut M (fun z => z ≠ x) := by
    apply extensional
    intro u v
    exact ⟨fun e => ⟨s e.1,e.2⟩,fun e => ⟨dif e.1 e.2.1 e.2.2,e.2⟩⟩
  let B := cut M (M.adj x)
  have row (v) : Q.adj x v ↔ M.adj x v ∧ v ≠ y := by
    refine ⟨fun a => ⟨s a,fun h => n (h ▸ a)⟩,?_⟩
    rintro ⟨a,b⟩
    by_contra neg
    rcases unique x v a neg with h|h
    · exact b h.2
    exact M.loopless x (h.2 ▸ a)
  have ne {u : V} (b : M.adj x u) : u ≠ x := fun h => M.loopless x (h ▸ b)
  have links : cut Q (Q.adj x) = cut B (fun v => v ≠ y) := by
    apply extensional
    intro u v
    constructor
    · rintro ⟨uv,xu,xv⟩
      exact ⟨⟨s uv,s xu,s xv⟩,((row u).mp xu).2,((row v).mp xv).2⟩
    rintro ⟨⟨uv,xu,xv⟩,u',v'⟩
    exact ⟨dif uv (ne xu) (ne xv),(row u).mpr ⟨xu,u'⟩,(row v).mpr ⟨xv,v'⟩⟩
  have one := independent_edge_loss (Q := B) (S := fun v => v ≠ y)
    (fun i j hi hj => by simp at hi hj; subst i; subst j; exact B.loopless _)
  rw [at_one,← links] at one
  have v1 := del_triangle Q x
  rw [eq] at v1
  have v2 := del_triangle M x
  unfold linkEdges at v1 v2
  change edges (cut Q (Q.adj x)) + _ = edges (cut M (M.adj x)) at one
  obtain ⟨z,zx,zy⟩ := m.2
  have yz : B.adj y z :=
    ⟨⟨G.symm zy,x,m.1,G.symm zx⟩,m,G.symm zx,y,G.symm m.1,G.symm zy⟩
  have pos : 1 ≤ degree B y := by
    rw [← count_singleton z]
    exact count_mono (fun i hi => by subst i;exact yz)
  refine ⟨x,y,B.adj y,fun h => M.loopless x (h.symm ▸ m),pos,?_,?_,?_,?_,?_⟩
  · intro z e
    exact (row z).mpr ⟨e.2.2,fun h => M.loopless y (h ▸ e.1)⟩
  · intro z e
    exact dif e.1 (ne m) (ne e.2.2)
  · intro i j a b ij
    exact k x y i j m.1 a.2.2.1 b.2.2.1 ⟨a.1.1,(s ij).1,G.symm b.1.1⟩
  · change triangles M = triangles Q + degree B y
    omega
  intro i u v
  refine Nat.le_antisymm (count_mono ?_) (degree_mono s i)
  intro j e
  by_contra n'
  rcases unique i j e n' with h|h
  · exact u h.1
  exact v h.1

theorem independent_short (w : Minimal Q) {S : Set67} {x : V}
    (pos : 1 ≤ count S) (sub : ∀ z, S z → Q.adj x z)
    (ind : ∀ i j, S i → S j → ¬ Q.adj i j) :
    count S < degree Q x := by
  have ex : ∃ z, S z := by
    by_contra h
    have := count_empty (S := S) (fun i a => h ⟨i,a⟩)
    omega
  obtain ⟨z,a⟩ := ex
  obtain ⟨i,j,_,xi,zi,_⟩ := w.two_triangles (sub z a)
  exact count_lt sub xi (fun si => ind z i a si zi)

end Erdos151.Order67.Master.OneMark
