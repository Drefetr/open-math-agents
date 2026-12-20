import order67_lean.failure65.Cost

/-! A K₃,₃,₃ in a ten-set with one leftover vertex. The 64-edge
budget lets us avoid classifying smaller groups of exceptional rows. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

/-- A complete tripartite subgraph together with a remaining position z.
Edges at z may be arbitrary. -/
structure TripleBase (K : Host) (W A B C : Set67) (z : V) : Prop where
  wa : ∀ i, A i → W i
  wb : ∀ i, B i → W i
  wc : ∀ i, C i → W i
  wz : W z
  parts : ∀ i, W i → A i ∨ B i ∨ C i ∨ i = z
  ab : Joined K A B
  ac : Joined K A C
  bc : Joined K B C
  na : count A = 3
  nb : count B = 3
  nc : count C = 3

/-- Name the class missed by z as C. -/
structure Triple (K : Host) (W A B C : Set67) (z : V) : Prop extends TripleBase K W A B C z where
  miss : ∀ i, C i → ¬ K.adj z i

variable {K : Host} {X W A B C : Set67} {z : V}

private theorem reverse_join (j : Joined K A B) : Joined K B A :=
  fun _ _ b a => K.symm (j a b)

private theorem join_disjoint (j : Joined K A B) (i) (a : A i) : ¬ B i :=
  fun b => K.loopless i (j a b)

theorem TripleBase.permute (h4 : K4Free K) (t : TripleBase K W A B C z) :
    ∃ A' B' C', Triple K W A' B' C' z := by
  by_cases cz : ∃ i, C i ∧ K.adj z i
  case neg => exact ⟨A,B,C,t,fun i ci zi => cz ⟨i,ci,zi⟩⟩
  by_cases bz : ∃ i, B i ∧ K.adj z i
  case neg =>
    refine ⟨A,C,B,⟨t.wa,t.wc,t.wb,t.wz,?_,t.ac,t.ab,reverse_join t.bc,t.na,t.nc,t.nb⟩,
      fun i bi zi => bz ⟨i,bi,zi⟩⟩
    intro i wi
    rcases t.parts i wi with a|b|c|e
    · exact .inl a
    · exact .inr (.inr (.inl b))
    · exact .inr (.inl c)
    · exact .inr (.inr (.inr e))
  obtain ⟨c,hc,zc⟩ := cz
  obtain ⟨b,hb,zb⟩ := bz
  refine ⟨B,C,A,⟨t.wb,t.wc,t.wa,t.wz,?_,t.bc,reverse_join t.ab,reverse_join t.ac,
    t.nb,t.nc,t.na⟩,?_⟩
  · intro i wi
    rcases t.parts i wi with a|b|c|e
    · exact .inr (.inr (.inl a))
    · exact .inl b
    · exact .inr (.inl c)
    · exact .inr (.inr (.inr e))
  · intro a ha za
    exact h4 z a b c za zb zc ⟨t.ab ha hb,t.bc hb hc,K.symm (t.ac ha hc)⟩

private theorem member_three (n : count A = 3) : ∃ a, A a := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := A) (fun a ha => no ⟨a,ha⟩)
  omega

private theorem base_class (h4 : K4Free K) (ab : Joined K A B) (ac : Joined K A C)
    (bc : Joined K B C) (nb : count B = 3) (nc : count C = 3) : ClassSet K A := by
  obtain ⟨b,hb⟩ := member_three nb
  obtain ⟨c,hc⟩ := member_three nc
  intro i j a a' ij
  exact h4 i j b c ij (ab a hb) (ac a hc) ⟨ab a' hb,bc hb hc,K.symm (ac a' hc)⟩

private theorem base_degree (ab : Joined K A B) (ac : Joined K A C) (bc : Joined K B C)
    (nb : count B = 3) (nc : count C = 3)
    (wa : ∀ i, A i → W i) (wb : ∀ i, B i → W i) (wc : ∀ i, C i → W i)
    {i} (a : A i) : 6 ≤ degree (cut K W) i := by
  have h := count_disjoint_le (S := B) (T := C) (U := (cut K W).adj i)
    (fun j b => ⟨ab a b,wa i a,wb j b⟩)
    (fun j c => ⟨ac a c,wa i a,wc j c⟩) (join_disjoint bc)
  rw [nb,nc] at h
  exact h

theorem TripleBase.edges_lower (t : TripleBase K W A B C z) : 27 ≤ edges (cut K W) := by
  have lower : total (fun i => keep (A i) 6 + keep (B i) 6 + keep (C i) 6) ≤
      total (fun i => (degree (cut K W) i : Int)) := by
    apply total_le
    intro i
    by_cases a : A i
    · have h := base_degree t.ab t.ac t.bc t.nb t.nc t.wa t.wb t.wc a
      simp only [keep,a,join_disjoint t.ab i a,join_disjoint t.ac i a,if_true,if_false]
      omega
    by_cases b : B i
    · have h := base_degree (reverse_join t.ab) t.bc t.ac t.na t.nc t.wb t.wa t.wc b
      simp only [keep,a,b,join_disjoint t.bc i b,if_true,if_false]
      omega
    by_cases c : C i
    · have h := base_degree (reverse_join t.ac) (reverse_join t.bc) t.ab
        t.na t.nb t.wc t.wa t.wb c
      simp only [keep,a,b,c,if_true,if_false]
      omega
    simp [keep,a,b,c]
  rw [total_add,total_add,total_keep,total_keep,total_keep,t.na,t.nb,t.nc,sum_degree,
    twice_edges] at lower
  omega

/-- Rows seeing both types of edge would see a base triangle, or a
triangle through z. Both contradict K₄-freeness in the row's link. -/
theorem Triple.separate (h4 : K4Free K) (t : Triple K W A B C z) (u) :
    Group K X A (fun i => C i ∨ i = z) u →
      ¬ Group K X B (fun i => C i ∨ i = z) u := by
  rintro ⟨_,a,i,ha,hi,ai,ua,ui⟩ ⟨_,b,j,hb,hj,bj,ub,uj⟩
  have no (c) (hc : C c) (uc : K.adj u c) :=
    h4 u a b c ua ub uc ⟨t.ab ha hb,t.bc hb hc,K.symm (t.ac ha hc)⟩
  rcases hi with ci|rfl
  · exact no i ci ui
  rcases hj with cj|rfl
  · exact no j cj uj
  exact h4 u a b _ ua ub ui ⟨t.ab ha hb,bj,K.symm ai⟩

/-- Put D = C ∪ {z}. The AD and BD groups each force five prescribed
edges, with no overlap. Together they need at least twenty contacts,
and the complete AB pair needs at least eight more. -/
theorem triple_cost (h4 : K4Free K) (tf : NoTriangle K X) (bad : ¬ Blue K X)
    (cover : ∀ i, support K i → ¬ X i → W i) (t : Triple K W A B C z) :
    65 ≤ edges (cut K W) + edges (cut K X) + mass K X W := by
  let D := fun i => C i ∨ i = z
  have a := base_class h4 t.ab t.ac t.bc t.nb t.nc
  have b := base_class h4 (reverse_join t.ab) t.bc t.ac t.na t.nc
  have c := base_class h4 (reverse_join t.ac) (reverse_join t.bc) t.ab t.na t.nb
  have d : ClassSet K D := by
    rintro i j (ci|rfl) (cj|rfl) ij
    · exact c ci cj ij
    · exact t.miss i ci (K.symm ij)
    · exact t.miss j cj ij
    · exact K.loopless _ ij
  obtain ⟨k,ck⟩ := member_three t.nc
  have ad (i) (ai : A i) : ¬ D i := by
    rintro (ci|rfl)
    · exact join_disjoint t.ac i ai ci
    · exact t.miss k ck (t.ac ai ck)
  have bd (i) (bi : B i) : ¬ D i := by
    rintro (ci|rfl)
    · exact join_disjoint t.bc i bi ci
    · exact t.miss k ck (t.bc bi ck)
  have wd (i) (di : D i) : W i := di.elim (t.wc i) (fun e => e.symm ▸ t.wz)
  have ab := join_disjoint t.ab
  have n := (tripartite_bounds h4 tf bad cover t.parts a b d ab).2.2 t.ab
  obtain ⟨u,p,_⟩ := tripartite_bounds h4 tf bad cover (by
    intro i wi; exact (t.parts i wi).imp_right Or.symm) a d b ad
  obtain ⟨v,q,_⟩ := tripartite_bounds h4 tf bad cover (by
    intro i wi; exact or_assoc.mp (t.parts i wi).symm) b d a bd
  have dis : ∀ i, Group K X A D i → ¬ Group K X B D i := t.separate h4
  have cross := groups_mass t.wa t.wb wd ab ad bd dis
  have prescribed := groups_edges (K := K) (X := X) (fun _ h => h.1) (fun _ h => h.1) dis
  have internal := t.toTripleBase.edges_lower
  omega

theorem triple_base_cost (h4 : K4Free K) (tf : NoTriangle K X) (bad : ¬ Blue K X)
    (cover : ∀ i, support K i → ¬ X i → W i) (t : TripleBase K W A B C z) :
    65 ≤ edges (cut K W) + edges (cut K X) + mass K X W := by
  obtain ⟨_,_,_,u⟩ := t.permute h4
  exact triple_cost h4 tf bad cover u

end Erdos151.Order67.Failure
