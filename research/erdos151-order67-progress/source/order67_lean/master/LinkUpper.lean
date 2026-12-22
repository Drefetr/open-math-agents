import order67_lean.master.OmitLoss
import order67_lean.pathrank.Accounting

/-! A nonbipartite triangle-free link on h vertices has at most
floor((h-1)^2/4)+1 edges. Take the independent neighbourhood A of
a maximum-degree vertex. An edge xy outside A exists by nonbipartiteness.
The graph on A together with x and y has at most |A|+1 edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices PathRank
open scoped Classical
variable {G : Host}

namespace LinkUpper

private theorem shrink (M : Host) {S P T : Set67} {k : Nat}
    (sub : ∀ v, S v → P v) (top : ∀ v, P v → into M T v ≤ k) :
    mass M P T - mass M S T ≤ ((count P : Int) - count S) * k := by
  have le : mass M P T - (count P : Int) * k ≤ mass M S T - (count S : Int) * k := by
    unfold mass
    rw [← total_keep,← total_keep,← total_sub,← total_sub]
    apply Exterior41.total_le
    intro v
    by_cases h : S v
    · simp [keep,h,sub v h]
    by_cases p : P v
    · have := top v p
      simp only [keep,if_pos p,if_neg h]
      omega
    simp [keep,h,p]
  rw [Int.sub_mul]
  omega

private theorem square (n : Int) : 0 ≤ n*n := by
  rcases Int.le_total 0 n with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem bound {m a b n : Int} (size : b = a + 2)
    (budget : 2*m ≤ 2*a + 2 + 2*((n-b)*a)) : m ≤ (n-1)^2 / 4 + 1 := by
  rw [size] at budget
  have sq := square (n-1-(a+a))
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm a n,
    Int.one_mul,Int.mul_one] at sq budget ⊢
  omega

private theorem one {A : Set67} {x : V} (off : ¬ A x) :
    count (fun i => A i ∨ i = x) = count A + 1 := by
  have lo : count A < count (fun i => A i ∨ i = x) :=
    count_lt (fun _ h => .inl h) (.inr rfl) off
  have hi := count_cover_le (S := A) (T := fun i => i = x) (U := fun i => A i ∨ i = x)
    (fun _ h => h)
  rw [count_singleton] at hi
  omega

private theorem add {M : Host} {A : Set67} {x : V} (off : ¬ A x) :
    mass M (fun i => A i ∨ i = x) (fun i => A i ∨ i = x) =
      mass M A A + 2 * (into M A x : Int) := by
  let U := fun i => A i ∨ i = x
  have del := Selection32.Outer.mass_add (R := U) (x := x) M (.inr rfl)
  have eq : (fun w => U w ∧ Selection32.remaining x w) = A := by
    funext w
    apply propext
    exact ⟨fun e => e.1.resolve_right e.2,fun a => ⟨.inl a,fun h => off (h ▸ a)⟩⟩
  have nb : into M U x = into M A x :=
    Nat.le_antisymm (count_mono fun _ e => ⟨e.1.resolve_right (fun h =>
      M.loopless x (h ▸ e.2)),e.2⟩) (count_mono fun _ e => ⟨.inl e.1,e.2⟩)
  rw [eq,nb] at del
  exact del

theorem link_bound {M : Host} {P A : Set67}
    (sub : ∀ v, A v → P v) (ind : ∀ x y, A x → A y → ¬ M.adj x y)
    (top : ∀ v, P v → into M P v ≤ count A)
    (tf : ∀ x y z, P x → P y → P z → ¬ Tri M x y z)
    {x y : V} (px : P x) (py : P y) (nx : ¬ A x) (ny : ¬ A y) (xy : M.adj x y) :
    edges (cut M P) ≤ ((count P : Int) - 1)^2 / 4 + 1 := by
  let T : Set67 := fun z => A z ∨ z = x
  let S : Set67 := fun z => T z ∨ z = y
  have ne : y ≠ x := fun h => M.loopless _ (h ▸ xy)
  have nt : ¬ T y := fun p => p.elim ny ne
  have smaller (v) : S v → P v := by
    rintro ((a|rfl)|rfl)
    · exact sub v a
    · exact px
    exact py
  have size : (count S : Int) = (count A : Int) + 2 := by
    have t : count S = count T + 1 := one nt
    have u : count T = count A + 1 := one nx
    omega
  have both : into M A x + into M A y ≤ count A := by
    apply count_disjoint_le (fun _ e => e.1) (fun _ e => e.1)
    intro z a b
    exact tf x y z px py (sub _ a.1) ⟨xy,b.2,M.symm a.2⟩
  have base : mass M S S ≤ 2 * (count A : Int) + 2 := by
    have nil : mass M A A = 0 := by
      unfold mass
      rw [← total_zero]
      apply total_congr
      intro i
      by_cases t : A i
      · have eq : into M A i = 0 := count_empty fun j e => ind _ _ t e.1 e.2
        simp [keep,t,eq]
      simp [keep,t]
    have more : into M T y ≤ into M A y + 1 := by
      rw [← count_singleton x]
      exact count_cover_le fun _ h => h.1.imp_left fun a => ⟨a,h.2⟩
    have first : mass M T T = _ := add (M := M) nx
    have second : mass M S S = _ := add (M := M) nt
    omega
  have p := shrink M smaller top
  have q := shrink M smaller (fun v h => Nat.le_trans
    (count_mono (fun _ e => And.intro (smaller _ e.1) e.2) :
      into M S v ≤ into M P v) (top v h))
  rw [mass_eq,mass_symm] at p
  apply bound size
  omega

end LinkUpper

theorem link_upper_active (k : K4Free G) (v : V)
    (hv : active G v) :
    linkEdges (marked G) v ≤ ((degree (marked G) v : Int)-1)^2 / 4 + 1 := by
  let M := marked G
  let P := M.adj v
  have pos : ∃ u, P u := by
    have m := minJ k v hv
    have d := degree_mono (G := J G) (H := M) (cut_sub ..) v
    exact WitnessCore.support_iff_degree_pos.mpr (by omega : 0 < degree M v)
  obtain ⟨A,_,z,pz,top,a,_,_⟩ := maxcut M P pos
  have tf : ∀ x y z, P x → P y → P z → ¬ Tri M x y z :=
    (k.mono (marked_sub G)) v
  have ind (x y) (ax : A x) (ay : A y) : ¬ M.adj x y :=
    fun e => tf z x y pz (a _ ax).1 (a _ ay).1 ⟨(a _ ax).2,e,M.symm (a _ ay).2⟩
  have edge : ∃ x y, P x ∧ P y ∧ ¬ A x ∧ ¬ A y ∧ M.adj x y := by
    apply Classical.byContradiction
    intro none
    obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp hv
    apply WitnessCore.no_split w.2 s
    refine ⟨fun i => decide (A i),?_⟩
    intro x y i j qx qy xy eq
    exfalso
    have vx : P x := w.1 qx
    have vy : P y := w.1 qy
    have hit : M.adj x y := w.1 xy
    by_cases ax : A x
    · have ay : ¬ A y := fun h => ind _ _ ax h hit
      simp [ax,ay] at eq
    have ay : A y := Classical.byContradiction (fun b => none ⟨x,y,vx,vy,ax,b,hit⟩)
    simp [ax,ay] at eq
  obtain ⟨x,y,px,py,nx,ny,xy⟩ := edge
  exact LinkUpper.link_bound (fun i t => (a i t).1) ind top tf px py nx ny xy

theorem link_upper (k : K4Free G) (_cap : Cap G) (_stop : NoSigning G) (v : V)
    (hv : active G v) :
    linkEdges (marked G) v ≤ ((degree (marked G) v : Int)-1)^2 / 4 + 1 :=
  link_upper_active k v hv

end Erdos151.Order67.Master
