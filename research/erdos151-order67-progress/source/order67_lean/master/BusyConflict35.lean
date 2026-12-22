import order67_lean.master.BusyPoint35

/-! Each occupied pair must block a zero outsider by a bare edge or
by a triangle through the twelve-set. The groups are disjoint. Three
zeros require at least one common blocker per group. -/
namespace Erdos151.Order67.Master.Busy35
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.bare_rev Pure.indep_bare from order67_lean.lowerprices.Pure
open private combine from order67_lean.master.PureTwelve
variable {G : Host} {x v y z a b c : V}

def anchors (G : Host) (x v : V) : Set67 := fun i => Reduction.Bare G x i ∧ G.adj v i

def blocks (G : Host) (x v z : V) : Prop :=
  G.adj v z ∧ (Reduction.Bare G v z ∨ ∃ i, anchors G x v i ∧ G.adj z i)

def users (G : Host) (x v : V) : Set67 :=
  fun z => blocks G x v z ∧ ∃ y, double35 G x y ∧ Pure.single G x y z

theorem user_off (u : users G x v z) :
    ¬ high G z ∧ ¬ G.adj x z ∧ ¬ zeros G x z := by
  obtain ⟨_,y,dy,s⟩ := u
  exact ⟨s.1.2,s.1.1.2,fun h => h.2.2 ⟨y,dy.1,Pure.bare_rev s.2.2.2⟩⟩

private theorem blocker (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (hv : zeros G x v) (dy : double35 G x y) :
    ∃ u, Pure.single G x y u ∧ users G x v u := by
  apply Classical.byContradiction
  intro no
  have forbid (u : V) (s : Pure.single G x y u) (e : blocks G x v u) : False :=
    no ⟨_,s,e,y,dy,s⟩
  let A := fun i => Reduction.Bare G x i ∧ i ≠ y
  let S := fun j => Pure.single G x y j ∨ j = v
  have size : Reduction.bareDegree G x ≤ count A + count (fun t => t = y) := by
    apply count_cover_le
    intro i h
    by_cases eq : i = y
    · exact .inr eq
    exact .inl ⟨h,eq⟩
  rw [count_singleton] at size
  have sv : count (Pure.single G x y) < count S :=
    count_lt (fun _ h => .inl h) (.inr rfl : S v) (fun h =>
      hv.2.2 ⟨y,dy.1,Pure.bare_rev h.2.2.2⟩)
  have a : Independent G A := fun _ _ s t => Pure.indep_bare G x _ _ s.1 t.1
  have ind : Independent G (Pure.single G x y) :=
    fun i j si sj => Pure.indep_bare G y i j (Pure.bare_rev si.2.2.2) (Pure.bare_rev sj.2.2.2)
  have s : Reduction.Safe G S := by
    constructor
    · rintro i (si|rfl) j (sj|rfl) k (sk|rfl) t <;>
        first | exact ind _ _ si sj t.1 | exact ind _ _ sj sk t.2.1 |
          exact ind _ _ sk si t.2.2 | exact G.loopless _ t.1 |
          exact G.loopless _ t.2.1 | exact G.loopless _ t.2.2
    rintro i (si|rfl) j (sj|rfl) e
    · exact ind _ _ si sj e.1
    · exact forbid _ si ⟨G.symm e.1,.inl (Pure.bare_rev e)⟩
    · exact forbid _ sj ⟨e.1,.inl e⟩
    exact G.loopless _ e.1
  have dis : ∀ i, A i → ¬ S i := by
    rintro i ai (si|rfl)
    · exact si.1.1.2 ai.1.1
    exact hv.2.1 ai.1.1
  have h := combine cap a s dis (by
    rintro i u ai (su|rfl) b
    · have lt : count (fun w => w = y) < Pay.B G x u := by
        refine count_lt (fun w h => ?_) (v := i) ⟨ai.1.1,Pure.bare_rev b⟩ ai.2
        subst w
        exact ⟨dy.1.1,su.2.2.2⟩
      rw [count_singleton,su.2.1] at lt
      omega
    exact hv.2.2 ⟨i,ai.1,b⟩) (by
      rintro i j k ai (sj|rfl) (sk|rfl) t
      · exact ind _ _ sj sk t.2.1
      · exact forbid _ sj ⟨G.symm t.2.1,.inr ⟨i,⟨ai.1,t.2.2⟩,G.symm t.1⟩⟩
      · exact forbid _ sk ⟨t.2.1,.inr ⟨i,⟨ai.1,G.symm t.1⟩,t.2.2⟩⟩
      exact G.loopless _ t.2.1)
  have := dy.2.2
  omega

private theorem transfer {T : Set67}
    (hit : ∀ y, double35 G x y → ∃ u, Pure.single G x y u ∧ T u) :
    count (double35 G x) ≤ count T := by
  let C := fun y z => double35 G x y ∧ Pure.single G x y z ∧ T z
  have left (y : V) : keep (double35 G x y) 1 ≤
      Exterior41.total (fun z => keep (C y z) 1) := by
    rw [indicator]
    by_cases h : double35 G x y
    · obtain ⟨u,s,e⟩ := hit y h
      have le : count (fun z => z = u) ≤ count (C y) := count_mono fun _ r =>
        r.symm ▸ ⟨h,s,e⟩
      rw [count_singleton] at le
      rw [keep,if_pos h]
      omega
    simp [keep,h]
  have right (z : V) : Exterior41.total (fun y => keep (C y z) 1) ≤ keep (T z) 1 := by
    rw [indicator]
    by_cases e : ∃ y, C y z
    · obtain ⟨y,_,s,h⟩ := e
      have le : count (fun y => C y z) ≤ Pay.B G x z := count_mono fun _ t => t.2.1.2.2
      rw [s.2.1] at le
      rw [keep,if_pos h]
      exact Int.ofNat_le.mpr le
    have nil : count (fun y => C y z) = 0 := count_empty fun y t => e ⟨y,t⟩
    rw [nil,keep]
    split <;> omega
  have lo := total_le left
  have hi := total_le right
  rw [indicator,transpose] at lo
  rw [indicator] at hi
  exact Int.ofNat_le.mp (Int.le_trans lo hi)

theorem many_users (cap : Cap G) (d : Reduction.bareDegree G x = 12) (hv : zeros G x v) :
    count (double35 G x) ≤ count (users G x v) :=
  transfer fun _ h => blocker cap d hv h

def shared (G : Host) (x a b c : V) : Set67 :=
  fun i => (users G x a i ∧ users G x b i) ∨ (users G x b i ∧ users G x c i) ∨
    (users G x c i ∧ users G x a i)

theorem many_shared (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c) :
    count (double35 G x) ≤ count (shared G x a b c) := by
  apply transfer
  intro y dy
  obtain ⟨i,si,ai⟩ := blocker cap d ha dy
  obtain ⟨j,sj,bj⟩ := blocker cap d hb dy
  obtain ⟨k,sk,ck⟩ := blocker cap d hc dy
  by_cases ij : i = j
  · exact ⟨j,sj,.inl ⟨ij ▸ ai,bj⟩⟩
  by_cases jk : j = k
  · exact ⟨k,sk,.inr (.inl ⟨jk ▸ bj,ck⟩)⟩
  have lt : count (fun u => Pure.single G x y u ∧ u ≠ j) < count (Pure.single G x y) :=
    count_lt (fun _ h => h.1) sj (fun h => h.2 rfl)
  rw [dy.2.2] at lt
  have eq : i = k := Exterior41.one (A := fun u => Pure.single G x y u ∧ u ≠ j)
    (Nat.le_of_lt_succ lt) ⟨si,ij⟩ ⟨sk,Ne.symm jk⟩
  exact ⟨k,sk,.inr (.inr ⟨ck,eq ▸ ai⟩)⟩

end Erdos151.Order67.Master.Busy35
