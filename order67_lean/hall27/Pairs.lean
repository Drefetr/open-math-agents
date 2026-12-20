import order67_lean.hall27.Base

/-! The exchange at two bare contacts, in fifths. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {G : Host} {S : Set67} {v x y z : V}

private theorem reverse_bare (b : Bare G v z) : Bare G z v :=
  ⟨G.symm b.1, fun ⟨t,tz,tv⟩ => b.2 ⟨t,tv,tz⟩⟩

/-- A second bare incidence at the common position is distinct from
the first and both are outside its eight inherited marks. -/
private theorem common_ten (h : Local27 G S) (sv : S v) (sx : S x) (sz : S z)
    (ne : v ≠ x) (vz : Bare G v z) (xz : Bare G x z) : 10 ≤ into G S z := by
  let A := fun t => (inherited G S).adj z t ∨ t = v
  have first : degree (inherited G S) z < count A :=
    count_lt (fun _ e => .inl e) (.inr rfl : A v) (fun e => (reverse_bare vz).2 e.1.2)
  have second : count A < into G S z := by
    apply count_lt (v := x)
    · rintro t (e|rfl)
      · exact ⟨e.2.2,e.1.1⟩
      · exact ⟨sv,G.symm vz.1⟩
    · exact ⟨sx,G.symm xz.1⟩
    · rintro (e|e)
      · exact (reverse_bare xz).2 e.1.2
      · exact ne e.symm
  have := h.minimum z sz
  omega

private theorem union_count (A B : Set67) :
    (count A : Int) + count B =
      count (fun t => A t ∨ B t) + (count (fun t => A t ∧ B t) : Int) := by
  rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_add]
  apply total_congr
  intro t
  by_cases a : A t <;> by_cases b : B t <;> simp [keep,a,b]

/-- For a single overlap which blocks both insertions, the third
neighbourhood lies entirely outside the union of the first two. -/
theorem blocked_bound (h : Local27 G S) (sv : S v) (sx : S x) (sz : S z)
    (ne : v ≠ x) (vz : Bare G v z) (xz : Bare G x z)
    (small : count (fun t => L G S v t ∧ L G S x t) ≤ 1) :
    into G S v + into G S x ≤ 18 := by
  have cap := count_disjoint_le (U := S)
    (S := fun t => L G S v t ∨ L G S x t) (T := L G S z)
    (fun _ e => e.elim (fun a => a.1) (fun a => a.1)) (fun _ e => e.1)
    (fun t e k => e.elim (fun a => vz.2 ⟨t,G.symm a.2,G.symm k.2⟩)
      (fun a => xz.2 ⟨t,G.symm a.2,G.symm k.2⟩))
  rw [h.size] at cap
  have := common_ten h sv sx sz ne vz xz
  change 10 ≤ count (L G S z) at this
  have union := union_count (L G S v) (L G S x)
  change count (L G S v) + count (L G S x) ≤ 18
  omega

private theorem insert_or_block (h : Local27 G S)
    (small : count (fun t => L G S v t ∧ L G S x t) ≤ 1) :
    Safe G (fun t => t = x ∨ L G S v t) ∨
      ∃ t, (L G S v t ∧ L G S x t) ∧ Bare G x t := by
  by_cases b : ∃ t, (L G S v t ∧ L G S x t) ∧ Bare G x t
  · exact .inr b
  left
  apply insert_safe
  · exact L_safe h v
  · intro t lt xt
    exact ⟨xt,Classical.byContradiction (fun n => b ⟨t,⟨lt,lt.1,xt⟩,xt,n⟩)⟩
  · intro i j a c xi xj
    exact one small ⟨a,a.1,xi⟩ ⟨c,c.1,xj⟩

private theorem positive_of_mem {A : Set67} (ha : A v) : 1 ≤ count A := by
  have h := count_mono (S := fun t => t = v) (T := A) (fun _ e => e.symm ▸ ha)
  rw [count_singleton] at h
  exact h

private theorem two_members {A : Set67} (n : count A = 2) :
    ∃ v x, A v ∧ A x ∧ v ≠ x ∧ ∀ t, A t → t = v ∨ t = x := by
  have first : ∃ t, A t := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := A) (fun t a => no ⟨t,a⟩)
    omega
  obtain ⟨v,av⟩ := first
  have other : ∃ t, A t ∧ v ≠ t := by
    apply Classical.byContradiction
    intro no
    have le := count_mono (S := A) (T := fun t => t = v)
      (fun t a => Classical.byContradiction (fun ne => no ⟨t,a,Ne.symm ne⟩))
    rw [count_singleton] at le
    omega
  obtain ⟨x,ax,ne⟩ := other
  have rest := count_disjoint_le (S := fun t => t = v) (T := fun t => A t ∧ t ≠ v)
    (U := A) (fun _ e => e.symm ▸ av) (fun _ h => h.1) (fun _ e h => h.2 e)
  rw [count_singleton] at rest
  refine ⟨v,x,av,ax,ne,fun t a => ?_⟩
  by_cases e : t = v
  · exact .inl e
  rw [n] at rest
  exact .inr (one (Nat.le_of_add_le_add_left rest) ⟨a,e⟩ ⟨ax,Ne.symm ne⟩)

private theorem pair_total {A : Set67} (av : A v) (ax : A x) (ne : v ≠ x)
    (cover : ∀ t, A t → t = v ∨ t = x) (f : V → Int) :
    total (fun t => keep (A t) (f t)) = f v + f x := by
  have split : total (fun t => keep (A t) (f t)) =
      total (fun t => keep (t = v) (f v)) + total (fun t => keep (t = x) (f x)) := by
    rw [← total_add]
    apply total_congr
    intro t
    by_cases a : A t
    · rcases cover t a with rfl|rfl <;> simp [keep,a,ne,Ne.symm ne]
    · have nv : t ≠ v := fun e => a (e.symm ▸ av)
      have nx : t ≠ x := fun e => a (e.symm ▸ ax)
      simp [keep,a,nv,nx]
  rw [split,total_keep,total_keep,count_singleton,count_singleton]
  simp

/-- Exhaust all 25 ordered pairs of possible contact degrees. The
three exchange rows allow zero, one and two blocked insertions. -/
theorem pair_prices {a b : Nat} (ha : 8 ≤ a ∧ a ≤ 12) (hb : 8 ≤ b ∧ b ≤ 12) :
    let target := 5 * (price a + price b - 30)
    target ≤ 120 ∧ target ≤ pay5 a b + pay5 b a ∧
    (9 ≤ a → target ≤ 60 + pay5 a b + 15) ∧
    (9 ≤ a → 9 ≤ b → a + b ≤ 18 → target ≤ 60 + 10) := by
  have grid : ∀ i j : Fin 5,
      let a := i.val + 8
      let b := j.val + 8
      let target := 5 * (price a + price b - 30)
      target ≤ 120 ∧ target ≤ pay5 a b + pay5 b a ∧
      (9 ≤ a → target ≤ 60 + pay5 a b + 15) ∧
      (9 ≤ a → 9 ≤ b → a + b ≤ 18 → target ≤ 60 + 10) := by decide
  have r := grid ⟨a-8,by omega⟩ ⟨b-8,by omega⟩
  simpa only [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1] using r

private theorem blocked_endpoint (h : Local27 G S) (sv : S v) (sz : S z)
    (vz : Bare G v z) : 9 ≤ into G S v ∧ 1 ≤ bareCount G S v := by
  have more : degree (inherited G S) v < into G S v :=
    count_lt (v := z) (fun _ e => ⟨e.2.2,e.1.1⟩) ⟨sz,vz.1⟩ (fun e => vz.2 e.1.2)
  exact ⟨Nat.lt_of_le_of_lt (h.minimum v sv) more,
    positive_of_mem (v := z) (A := fun t => S t ∧ Bare G v t) ⟨sz,vz⟩⟩

/-- Both insertions are priced separately. Even with two blocked
insertions the loss needs only ten fifths from one of the endpoints. -/
theorem two_bare (h : Local27 G S) (out : ¬ S y) (pay : Pays G S)
    (low : ∀ t, S t → 15 * (bareCount G S t : Int) ≤ credit G S t)
    (sv : S v) (sx : S x) (ne : v ≠ x) (yv : Bare G y v) (yx : Bare G y x) :
    5 * (price (into G S v) + price (into G S x) - 30) ≤
      60 * (count (fun t => L G S v t ∧ L G S x t) : Int) +
      credit G S v + credit G S x := by
  have miss : ¬ G.adj v x := fun e => yx.2 ⟨v,G.symm yv.1,e⟩
  have a := contact_range h sv out yv.1
  have b := contact_range h sx out yx.1
  obtain ⟨top,both,first,two⟩ := pair_prices a b
  have lv := low v sv
  have lx := low x sx
  by_cases small : count (fun t => L G S v t ∧ L G S x t) ≤ 1
  · have rev : count (fun t => L G S x t ∧ L G S v t) ≤ 1 :=
      Nat.le_trans (count_mono (fun _ k => k.symm)) small
    have pos (t) (ht : L G S v t ∧ L G S x t) :
        1 ≤ count (fun t => L G S v t ∧ L G S x t) :=
      positive_of_mem (v := t) ht
    rcases insert_or_block h small with ix|⟨t,ht,bt⟩ <;>
      rcases insert_or_block h rev with iv|⟨u,hu,bu⟩
    · have cv := pay v x sv sx miss ix
      have cx := pay x v sx sv (fun e => miss (G.symm e)) iv
      omega
    · have cv := pay v x sv sx miss ix
      have block := blocked_endpoint h sv hu.1.1 bu
      have := first block.1
      have := pos u hu.symm
      omega
    · have cx := pay x v sx sv (fun e => miss (G.symm e)) iv
      have block := blocked_endpoint h sx ht.1.1 bt
      have := (pair_prices b a).2.2.1 block.1
      have := pos t ht
      omega
    · have eq := one small ht hu.symm
      subst u
      have bv := blocked_endpoint h sv ht.1.1 bu
      have bx := blocked_endpoint h sx ht.1.1 bt
      have sum := blocked_bound h sv sx ht.1.1 ne bu bt small
      have := two bv.1 bx.1 sum
      have := pos t ht
      omega
  · omega

/-- The entire column with exactly two contacts, both ambient bare. -/
theorem pair_bound (h : Local27 G S) (out : ¬ S y) (pay : Pays G S)
    (low : ∀ v, S v → 15 * (bareCount G S v : Int) ≤ credit G S v)
    (common : ∀ v x, L G S y v → L G S y x → v ≠ x →
      (count (fun z => L G S v z ∧ L G S x z) : Int) ≤ overlap G S y)
    (k : into G S y = 2) (j : into (marked G) S y = 0) :
    5 * (total (fun x => keep (L G S y x) (price (into G S x))) - 30) ≤
      60 * overlap G S y + total (fun x => keep (L G S y x) (credit G S x)) := by
  obtain ⟨v,x,av,ax,ne,cover⟩ := two_members (A := L G S y) k
  have bare (t) (ht : L G S y t) : Bare G y t := by
    refine ⟨ht.2,fun c => ?_⟩
    have pos : 1 ≤ into (marked G) S y :=
      positive_of_mem (A := L (marked G) S y) (v := t) ⟨ht.1,ht.2,c⟩
    omega
  have cost := two_bare h out pay low av.1 ax.1 ne (bare v av) (bare x ax)
  have bound := common v x av ax ne
  rw [pair_total av ax ne cover (fun t => price (into G S t)),
      pair_total av ax ne cover (credit G S)]
  omega

end Erdos151.Order67.LocalHall
