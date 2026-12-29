import GroupBase
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
Two trials as in Trace19.route_suffix, on the finite graph type used in this directory.
We count actual erasures and failed first trials separately. We do not use energy or
payment bounds to deduce the deletion choices. A graph still needs to supply the
marked-core, signing and surplus hypotheses of Three.
-/

namespace Price58.Walk
open Finset
open scoped Classical
noncomputable section

variable {U : Type}

def Marked (G : Graph U) (x y : U) : Prop :=
  G.adj x y ∧ ∃ w, G.adj w x ∧ G.adj w y

def Bare (G : Graph U) (x y : U) : Prop :=
  G.adj x y ∧ ¬ ∃ w, G.adj w x ∧ G.adj w y

theorem Marked.symm {G : Graph U} {x y : U} : Marked G x y → Marked G y x :=
  fun ⟨e,w,a,b⟩ => ⟨G.symm e,w,b,a⟩

/-- Only the endpoints are required to survive. The marking witness is ambient. -/
def frozen (G : Graph U) (P : Finset U) : Graph U where
  adj x y := Marked G x y ∧ x ∈ P ∧ y ∈ P
  symm := fun ⟨e,a,b⟩ => ⟨e.symm,b,a⟩
  loop := fun x h => G.loop x h.1.1

def Signable (G : Graph U) : Prop :=
  ∃ c : U → U → Bool, (∀ x y, c x y = c y x) ∧
    ∀ x y z, G.adj x y → G.adj y z → G.adj z x →
      ¬(c x y = c y z ∧ c y z = c z x)

def Sub (G H : Graph U) : Prop := ∀ ⦃x y⦄, G.adj x y → H.adj x y

theorem Signable.mono {G H : Graph U} (ok : Signable H) (s : Sub G H) : Signable G := by
  obtain ⟨c,sw,f⟩ := ok
  exact ⟨c,sw,fun x y z a b d => f x y z (s a) (s b) (s d)⟩

theorem frozen_mono (G : Graph U) {P T : Finset U} (s : P ⊆ T) :
    Sub (frozen G P) (frozen G T) :=
  fun _ _ e => ⟨e.1,s e.2.1,s e.2.2⟩

def Minimal (Q : Graph U) : Prop :=
  ¬ Signable Q ∧ ∀ J, Sub J Q → ¬ Sub Q J → Signable J

/-- An inclusion-minimal obstruction in the ambient marks whose support is in P. -/
def Live (G : Graph U) (P : Finset U) (x : U) : Prop :=
  ∃ Q : Graph U, Sub Q (frozen G P) ∧ Minimal Q ∧ ∃ y, Q.adj x y

theorem live_iff (G : Graph U) (P : Finset U) (x : U) :
    Live G P x ↔ ∃ Q : Graph U, (∀ a b, Q.adj a b → Marked G a b) ∧
      Minimal Q ∧ (∀ v, (∃ y, Q.adj v y) → v ∈ P) ∧ ∃ y, Q.adj x y := by
  constructor
  · rintro ⟨Q,s,m,e⟩
    exact ⟨Q, fun _ _ a => (s a).1, m, fun _ ⟨_,a⟩ => (s a).2.1,e⟩
  · rintro ⟨Q,s,m,p,e⟩
    exact ⟨Q,fun a b h => ⟨s a b h,p a ⟨b,h⟩,p b ⟨a,Q.symm h⟩⟩,m,e⟩

def liveSet (G : Graph U) (P : Finset U) := P.filter (Live G P)

def bareCount (G : Graph U) (P : Finset U) (x : U) := (P.filter (Bare G x)).card

def liveCount (G : Graph U) (P : Finset U) (x : U) :=
  ((liveSet G P).filter (Marked G x)).card

def pay (G : Graph U) (P : Finset U) (x : U) : ℤ :=
  4 * (bareCount G P x : ℤ) + 2 * (liveCount G P x : ℤ)

def shortfall (C : ℕ) (G : Graph U) (P : Finset U) (x : U) : ℤ :=
  2 * ((C : ℤ) - 8 - (bareCount G P x : ℤ)) - ((liveCount G P x : ℤ) - 8)

def adaptiveScore (C : ℕ) (G : Graph U) (P : Finset U) (x : U) : ℤ :=
  shortfall C G P x - 2 * ((liveCount G P x : ℤ) - 8)

theorem first_iff (C : ℕ) (G : Graph U) (P : Finset U) (x y : U) :
    shortfall C G P x ≤ shortfall C G P y ↔ pay G P y ≤ pay G P x := by
  unfold shortfall pay
  omega

def Least (G : Graph U) (P : Finset U) (score : U → ℤ) (x : U) : Prop :=
  x ∈ liveSet G P ∧ ∀ y ∈ liveSet G P, score x ≤ score y

variable [DecidableEq U]

/-- Probe y. On failure the second minimization uses P, including y. Only x is
erased, and b records whether the first trial failed. No tie-breaking is imposed. -/
def Turn (G : Graph U) (C : ℕ) (P : Finset U) (y x : U) (b : ℕ) : Prop :=
  Least G P (shortfall C G P) y ∧
    ((Signable (frozen G (P.erase y)) ∧ x = y ∧ b = 0) ∨
     (¬ Signable (frozen G (P.erase y)) ∧ Least G P (adaptiveScore C G P) x ∧ b = 1))

/-- Complete runs. Signability forces immediate termination at the current labels. -/
inductive Run (G : Graph U) (C : ℕ) : Finset U → Finset U → ℕ → ℕ → Prop where
  | stop {P} (good : Signable (frozen G P)) : Run G C P P 0 0
  | step {P T y x b n f} (bad : ¬ Signable (frozen G P)) (trial : Turn G C P y x b)
      (tail : Run G C (P.erase x) T n f) : Run G C P T (n+1) (f+b)

variable [Fintype U]

private def pairs (G : Graph U) :=
  (univ : Finset (U × U)).filter fun p => G.adj p.1 p.2

omit [DecidableEq U] in
private theorem pairs_sub {H G : Graph U} : pairs H ⊆ pairs G ↔ Sub H G := by
  constructor
  · intro s x y h
    exact (mem_filter.mp (s (show (x,y) ∈ pairs H from mem_filter.mpr ⟨mem_univ _,h⟩))).2
  · exact fun s _ h => mem_filter.mpr ⟨mem_univ _,s (mem_filter.mp h).2⟩

omit [DecidableEq U] in
theorem minimal_sub {H : Graph U} (bad : ¬ Signable H) :
    ∃ Q, Sub Q H ∧ Minimal Q := by
  let p (n : ℕ) := ∃ Q, Sub Q H ∧ ¬ Signable Q ∧ (pairs Q).card = n
  have ex : ∃ n, p n := ⟨_, H, fun _ _ h => h, bad, rfl⟩
  obtain ⟨Q,s,b,e⟩ := Nat.find_spec ex
  refine ⟨Q,s,b,?_⟩
  intro J sub proper
  by_contra j
  have lt : pairs J ⊂ pairs Q :=
    ⟨pairs_sub.mpr sub,fun inc => proper (pairs_sub.mp inc)⟩
  have le := Nat.find_min' ex (show p (pairs J).card from
    ⟨J,fun _ _ h => s (sub h),j,rfl⟩)
  exact (card_lt_card lt).not_ge (e.le.trans le)

/-- Only initial bare degrees occur here. The gap is the paper's strict bound
B(root) - B(nonroot) > 3 (q - 1). No hypotheses on the adaptive choices. -/
structure Three (G : Graph U) where
  roots : Finset U
  core : Finset U
  three : roots.card = 3
  inside : roots ⊆ core
  independent : G.Free roots
  only : ∀ x y, Marked G x y → x ∈ core
  good : Signable (frozen G (core \ roots))
  bad : ∀ x ∈ roots, ¬ Signable (frozen G (insert x (core \ roots)))
  surplus : ∀ x ∈ roots, ∀ y ∈ core, y ∉ roots →
    bareCount G univ y + 3 * (core.card - 1) < bareCount G univ x

namespace Three
variable {G : Graph U} (o : Three G) {P : Finset U} {x y : U}

def finalSet := (univ : Finset U) \ o.roots

def remaining (T : Finset U) := (o.roots ∩ T).card

private theorem one_sub (lo : o.finalSet ⊆ P) (hx : x ∈ o.roots ∩ P) :
    insert x (o.core \ o.roots) ⊆ P := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact (mem_inter.mp hx).2
  exact lo (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩)

theorem terminal (lo : o.finalSet ⊆ P) :
    Signable (frozen G P) ↔ o.remaining P = 0 := by
  constructor
  · intro good
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    exact fun v h => o.bad v (mem_inter.mp h).1 (good.mono (frozen_mono G (o.one_sub lo h)))
  · intro zero
    have no (v : U) (hv : v ∈ P) : v ∉ o.roots := by
      intro r
      have p : 0 < o.remaining P := card_pos.mpr ⟨v,mem_inter.mpr ⟨r,hv⟩⟩
      omega
    apply o.good.mono
    exact fun a b e => ⟨e.1,mem_sdiff.mpr ⟨o.only a b e.1,no a e.2.1⟩,
      mem_sdiff.mpr ⟨o.only b a e.1.symm,no b e.2.2⟩⟩

theorem live_root (lo : o.finalSet ⊆ P) (hx : x ∈ o.roots ∩ P) :
    x ∈ liveSet G P := by
  obtain ⟨Q,s,m⟩ := minimal_sub (o.bad x (mem_inter.mp hx).1)
  have inc := frozen_mono G (o.one_sub lo hx)
  refine mem_filter.mpr ⟨(mem_inter.mp hx).2,Q,fun _ _ e => inc (s e),m,?_⟩
  by_contra out
  apply m.1
  apply o.good.mono
  have other {a b : U} (e : Q.adj a b) : a ∈ o.core \ o.roots := by
    rcases mem_insert.mp (s e).2.1 with rfl|h
    · exact (out ⟨_,e⟩).elim
    exact h
  exact fun _ _ e => ⟨(s e).1,other e,other (Q.symm e)⟩

theorem live_core (hx : x ∈ liveSet G P) : x ∈ o.core := by
  obtain ⟨_,Q,s,_,y,e⟩ := mem_filter.mp hx
  exact o.only x y (s e).1

theorem live_bound (hy : y ∈ o.core) :
    liveCount G P y ≤ o.core.card - 1 := by
  have sub : (liveSet G P).filter (Marked G y) ⊆ o.core.erase y := by
    intro z h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨fun eq => G.loop y (eq ▸ b.1),o.live_core a⟩
  unfold liveCount
  have := card_le_card sub
  have := card_erase_add_one hy
  omega

theorem root_count (lo : o.finalSet ⊆ P) (hx : x ∈ o.roots) :
    bareCount G P x = bareCount G univ x := by
  unfold bareCount
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨lo (mem_sdiff.mpr ⟨mem_univ _,
    fun hz => o.independent x hx z hz e.1⟩),e⟩⟩

/-- Strict separation, valid even if the marked degrees change between trials. -/
theorem scores (C : ℕ) (lo : o.finalSet ⊆ P) (hx : x ∈ o.roots)
    (hy : y ∈ o.core) (out : y ∉ o.roots) :
    pay G P y < pay G P x ∧ shortfall C G P x < shortfall C G P y ∧
      adaptiveScore C G P x < adaptiveScore C G P y := by
  have small : bareCount G P y ≤ bareCount G univ y :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have := o.live_bound (P := P) hy
  have := o.root_count lo hx
  have := o.surplus x hx y hy out
  unfold pay adaptiveScore shortfall
  omega

private theorem live_exists (lo : o.finalSet ⊆ P) (bad : ¬ Signable (frozen G P)) :
    (liveSet G P).Nonempty := by
  have pos : 0 < o.remaining P := Nat.pos_of_ne_zero (fun h => bad ((o.terminal lo).mpr h))
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact ⟨z,o.live_root lo hz⟩

theorem least_root (C : ℕ) (lo : o.finalSet ⊆ P) (bad : ¬ Signable (frozen G P))
    (chosen : Least G P (shortfall C G P) y ∨ Least G P (adaptiveScore C G P) y) :
    y ∈ o.roots ∩ P := by
  have pos : 0 < o.remaining P := Nat.pos_of_ne_zero (fun h => bad ((o.terminal lo).mpr h))
  obtain ⟨z,hz⟩ := card_pos.mp pos
  have live := o.live_root lo hz
  have mem : y ∈ liveSet G P := chosen.elim And.left And.left
  refine mem_inter.mpr ⟨?_,(mem_filter.mp mem).1⟩
  by_contra out
  obtain ⟨_,a,b⟩ := o.scores C lo (mem_inter.mp hz).1 (o.live_core mem) out
  exact chosen.elim (fun f => a.not_ge (f.2 z live)) (fun f => b.not_ge (f.2 z live))

private theorem erase_root (lo : o.finalSet ⊆ P) (hx : x ∈ o.roots ∩ P) :
    o.finalSet ⊆ P.erase x ∧ o.remaining (P.erase x) + 1 = o.remaining P := by
  refine ⟨subset_erase.mpr ⟨lo,fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).1⟩,?_⟩
  unfold remaining
  rw [inter_erase]
  exact card_erase_add_one hx

/-- Every first and second minimizer is a surviving root. The first trial fails
precisely in the nonterminal steps, each of which consumes one root. -/
theorem turn_spec {C b : ℕ} (lo : o.finalSet ⊆ P) (bad : ¬ Signable (frozen G P))
    (t : Turn G C P y x b) :
    y ∈ o.roots ∩ P ∧ x ∈ o.roots ∩ P ∧ o.finalSet ⊆ P.erase x ∧
    o.remaining (P.erase x) + 1 = o.remaining P ∧
    b = (if o.remaining P = 1 then 0 else 1) ∧
    (Signable (frozen G (P.erase x)) ↔ b = 0) := by
  obtain ⟨first,alt⟩ := t
  have hy := o.least_root C lo bad (.inl first)
  obtain ⟨loy,ny⟩ := o.erase_root lo hy
  refine ⟨hy,?_⟩
  rcases alt with ⟨good,rfl,rfl⟩ | ⟨fail,second,rfl⟩
  · have one : o.remaining P = 1 := by rw [← ny,(o.terminal loy).mp good]
    exact ⟨hy,loy,ny,by simp [one],iff_of_true good rfl⟩
  · have many : o.remaining P ≠ 1 := by
      intro h
      exact fail ((o.terminal loy).mpr (by omega))
    have hx := o.least_root C lo bad (.inr second)
    obtain ⟨lox,nx⟩ := o.erase_root lo hx
    refine ⟨hx,lox,nx,by simp [many],?_⟩
    rw [o.terminal lox]
    omega

theorem turn_exists (C : ℕ) (lo : o.finalSet ⊆ P) (bad : ¬ Signable (frozen G P)) :
    ∃ y x b, Turn G C P y x b := by
  have ex := o.live_exists lo bad
  obtain ⟨y,a,f⟩ := exists_min_image _ (shortfall C G P) ex
  by_cases good : Signable (frozen G (P.erase y))
  · exact ⟨y,y,0,⟨a,f⟩,.inl ⟨good,rfl,rfl⟩⟩
  obtain ⟨x,c,d⟩ := exists_min_image _ (adaptiveScore C G P) ex
  exact ⟨y,x,1,⟨a,f⟩,.inr ⟨good,⟨c,d⟩,rfl⟩⟩

theorem finishes {C n f : ℕ} {T : Finset U} (lo : o.finalSet ⊆ P)
    (run : Run G C P T n f) :
    T = o.finalSet ∧ n = o.remaining P ∧ f = n - 1 := by
  induction run with
  | @stop A good =>
    have zero := (o.terminal lo).mp good
    refine ⟨Subset.antisymm ?_ lo,zero.symm,rfl⟩
    intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    have pos : 0 < o.remaining A := card_pos.mpr ⟨z,mem_inter.mpr ⟨h,hz⟩⟩
    omega
  | step bad t _ ih =>
    obtain ⟨_,_,lox,nx,fail,_⟩ := o.turn_spec lo bad t
    obtain ⟨e,a,b⟩ := ih lox
    refine ⟨e,by omega,?_⟩
    split at fail <;> omega

theorem exists_run (C : ℕ) (lo : o.finalSet ⊆ P) :
    ∃ T n f, Run G C P T n f := by
  generalize hn : o.remaining P = m
  induction m generalizing P with
  | zero => exact ⟨_,_,_,.stop ((o.terminal lo).mpr hn)⟩
  | succ m ih =>
    have bad : ¬ Signable (frozen G P) := fun g =>
      Nat.succ_ne_zero m (hn.symm.trans ((o.terminal lo).mp g))
    obtain ⟨y,x,b,t⟩ := o.turn_exists C lo bad
    obtain ⟨_,_,lox,nx,_⟩ := o.turn_spec lo bad t
    obtain ⟨T,n,f,tail⟩ := ih lox (by omega)
    exact ⟨_,_,_,.step bad t tail⟩

/-- A run exists and every run deletes exactly the three roots. There are two
failed probes. The third probe succeeds and deletes the final root. -/
theorem execution (C : ℕ) :
    ¬ Signable G ∧ ¬ Signable (frozen G univ) ∧
      Run G C univ o.finalSet 3 2 ∧
      ∀ T n f, Run G C univ T n f → T = o.finalSet ∧ n = 3 ∧ f = 2 := by
  have lo : o.finalSet ⊆ univ := subset_univ _
  have num : o.remaining univ = 3 := by simp [remaining,o.three]
  have bad : ¬ Signable (frozen G univ) := fun h => by
    have := (o.terminal lo).mp h
    omega
  have all (T n f) (r : Run G C univ T n f) : T = o.finalSet ∧ n = 3 ∧ f = 2 := by
    obtain ⟨e,a,b⟩ := o.finishes lo r
    exact ⟨e,by omega,by omega⟩
  obtain ⟨T,n,f,r⟩ := o.exists_run C lo
  obtain ⟨rfl,rfl,rfl⟩ := all T n f r
  exact ⟨fun h => bad (h.mono fun _ _ e => e.1.1),bad,r,all⟩

end Three
end
end Price58.Walk
