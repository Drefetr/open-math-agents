import order67_lean.selection32.Insert
import order67_lean.selection32.Start

namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical

variable {G : Host} {c d : Triple} {r : V → Nat} {n : Nat} {v : V}

def Agrees (Y : Set67) (c d : Triple) : Prop :=
  ∀ x y, Y x → Y y → ∀ i, c i x y = d i x y

theorem keep_unique {Y : Set67} (one : UniqueCopy G Y c) (eq : Agrees Y d c) :
    UniqueCopy G Y d := by
  intro x y e
  simp only [eq x y e.2.1 e.2.2]
  exact one x y e

theorem past_mono {m : Nat} (le : m ≤ n) (h : past G r m v) : past G r n v :=
  h.imp_right (fun a => ⟨a.1,Nat.lt_of_lt_of_le a.2 le⟩)

theorem past_earlier (lt : r v < n) {y} (e : earlier G r v y) : past G r n y :=
  past_mono (Nat.le_of_lt lt) e.1

theorem agrees_z (agree : Agrees (past G r n) c d) (hv : highs G v) (lt : r v < n) :
    z G r c v = z G r d v := by
  funext i
  unfold z
  apply congrArg count
  funext y
  apply propext
  by_cases h : earlier G r v y
  · rw [agree _ _ (.inr ⟨hv,lt⟩) (past_earlier lt h)]
  · simp [h]

theorem past_one (ord : Ordered G r) (hv : highs G v) (eq : r v = n) :
    past G r (n+1) = addVertex (past G r n) v := by
  funext y
  apply propext
  constructor
  · rintro (h|⟨h,t⟩)
    · exact .inr (.inl h)
    by_cases lt : r y < n
    · exact .inr (.inr ⟨h,lt⟩)
    · exact .inl (ord y v h hv (by omega))
  · rintro (rfl|a)
    · exact .inr ⟨hv,by omega⟩
    · exact past_mono (Nat.le_succ _) a

theorem first_cost (one : UniqueCopy G (past G r n) c) (hv : highs G v) (lt : r v < n) :
    surplus (s G r) (z G r c) v = 0 := by
  unfold surplus z s
  rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_add,Int.sub_eq_zero]
  apply total_congr
  intro y
  by_cases h : earlier G r v y
  · have eq := one v y ⟨h.2,.inr ⟨hv,lt⟩,past_earlier lt h⟩
    simp only [keep,h,true_and,if_true]
    split <;> split <;> split <;> simp_all
  · simp [keep,h]

/-- A local improvement may be requested at a later vertex, using the
original bits on the initial set. -/
def Offers (G : Host) (r : V → Nat) (n : Nat) (c : Triple) (a : V → Nat) : Prop :=
  ∀ v, highs G v → n ≤ r v → a v < q (s G r v) →
    (∀ y, earlier G r v y → past G r n y) ∧
    ∃ u, Legal G (earlier G r v) c u ∧ (s G r v ≤ 6 → Spread (earlier G r v) u) ∧
      copies (earlier G r v) u ≤ s G r v + a v

theorem next_spokes {m} {a : V → Nat} (k : K4Free G) (cap : Cap G)
    (small : SmallCover G) (hv : highs G v) (le : m ≤ r v)
    (offer : Offers G r m c a) (agree : Agrees (past G r m) d c)
    (good : Admissible G (past G r (r v)) d) (need : Needed G (past G r (r v)) d) :
    ∃ u, Legal G (earlier G r v) d u ∧ (s G r v ≤ 6 → Spread (earlier G r v) u) ∧
      copies (earlier G r v) u ≤ s G r v + a v := by
  by_cases improve : a v < q (s G r v)
  · obtain ⟨sub,u,legal,spread,cost⟩ := offer v hv le improve
    refine ⟨u,?_,spread,cost⟩
    intro i x y hx hy e
    rw [agree _ _ (sub _ hx) (sub _ hy)]
    exact legal i x y hx hy e
  have fresh : ¬ past G r (r v) v := fun h =>
    h.elim (fun t => t.2 hv) (fun t => Nat.lt_irrefl _ t.2)
  obtain ⟨u,leg,sp,price⟩ := regular_step k cap small hv fresh good need
  exact ⟨u,leg,sp,Nat.le_trans price (Nat.add_le_add_left (Nat.le_of_not_gt improve) _)⟩

/-- After processing a prefix, costs refer to the same triple that is
admissible on that prefix. Later steps leave all earlier bits unchanged. -/
theorem run_order {m} {a : V → Nat} (k : K4Free G) (cap : Cap G)
    (small : SmallCover G) (ord : Ordered G r)
    (good : Admissible G (past G r m) c) (cov : Cover G (past G r m) c)
    (one : UniqueCopy G (past G r m) c) (offer : Offers G r m c a) (le : m ≤ n) :
    ∃ d, Admissible G (past G r n) d ∧ Needed G (past G r n) d ∧
      Agrees (past G r m) d c ∧
      ∀ v, highs G v → r v < n → surplus (s G r) (z G r d) v ≤ a v := by
  induction le with
  | refl =>
    refine ⟨c,good,fun _ _ x y e _ _ => cov x y e,fun _ _ _ _ _ => rfl,?_⟩
    intro v hv lt
    rw [first_cost one hv lt]
    omega
  | @step n le ih =>
    obtain ⟨d,ok,need,same,price⟩ := ih
    by_cases h : ∃ v, highs G v ∧ r v = n
    · obtain ⟨v,hv,rfl⟩ := h
      obtain ⟨u,leg,sp,cost⟩ := next_spokes k cap small hv le offer same ok need
      have fresh : ¬ past G r (r v) v := fun t =>
        t.elim (fun a => a.2 hv) (fun a => Nat.lt_irrefl _ a.2)
      have eq : Agrees (past G r (r v)) (put d v u) d :=
        fun x y hx hy i => put_old fresh x y hx hy i
      rw [past_one ord hv rfl]
      refine ⟨put d v u,put_good ok leg fresh,put_needed k cap hv fresh need sp,?_,?_⟩
      · exact fun x y hx hy i =>
          (eq _ _ (past_mono le hx) (past_mono le hy) i).trans (same x y hx hy i)
      · intro w hw lt
        by_cases less : r w < r v
        · simp only [surplus,agrees_z eq hw less]
          exact price _ hw less
        have sameV := ord w v hw hv (by omega)
        subst w
        have spoke (i) : z G r (put d v u) v i = used (earlier G r v) u i := by
          simp [z,used,put]
        unfold copies at cost
        simp only [surplus,spoke]
        omega
    · have eq : past G r (n+1) = past G r n := by
        funext y
        apply propext
        refine ⟨?_,past_mono (Nat.le_succ _)⟩
        rintro (t|⟨hy,lt⟩)
        · exact .inl t
        have ne : r y ≠ n := fun e => h ⟨_,hy,e⟩
        exact .inr ⟨hy,by omega⟩
      rw [eq]
      refine ⟨d,ok,need,same,?_⟩
      intro w hw lt
      have ne : r w ≠ n := fun e => h ⟨_,hw,e⟩
      exact price w hw (by omega)

theorem finish {m} {a : V → Nat} (k : K4Free G) (cap : Cap G)
    (small : SmallCover G) (ord : Ordered G r)
    (good : Admissible G (past G r m) c) (cov : Cover G (past G r m) c)
    (one : UniqueCopy G (past G r m) c) (offer : Offers G r m c a)
    (le : m ≤ n) (all : ∀ v, highs G v → r v < n) :
    ∃ d, Admissible G (outside G) d ∧ Needed G (outside G) d ∧
      UniqueCopy G (inactive G) d ∧
      ∀ v, highs G v → surplus (s G r) (z G r d) v ≤ a v := by
  obtain ⟨d,ok,need,same,price⟩ := run_order k cap small ord good cov one offer le
  have ext : past G r n = outside G := by
    funext v
    apply propext
    refine ⟨fun h => past_out k cap h,?_⟩
    intro h
    by_cases hv : highs G v
    · exact .inr ⟨hv,all v hv⟩
    · exact .inl ⟨h,hv⟩
  rw [ext] at ok need
  refine ⟨d,ok,need,?_,fun v h => price v h (all v h)⟩
  exact fun x y e => keep_unique one same x y ⟨e.1,.inl e.2.1,.inl e.2.2⟩

theorem inactive_offers {i0} (k : K4Free G) (cap : Cap G) (b : Bonus G i0 c) :
    Offers G r 0 c (fun v => qStep i0 (ell G v) (s G r v)) := by
  intro v hv _ imp
  have eq : s G r v = ell G v := by
    apply Classical.byContradiction
    intro h
    simp [qStep,h] at imp
  have case' : i0 ≤ 6 ∨ s G r v = 7 := by
    by_cases a : i0 ≤ 6
    · exact .inl a
    by_cases h : s G r v = 7
    · exact .inr h
    · simp [qStep,h,a] at imp
  have sub (y) (h : earlier G r v y) : inactive G y := by
    apply Classical.byContradiction
    intro no
    have : ell G v < s G r v := count_lt (fun _ a => ⟨.inl a.1,a.2⟩) h (fun a => no a.1)
    omega
  have le : s G r v ≤ 7 :=
    Nat.le_trans (count_mono fun _ h => h.2) (seven_cap k cap hv)
  refine ⟨fun y h => .inl (sub y h),?_⟩
  dsimp only
  rw [← eq]
  exact b _ sub (fun _ _ hx hy e => (link_chord hx hy e).1) (link_tf k) le case'

theorem fixed_order {i0 n} (k : K4Free G) (cap : Cap G) (small : SmallCover G)
    (ord : Ordered G r) (all : ∀ v, highs G v → r v < n)
    (good : Admissible G (inactive G) c) (cov : Cover G (inactive G) c)
    (one : UniqueCopy G (inactive G) c) (b : Bonus G i0 c) :
    ∃ d, Admissible G (outside G) d ∧ Needed G (outside G) d ∧
      UniqueCopy G (inactive G) d ∧
      ∀ v, highs G v → surplus (s G r) (z G r d) v ≤ qStep i0 (ell G v) (s G r v) := by
  have zero : past G r 0 = inactive G := by funext v; simp [past]
  rw [← zero] at good cov one
  exact finish k cap small ord good cov one (inactive_offers k cap b) (Nat.zero_le _) all

end Erdos151.Order67.Selection32
