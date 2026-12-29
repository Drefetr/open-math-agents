import CubeBase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SetFamily.Compression.Down

/-!
For a down-set, the diameter condition also bounds all pairwise unions. Here we
prove the sharp bound for that union condition, with rigidity. At each induction
step it suffices to shift away from one coordinate. We work on the two slices,
so there is no need to sort the ground type or preserve closure while shifting.
-/

namespace Price58
open Finset

variable {α : Type*} [DecidableEq α]
variable {s x : Finset α} {F : Finset (Finset α)} {k : ℕ}

private lemma origin_mem : x ∈ ball s k ∅ ↔ x ⊆ s ∧ x.card ≤ k := by simp

/-- The explicit binomial form of the size bound. -/
theorem ball_volume {c : Finset α} (hc : c ⊆ s) (k : ℕ) :
    (ball s k c).card = ∑ i ∈ range (k+1), s.card.choose i := by
  have e : ball s k ∅ = (range (k+1)).biUnion fun i => powersetCard i s := by
    ext x
    rw [origin_mem, mem_biUnion]
    constructor
    · exact fun h => ⟨x.card, mem_range.mpr (Nat.lt_succ_of_le h.2),
        mem_powersetCard.mpr ⟨h.1, rfl⟩⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨sub, rfl⟩ := mem_powersetCard.mp hx
      exact ⟨sub, Nat.le_of_lt_succ (mem_range.mp hi)⟩
  rw [card_ball hc, e, card_biUnion (s.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp only [card_powersetCard]

/-- A and B are the slices missing and containing the distinguished coordinate,
respectively, after removing the coordinate. -/
private structure Slices (s : Finset α) (k : ℕ) (A B : Finset (Finset α)) : Prop where
  low : ∀ x ∈ A, x ⊆ s
  high : ∀ x ∈ B, x ⊆ s
  aa : ∀ x ∈ A, ∀ y ∈ A, (x ∪ y).card ≤ 2*k+2
  ab : ∀ x ∈ A, ∀ y ∈ B, (x ∪ y).card ≤ 2*k+1
  bb : ∀ x ∈ B, ∀ y ∈ B, (x ∪ y).card ≤ 2*k+1

/-- If two upper sets saturate the bound, choose a coordinate outside
their union. Move every eligible upper set down, inserting this spare
coordinate. The sizes of the original sets are preserved by these moves. -/
private lemma improve {A B : Finset (Finset α)} (h : Slices s k A B) (n : 2*k+2 ≤ s.card) :
    ∃ U V, Slices s k U V ∧ U.card + V.card = A.card + B.card ∧
    (∀ x ∈ V, ∀ y ∈ V, (x ∪ y).card ≤ 2*k) ∧
    ((∀ x ∈ U, x.card ≤ k+1) → (∀ y ∈ V, y.card ≤ k) →
      (∀ x ∈ A, x.card ≤ k+1) ∧ (∀ y ∈ B, y.card ≤ k)) := by
  by_cases good : ∀ x ∈ B, ∀ y ∈ B, (x ∪ y).card ≤ 2*k
  · exact ⟨A, B, h, rfl, good, fun u v => ⟨u, v⟩⟩
  have bad : ∃ x ∈ B, ∃ y ∈ B, 2*k < (x ∪ y).card := by
    by_contra! hg
    exact good hg
  obtain ⟨x, hx, y, hy, hxy⟩ := bad
  obtain ⟨i, hi⟩ := sdiff_nonempty_of_card_lt_card
    (show (x ∪ y).card < s.card from Nat.lt_of_le_of_lt (h.bb _ hx _ hy) n)
  obtain ⟨his, hni⟩ := mem_sdiff.mp hi
  let R := B.filter (fun z => i ∉ z ∧ insert i z ∉ A)
  have xr : x ∈ R := by
    refine mem_filter.mpr ⟨hx, fun hix => hni (mem_union.mpr (.inl hix)), ?_⟩
    intro him
    have e := h.ab _ him _ hy
    rw [insert_union, card_insert_of_notMem hni] at e
    omega
  have hr : R ⊆ B := filter_subset _ _
  let E := R.image (insert i)
  have dis : Disjoint A E := by
    refine disjoint_left.mpr ?_
    intro z hz he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hw).2.2 hz
  have ce : E.card = R.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    have hip := (mem_filter.mp (show p ∈ R from hp)).2.1
    have hiq := (mem_filter.mp (show q ∈ R from hq)).2.1
    simpa only [erase_insert hip, erase_insert hiq] using
      congrArg (fun t : Finset α => t.erase i) he
  have sizes : (A ∪ E).card + (B \ R).card = A.card + B.card := by
    rw [card_union_of_disjoint dis, ce]
    have := card_sdiff_add_card_eq_card hr
    omega
  have new : Slices s k (A ∪ E) (B \ R) := by
    have ea : ∀ p ∈ E, ∀ q ∈ A, (p ∪ q).card ≤ 2*k+2 := by
      intro p hp q hq
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      rw [union_comm, union_insert]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (h.ab _ hq _ (hr hw)))
    constructor
    · intro p hp
      rcases mem_union.mp hp with ha | he
      · exact h.low _ ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      exact insert_subset his (h.high _ (hr hw))
    · exact fun p hp => h.high p (mem_sdiff.mp hp).1
    · intro p hp q hq
      rcases mem_union.mp hp with ap | ep <;> rcases mem_union.mp hq with aq | eq
      · exact h.aa _ ap _ aq
      · rw [union_comm]
        exact ea _ eq _ ap
      · exact ea _ ep _ aq
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ep
      obtain ⟨w, hw, rfl⟩ := mem_image.mp eq
      rw [insert_union, union_insert, insert_idem]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (h.bb _ (hr hv) _ (hr hw)))
    · intro p hp q hq
      obtain ⟨bq, nq⟩ := mem_sdiff.mp hq
      rcases mem_union.mp hp with ap | ep
      · exact h.ab _ ap _ bq
      obtain ⟨w, hw, rfl⟩ := mem_image.mp ep
      rw [insert_union, ← union_insert]
      by_cases hiq : i ∈ q
      · rw [insert_eq_of_mem hiq]
        exact h.bb _ (hr hw) _ bq
      have qa : insert i q ∈ A := by
        by_contra hq'
        exact nq (mem_filter.mpr ⟨bq, hiq, hq'⟩)
      rw [union_comm]
      exact h.ab _ qa _ (hr hw)
    · exact fun p hp q hq => h.bb _ (mem_sdiff.mp hp).1 _ (mem_sdiff.mp hq).1
  obtain ⟨U, V, h', hcard, strong, back⟩ := improve new n
  refine ⟨U, V, h', hcard.trans sizes, strong, ?_⟩
  intro au bv
  obtain ⟨a, b⟩ := back au bv
  refine ⟨fun p hp => a _ (mem_union.mpr (.inl hp)), ?_⟩
  intro p hp
  by_cases rp : p ∈ R
  · have ca := a (insert i p) (mem_union.mpr (.inr (mem_image.mpr ⟨p, rp, rfl⟩)))
    rw [card_insert_of_notMem (mem_filter.mp rp).2.1] at ca
    exact Nat.le_of_succ_le_succ ca
  exact b _ (mem_sdiff.mpr ⟨hp, rp⟩)
termination_by B.card
decreasing_by
  change (B \ R).card < B.card
  have cr := card_pos.mpr (show R.Nonempty from ⟨x, xr⟩)
  have := card_sdiff_add_card_eq_card hr
  omega

private lemma antipodal (hn : s.card = 2*k+1)
    (hs : ∀ x ∈ F, x ⊆ s) (hu : ∀ x ∈ F, ∀ y ∈ F, (x ∪ y).card ≤ 2*k) :
    F.card ≤ (ball s k ∅).card := by
  let f : Finset α → Finset α := fun x => if x.card ≤ k then x else s \ x
  have maps : F.image f ⊆ ball s k ∅ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    apply origin_mem.mpr
    dsimp [f]
    split
    · exact ⟨hs _ hy, by assumption⟩
    · refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset (hs _ hy)]
      omega
  have neq : ∀ x ∈ F, ∀ y ∈ F, x ≠ s \ y := by
    intro x hx y hy eq
    have := hu _ hx _ hy
    rw [eq, sdiff_union_of_subset (hs _ hy)] at this
    omega
  have inj : Set.InjOn f F := by
    intro x hx y hy he
    dsimp [f] at he
    split at he <;> split at he
    · exact he
    · exact (neq _ hx _ hy he).elim
    · exact (neq _ hy _ hx he.symm).elim
    have := congrArg (fun t => s \ t) he
    simpa only [Finset.sdiff_sdiff_eq_self (hs _ hx), Finset.sdiff_sdiff_eq_self (hs _ hy)] using this
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card maps)

private lemma origin_add (a : α) (ha : a ∉ s) :
    (ball (insert a s) (k+1) ∅).card = (ball s (k+1) ∅).card + (ball s k ∅).card := by
  let F := ball (insert a s) (k+1) ∅
  have low : F.nonMemberSubfamily a = ball s (k+1) ∅ := by
    ext x
    rw [mem_nonMemberSubfamily, origin_mem, origin_mem]
    exact ⟨fun h => ⟨(subset_insert_iff_of_notMem h.2).mp h.1.1, h.1.2⟩,
      fun h => ⟨⟨h.1.trans (subset_insert _ _), h.2⟩, notMem_mono h.1 ha⟩⟩
  have high : F.memberSubfamily a = ball s k ∅ := by
    ext x
    rw [mem_memberSubfamily, origin_mem, origin_mem]
    by_cases ax : a ∈ x
    · exact iff_of_false (fun h => h.2 ax) (fun h => ha (h.1 ax))
    simp [ax, insert_subset_insert_iff ax, card_insert_of_notMem ax]
  have := card_memberSubfamily_add_card_nonMemberSubfamily a F
  rw [low, high, Nat.add_comm] at this
  exact this.symm

/-- Diameter estimate for union-bounded families, with the rigid case. -/
theorem cube_union (hn : 2*k + 1 ≤ s.card) (hs : ∀ x ∈ F, x ⊆ s)
    (hu : ∀ x ∈ F, ∀ y ∈ F, (x ∪ y).card ≤ 2*k) :
    F.card ≤ (ball s k ∅).card ∧
      (2*k + 2 ≤ s.card → F.card = (ball s k ∅).card → F = ball s k ∅) := by
  induction s using Finset.induction_on generalizing k F with
  | empty => simp at hn
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hn
    cases k with
    | zero =>
      have sub : F ⊆ ball (insert a s) 0 ∅ := by
        intro x hx
        have h := hu _ hx _ hx
        rw [union_idempotent] at h
        exact origin_mem.mpr ⟨hs _ hx, h⟩
      exact ⟨card_le_card sub, fun _ he => eq_of_subset_of_card_le sub he.ge⟩
    | succ k =>
      by_cases bd : (insert a s).card = 2*(k+1)+1
      · exact ⟨antipodal bd hs hu, by omega⟩
      rw [card_insert_of_notMem ha] at bd
      have ns : 2*k+3 ≤ s.card := by omega
      let A := F.nonMemberSubfamily a
      let B := F.memberSubfamily a
      have sc : Slices s k A B := by
        constructor
        · intro x hx
          obtain ⟨hf, hn⟩ := mem_nonMemberSubfamily.mp hx
          exact (subset_insert_iff_of_notMem hn).mp (hs _ hf)
        · intro x hx
          obtain ⟨hf, hn⟩ := mem_memberSubfamily.mp hx
          exact (insert_subset_insert_iff hn).mp (hs _ hf)
        · intro x hx y hy
          have := hu _ (mem_nonMemberSubfamily.mp hx).1 _ (mem_nonMemberSubfamily.mp hy).1
          omega
        · intro x hx y hy
          obtain ⟨xf, nx⟩ := mem_nonMemberSubfamily.mp hx
          obtain ⟨yf, ny⟩ := mem_memberSubfamily.mp hy
          have := hu _ xf _ yf
          rw [union_insert, card_insert_of_notMem (by simp [nx, ny])] at this
          omega
        · intro x hx y hy
          obtain ⟨xf, nx⟩ := mem_memberSubfamily.mp hx
          obtain ⟨yf, ny⟩ := mem_memberSubfamily.mp hy
          have := hu _ xf _ yf
          rw [insert_union, union_insert, insert_idem,
            card_insert_of_notMem (by simp [nx, ny])] at this
          omega
      obtain ⟨U, V, uv, sizes, strong, back⟩ := improve sc (by omega)
      have tot : U.card + V.card = F.card := sizes.trans
        ((Nat.add_comm _ _).trans (card_memberSubfamily_add_card_nonMemberSubfamily a F))
      have hu' := (ih (k := k+1) (by omega) uv.low (by
        simpa only [Nat.mul_add, Nat.mul_one] using uv.aa)).1
      obtain ⟨hv', ev⟩ := ih (k := k) (by omega) uv.high strong
      have add := origin_add (k := k) a ha
      refine ⟨by omega, ?_⟩
      intro _ eq
      have vball := ev (by omega) (by omega)
      have su : ∀ x ∈ U, x.card ≤ k+1 := by
        intro x hx
        by_contra! big
        obtain ⟨z, zx, cz⟩ := exists_subset_card_eq (show k+2 ≤ x.card from big)
        obtain ⟨w, ws, cw⟩ := exists_subset_card_eq
          (show k ≤ (s \ z).card by have := le_card_sdiff z s; omega)
        have wV : w ∈ V := by
          rw [vball]
          exact origin_mem.mpr ⟨ws.trans sdiff_subset, cw.le⟩
        have d : Disjoint z w := by
          exact disjoint_left.mpr fun _ hz hw => (mem_sdiff.mp (ws hw)).2 hz
        have ub := (card_le_card (union_subset_union_left zx)).trans (uv.ab _ hx _ wV)
        rw [card_union_of_disjoint d] at ub
        omega
      obtain ⟨aa, bb⟩ := back su (fun y hy => (origin_mem.mp (vball ▸ hy)).2)
      refine eq_of_subset_of_card_le ?_ eq.ge
      intro x hx
      refine origin_mem.mpr ⟨hs _ hx, ?_⟩
      by_cases ax : a ∈ x
      · have e : x.erase a ∈ B := mem_memberSubfamily.mpr
          ⟨by rwa [insert_erase ax], notMem_erase _ _⟩
        have := bb _ e
        have := card_erase_add_one ax
        omega
      exact aa _ (mem_nonMemberSubfamily.mpr ⟨hx, ax⟩)

end Price58
