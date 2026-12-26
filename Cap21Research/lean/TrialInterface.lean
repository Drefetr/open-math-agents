import DeletionEdges

/-! Integer data shared by the graph reduction and the price checker.
    A trial has one row per vertex. The two terminal degrees at a surviving
    vertex are retained together with its initial cut row. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

structure Trial (n : ℕ) where
  row : Fin n → CutRow
  pre : Finset (Fin n)
  last : Fin n
  e : Fin n → ℤ
  B : Fin n → ℤ
  degree : Bool → Fin n → ℕ

namespace Trial
variable {n k C q : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

def initial (x : CutRow) : ℤ := 3*x.excess + 2*x.b

/-- Six degree sums, for both edge sets on the whole graph and on
    each side of the initial active cut. -/
def parity (sum : (CutRow → ℤ) → ℤ) : Prop :=
  2 ∣ sum (fun x => x.b) ∧ 2 ∣ sum (fun x => x.m) ∧
  2 ∣ sum (fun x => if x.live then x.a else 0) ∧
  2 ∣ sum (fun x => if x.live then x.q else 0) ∧
  2 ∣ sum (fun x => if x.live then 0 else x.h) ∧
  2 ∣ sum (fun x => if x.live then 0 else x.r)

instance (sum : (CutRow → ℤ) → ℤ) : Decidable (parity sum) := by
  unfold parity
  infer_instance

/-- The active vertices left after the preliminary and final erasures. -/
def tagged (t : Trial n) : Finset (Fin n) :=
  (univ.filter (fun x => (t.row x).live = true)) \ insert t.last t.pre

/-- Integer statistics for the marked edges consumed by all deletions.
    Both the graph record and the weighted profiles use the same formulas. -/
structure EdgeTotals where
  required : ℤ
  qSum : ℤ
  bareCross : ℤ
  marked : ℤ
  bare : ℤ
  pairSum : ℤ
  deriving DecidableEq

def edgeTotals (deleted : (CutRow → ℤ → ℤ → ℤ) → ℤ)
    (stay : (CutRow → ℤ) → ℤ) (pairSum : ℤ) : EdgeTotals :=
  ⟨deleted (fun _ e _ => 8 + e), deleted (fun x _ _ => x.q),
    deleted (fun x _ B => 2*B - x.b - x.h), stay (fun x => x.m), stay (fun x => x.b), pairSum⟩

def EdgeTotals.terminalMarked (a : EdgeTotals) := a.pairSum - 2 * (a.bare - a.bareCross)

def EdgeTotals.lost (a : EdgeTotals) := a.marked - a.terminalMarked

def EdgeTotals.availableTwice (a : EdgeTotals) := a.qSum + a.lost

def EdgeTotals.Fits (a : EdgeTotals) : Prop := 2 * a.required ≤ a.availableTwice

instance (a : EdgeTotals) : Decidable a.Fits := by unfold EdgeTotals.Fits; infer_instance

def edges (t : Trial n) : EdgeTotals :=
  edgeTotals (fun f => ∑ x ∈ insert t.last t.pre, f (t.row x) (t.e x) (t.B x))
    (fun f => ∑ x ∈ t.tagged, f (t.row x))
    (∑ x ∈ t.tagged, ((t.degree false x : ℤ) + t.degree true x))

structure Ready (t : Trial n) (s k : ℕ) : Prop where
  count : ∑ x, (t.row x).count = (s : ℤ)
  erased : t.pre.card = k
  live : (t.row t.last).live = true
  before : ∀ x ∈ t.pre, (t.row x).live = true ∧ x ≠ t.last
  bare : ∑ x, (t.row x).bareFlow = 0
  mark : ∑ x, (t.row x).markFlow = 0
  even : parity (fun f => ∑ x, f (t.row x))
  side : ∀ i, 2 ∣ ∑ x, (t.degree i x : ℤ)
  first : 0 < k → ∃ x ∈ t.pre, t.e x = (t.row x).excess ∧ t.B x = (t.row x).b ∧
    ∀ y, (t.row y).live = true → initial (t.row y) ≤ initial (t.row x)
  edgeCut : t.edges.Fits
  survivorBounds : ∀ x ∉ t.pre, x ≠ t.last →
    2*((t.row x).h : ℤ) + (t.row x).r ≤ (t.degree false x : ℤ) + t.degree true x ∧
    (t.degree false x : ℤ) + t.degree true x ≤ (t.row x).width

/-- All preliminary deletions and the last deletion draw from the
    same set of marked edges. No parity or division is needed. -/
theorem Ready.markedCut {t : Trial n} {s : ℕ} (h : t.Ready s k) :
    2 * (∑ x ∈ insert t.last t.pre, (8 + t.e x)) ≤
      (∑ x ∈ insert t.last t.pre, ((t.row x).q : ℤ)) + t.edges.lost :=
  h.edgeCut

/-- Initially inactive vertices cannot be erased. -/
theorem Ready.budget {t : Trial n} {s : ℕ} (h : t.Ready s k)
    (x : Fin n) (off : (t.row x).live = false) :
    (t.degree false x : ℤ) + t.degree true x ≤ (t.row x).width := by
  refine (h.survivorBounds x ?_ ?_).2
  · intro hx
    exact Bool.false_ne_true (off.symm.trans (h.before x hx).1)
  · rintro rfl
    exact Bool.false_ne_true (off.symm.trans h.live)

theorem Ready.tagged_card {t : Trial n} {s : ℕ} (h : t.Ready s k) :
    t.tagged.card = s - (k+1) := by
  have live : (univ.filter fun x => (t.row x).live = true).card = s := by
    have count := h.count
    simpa only [CutRow.count,sum_boole,Nat.cast_inj] using count
  have last : t.last ∉ t.pre := fun e => (h.before _ e).2 rfl
  have sub : insert t.last t.pre ⊆ univ.filter fun x => (t.row x).live = true := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact h.live
    · exact (h.before _ hx).1
  rw [tagged,card_sdiff_of_subset sub,live,card_insert_of_notMem last,h.erased]

private theorem twice (H : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
    2 ∣ ∑ y ∈ F, into H F y := by
  change 2 ∣ mass H F
  induction F using Finset.induction_on with
  | empty => simp [mass]
  | @insert y F hy ih =>
    rw [mass_erase H (mem_insert_self y F),erase_insert hy]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem mb (G : SimpleGraph (Fin n)) (x : Fin n) :
    ((cutRow G x).b : ℤ) = into (bare G) univ x := by rw [into_card]; rfl
private theorem mm (G : SimpleGraph (Fin n)) (x : Fin n) :
    ((cutRow G x).m : ℤ) = into (markedGraph G) univ x := by
  rw [into_card]
  exact congrArg Nat.cast (mark_univ G x).symm
private theorem mq (G : SimpleGraph (Fin n)) (x : Fin n) :
    ((cutRow G x).q : ℤ) = into (markedGraph G) (activeSet G) x := by rw [into_card]; rfl
private theorem onSet (G : SimpleGraph (Fin n)) (x : Fin n) :
    (cutRow G x).live = true ↔ x ∈ liveSet G univ := by
  rw [root_live,mem_activeSet]
  exact decide_eq_true_iff

theorem graph_parity (G : SimpleGraph (Fin n)) :
    parity (fun f => ∑ x, f (cutRow G x)) := by
  have h (H : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
      2 ∣ ∑ y ∈ F, (degTo H F y : ℤ) := by
    have d := twice H F
    simp only [into_card] at d
    exact d
  have off : univ.filter (fun x => ¬ active G x) = (activeSet G)ᶜ := by ext; simp
  unfold parity
  simp only [mb,mm,row_h,row_r]
  refine ⟨twice _ _,twice _ _,?_,?_,?_,?_⟩
  all_goals
    simp only [cutRow,decide_eq_true_eq,sum_ite,sum_const_zero,
      add_zero,zero_add,off]
  · exact h (bare G) (activeSet G)
  · exact h (markedGraph G) (activeSet G)
  · exact h (bare G) (activeSet G)ᶜ
  · exact h (markedGraph G) (activeSet G)ᶜ

private theorem score (C : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n)
    (hx : x ∈ liveSet G univ) :
    adaptiveScore C G univ x = 2*((C:ℤ)-8) - initial (cutRow G x) := by
  rw [initial,CutRow.excess,if_pos ((onSet G x).mpr hx),mq,mb,← root_live]
  unfold adaptiveScore gapAt shortfall deficit extraAt
  ring

private theorem length {P : Finset (Fin n)} (s : Series C q β G T z D P k p) :
    (P \ T).card = k := by
  induction s with
  | stop => simp
  | @step P k x p hx _ _ next ih =>
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun g => (mem_erase.mp (next.last.1 g)).1 rfl⟩
    rw [← card_erase_add_one h,show (P \ T).erase x = P.erase x \ T by ext; simp; tauto,ih]

def record (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (d : Bool → Fin n → ℕ) : Trial n :=
  ⟨cutRow G,univ \ T,z,fun y => extraAt G (D y) y,fun y => into (bare G) (D y) y,d⟩

theorem tagged_record (d : Bool → Fin n → ℕ) :
    (record G T z D d).tagged = T.erase z ∩ activeSet G := by
  ext x
  simp only [tagged,record,mem_sdiff,mem_filter,mem_univ,onSet,root_live,
    mem_insert,mem_inter,mem_erase]
  tauto

private theorem deleted_record (d : Bool → Fin n → ℕ) :
    insert (record G T z D d).last (record G T z D d).pre = univ \ T.erase z := by
  ext x
  simp [record]
  tauto

private theorem splitTerminal (H : SimpleGraph (Fin n)) (F A : Finset (Fin n)) :
    (∑ x ∈ A, into H univ x) - (∑ x ∈ A, into H (univ \ F) x) = ∑ x ∈ A, into H F x := by
  rw [sub_eq_iff_eq_add',← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sum_sdiff (subset_univ F)).symm

/-- Reconstruct the marked mass on surviving active vertices using
    only the paired degrees, initial bare degrees and deletion labels. -/
theorem terminalMarked_record (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (record G T z D (fun i => graphDegree (side (untrimmed good) i))).edges.terminalMarked =
    ∑ x ∈ T.erase z ∩ activeSet G, into (markedGraph G) (T.erase z) x := by
  have load := sides_active_load (S := T.erase z ∩ activeSet G) inter_subset_left (untrimmed good)
  simp only [loadOn,weighted,sum_add_distrib,← Finset.mul_sum] at load
  unfold EdgeTotals.terminalMarked edges edgeTotals
  simp only [tagged_record,deleted_record]
  simp only [record,sum_add_distrib]
  rw [s.bareCrossing]
  simp only [mb]
  rw [splitTerminal,load]
  ring

theorem lost_record (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (record G T z D (fun i => graphDegree (side (untrimmed good) i))).edges.lost =
    ∑ x ∈ T.erase z ∩ activeSet G, into (markedGraph G) (univ \ T.erase z) x := by
  rw [EdgeTotals.lost,terminalMarked_record s good]
  unfold edges edgeTotals
  rw [tagged_record]
  simp only [record,mm]
  have := splitTerminal (markedGraph G) (T.erase z) (T.erase z ∩ activeSet G)
  omega

theorem edgeCut_record (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (record G T z D (fun i => graphDegree (side (untrimmed good) i))).edges.Fits := by
  rw [EdgeTotals.Fits,EdgeTotals.availableTwice,lost_record s good]
  unfold edges edgeTotals
  rw [deleted_record]
  exact s.markedEdges

theorem ready (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (record G T z D (fun i => graphDegree (side (untrimmed good) i))).Ready (supportSize G) k := by
  have last := s.last.2.1
  have onT (x) (h : Live G T x) : (cutRow G x).live = true :=
    (onSet G x).mpr (liveSet_subset (subset_univ T) (mem_filter.mpr ⟨h.mem,h⟩))
  refine ⟨count_live G,length s,onT _ last,?_,bareFlow_zero G,markFlow_zero G,graph_parity G,
    ?_,?_,edgeCut_record s good,?_⟩
  · intro x hx
    have live := (s.pre hx).2.1
    exact ⟨(onSet G x).mpr (liveSet_subset (subset_univ _) (mem_filter.mpr ⟨live.mem,live⟩)),
      fun e => (mem_sdiff.mp hx).2 (e.symm ▸ last.mem)⟩
  · intro i
    have a := twice (side (untrimmed good) i) univ
    simp only [into_card] at a
    exact a
  · intro pos
    change ∃ x ∈ univ \ T, extraAt G (D x) x = (cutRow G x).excess ∧
      into (bare G) (D x) x = ((cutRow G x).b:ℤ) ∧
      ∀ y, (cutRow G y).live = true → initial (cutRow G y) ≤ initial (cutRow G x)
    cases s with
    | stop => omega
    | @step _ _ x _ hx least eq next =>
      have live : x ∈ liveSet G univ := mem_filter.mpr ⟨hx.mem,hx⟩
      refine ⟨x,mem_sdiff.mpr ⟨hx.mem,fun g => (mem_erase.mp (next.last.1 g)).1 rfl⟩,?_,?_,?_⟩
      · rw [eq,CutRow.excess,if_pos ((onSet G x).mpr live),mq,← root_live]; rfl
      · rw [eq,mb]
      · intro y hy
        have ly := (onSet G y).mp hy
        have l := least y ly
        rw [score _ _ _ live,score _ _ _ ly] at l
        omega
  · intro x keep ne
    change x ∉ univ \ T at keep
    have hx : x ∈ T.erase z := mem_erase.mpr ⟨ne,by simpa using keep⟩
    have pair := sides_active_load (singleton_subset_iff.mpr hx) (untrimmed good)
    simp only [loadOn,sum_singleton] at pair
    dsimp only [record]
    have sub := s.inactiveRemain
    have lb := into_mono (bare G) sub x
    have lm := into_mono (markedGraph G) sub x
    rw [into_card (bare G) (activeSet G)ᶜ] at lb
    rw [into_card (markedGraph G) (activeSet G)ᶜ] at lm
    rw [pair,row_h,row_r,CutRow.width,CutRow.d,Nat.cast_add,mb,mm]
    unfold weighted degTo
    have := into_mono (bare G) (subset_univ (T.erase z)) x
    have := into_mono (markedGraph G) (subset_univ (T.erase z)) x
    omega

/-- Graph-free checker contract. A predicate may inspect the entire
    integer trial or use the original price test at (s,k,m). -/
def Solves (M : PriceCheck.Model)
    (pass : Trial M.n → ℕ → ℕ → ℤ → Prop) : Prop :=
  ∀ s k, M.q+k ≤ s → s ≤ M.n → ∀ t : Trial M.n, t.Ready s k →
    ∀ m, M.lo ≤ m → m ≤ M.hi → pass t s k m

/-- The order, cap, witness parameters and peak range come from the model.
    Both the walk and the terminal colouring used to build the integer
    trial are supplied to the proof consuming the checker's answer. -/
theorem reduce {M : PriceCheck.Model} {H : SimpleGraph (Fin M.n)}
    {F : Finset (Fin M.n)} {a U : ℤ}
    {pass : Trial M.n → ℕ → ℕ → ℤ → Prop}
    (cover : Solves M pass) (L : Ledger M.C M.q M.beta H F k p a U)
    (size : M.q+k ≤ supportSize H)
    (finish : ∀ T z D, F = T.erase z → Series M.C M.q M.beta H T z D univ k p →
      ∀ c (good : GoodColouring (restrict (markedGraph H) (T.erase z)) c),
        (∀ m, M.lo ≤ m → m ≤ M.hi →
          pass (record H T z D (fun i => graphDegree (side (untrimmed good) i))) (supportSize H) k m) →
        False) : False := by
  obtain ⟨T,z,D,rfl,s⟩ := L.route.record
  obtain ⟨c,good⟩ := L.good
  have hi : supportSize H ≤ M.n :=
    (card_le_univ (activeSet H)).trans_eq (Fintype.card_fin _)
  exact finish T z D rfl s c good (cover _ _ size hi _ (ready s good))

/-- The witness lower bounds and strict comparison are the only
    cap-specific inputs needed to obtain the common ledger. -/
theorem route {M : PriceCheck.Model} {H : SimpleGraph (Fin M.n)}
    (hq : 2 ≤ M.q) (hc : 8 ≤ M.C) (hb : 8 ≤ M.beta)
    (h4 : H.CliqueFree 4) (cap : graphCap H M.C)
    (sz : OrderFloor H M.q) (fl : ∀ Q, Witness H Q → M.beta ≤ exc Q)
    (bad : ¬ Colourable H) :
    ∃ k F p a U, Ledger M.C M.q M.beta H F k p a U ∧ M.q+k ≤ supportSize H := by
  obtain ⟨k,F,p,a,w,g,r,size,_,_⟩ := adaptive_walk_route hq hc hb h4 cap sz fl bad
  exact ⟨k,F,p,a,_,⟨w,g,r,rfl⟩,size⟩

#print axioms route
#print axioms reduce
#print axioms graph_parity
#print axioms tagged_record
#print axioms terminalMarked_record
#print axioms lost_record
#print axioms edgeCut_record
#print axioms ready
#print axioms Ready.markedCut
#print axioms Ready.budget
#print axioms Ready.tagged_card
end Trial
end
end Erdos151.Adaptive
