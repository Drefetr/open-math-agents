import ReachGate176

/-! Choose a live vertex maximising twice its current marked excess plus
its remaining bare degree. Record the actual walk and the state at each
deletion. No optimality assumption on the terminal vertex is needed. -/
namespace Erdos151.Cap21.Priority
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section


def priorityScore {n : ℕ} (_C : ℕ) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  -(2*extraAt G P x + into (bare G) P x)

inductive Run {n : ℕ} (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (z : Fin n) (D : Fin n → Finset (Fin n)) :
    Finset (Fin n) → ℕ → ℤ → Prop where
  | stop (hz : Live G T z) (lo : q ≤ (liveSet G T).card) (en : β ≤ energy G T)
      (eq : D z = T) : Run C q β G T z D T 0 (payAt G T z)
  | step {P k x p} (hx : Live G P x)
      (least : ∀ y ∈ liveSet G P, priorityScore C G P x ≤ priorityScore C G P y)
      (eq : D x = P) (next : Run C q β G T z D (P.erase x) k p) :
      Run C q β G T z D P (k+1) (payAt G P x+p)

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)} {T P F : Finset (Fin n)}
  {z : Fin n} {D D' : Fin n → Finset (Fin n)}

theorem Run.change (s : Run C q β G T z D P k p) (eq : ∀ y ∈ P, D' y = D y) :
    Run C q β G T z D' P k p := by
  induction s with
  | stop hz lo en atZ => exact .stop hz lo en ((eq _ hz.mem).trans atZ)
  | step hx least atX _ ih =>
    exact .step hx least ((eq _ hx.mem).trans atX) (ih fun y hy => eq _ (mem_erase.mp hy).2)

theorem Run.last (s : Run C q β G T z D P k p) :
    T ⊆ P ∧ Live G T z ∧ q ≤ (liveSet G T).card ∧ β ≤ energy G T ∧ D z = T := by
  induction s with
  | stop hz lo en eq => exact ⟨Subset.rfl,hz,lo,en,eq⟩
  | step _ _ _ _ ih => exact ⟨ih.1.trans (erase_subset ..),ih.2⟩

theorem Run.pre (s : Run C q β G T z D P k p) {x : Fin n} (hx : x ∈ P \ T) :
    T ⊆ D x ∧ Live G (D x) x ∧
      ∀ y ∈ liveSet G (D x), priorityScore C G (D x) x ≤ priorityScore C G (D x) y := by
  induction s with
  | stop => simp at hx
  | @step P l y b hy least eq next ih =>
    by_cases h : x = y
    · rw [h,eq]
      exact ⟨next.last.1.trans (erase_subset ..),hy,least⟩
    exact ih (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,(mem_sdiff.mp hx).1⟩,(mem_sdiff.mp hx).2⟩)

theorem Run.chosen (s : Run C q β G T z D P k p) {x : Fin n}
    (hx : x ∈ P \ T.erase z) : T ⊆ D x ∧ Live G (D x) x := by
  by_cases h : x = z
  · rw [h,s.last.2.2.2.2]
    exact ⟨Subset.rfl,s.last.2.1⟩
  have sel := s.pre (x := x) (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
    fun i => (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨h,i⟩)⟩)
  exact ⟨sel.1,sel.2.1⟩

theorem Run.bill (s : Run C q β G T z D P k p) :
    (∑ y ∈ P \ T.erase z, (16 + 2*extraAt G (D y) y + 4*into (bare G) (D y) y)) = p := by
  induction s with
  | stop hz lo en eq =>
    rw [show T \ T.erase z = {z} by ext y; by_cases h : y = z <;> simp [h,hz.mem],
      sum_singleton,eq]
    unfold payAt extraAt
    omega
  | @step P l x b hx least eq next ih =>
    have h : x ∈ P \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T.erase z).erase x = P.erase x \ T.erase z by
      ext; simp; tauto, ih,eq]
    unfold payAt extraAt
    omega

theorem priority_mono {Q : Finset (Fin n)} (sub : Q ⊆ P) (C : ℕ) (G : SimpleGraph (Fin n))
    (y : Fin n) : priorityScore C G P y ≤ priorityScore C G Q y := by
  have := into_mono (bare G) sub y
  have := into_mono (markedGraph G) (liveSet_subset (G := G) sub) y
  unfold priorityScore extraAt
  omega

def levelAt (C : ℕ) (G : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n)) (x : Fin n) :=
  -priorityScore C G (D x) x

def frontSet (C : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (D : Fin n → Finset (Fin n)) (r : ℤ) :=
  (univ \ T).filter fun x => r ≤ levelAt C G D x

/-- The preterminal peaks decrease weakly. For each threshold above
the last maximum, the frontSet rows are exactly a prefix. -/
theorem Run.threshold (s : Run C q β G T z D P k p) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < priorityScore C G T y) :
    ∃ Q l b, Run C q β G T z D Q l b ∧ Q ⊆ P ∧
      P \ Q = (P \ T).filter (fun x => r ≤ levelAt C G D x) ∧
      ∀ y ∈ liveSet G Q, -r < priorityScore C G Q y := by
  induction s with
  | stop hz lo en eq => exact ⟨T,0,_,.stop hz lo en eq,Subset.rfl,by simp,low⟩
  | @step P l x b hx least eq next ih =>
    by_cases hit : r ≤ levelAt C G D x
    · obtain ⟨Q,i,v,suf,sub,mask,cut⟩ := ih
      refine ⟨Q,i,v,suf,sub.trans (erase_subset ..),?_,cut⟩
      ext y
      by_cases h : y = x
      · have nt : x ∉ T := fun t => (mem_erase.mp (next.last.1 t)).1 rfl
        have nq : x ∉ Q := fun t => (mem_erase.mp (sub t)).1 rfl
        simp [h,hx.mem,nt,nq,hit]
      simpa [h] using Finset.ext_iff.mp mask y
    · have quiet : ∀ y ∈ liveSet G P, -r < priorityScore C G P y := by
        intro y hy
        have := least y hy
        unfold levelAt at hit
        rw [eq] at hit
        omega
      refine ⟨P,l+1,_,.step hx least eq next,Subset.rfl,?_,quiet⟩
      rw [sdiff_self]
      symm
      apply filter_eq_empty_iff.mpr
      intro y hy
      have ⟨_,live,_⟩ := (Run.step hx least eq next).pre hy
      have sub : D y ⊆ P := by
        have sub' : ∀ {W a t}, Run C q β G T z D W a t → y ∈ W \ T → D y ⊆ W := by
          intro W a t path
          induction path with
          | stop => simp
          | @step W _ v _ _ _ e _ ih =>
            intro h
            by_cases h' : y = v
            · rw [h',e]
            exact (ih (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h',(mem_sdiff.mp h).1⟩,
              (mem_sdiff.mp h).2⟩)).trans (erase_subset ..)
        exact sub' (.step hx least eq next) hy
      have now := quiet y (liveSet_subset sub (mem_filter.mpr ⟨live.mem,live⟩))
      have := priority_mono sub C G y
      unfold levelAt
      omega


open private Erdos151.Adaptive.trace_floor from Trace19

theorem buildRun (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {i : ℕ} {p a : ℤ} (w : Walk G i P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k T z D u v, Run C q β G T z D P k u ∧
      Walk G (i+(k+1)) (T.erase z) (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) (T.erase z)) := by
  obtain ⟨x,mx,xs⟩ := exists_min_image _ (priorityScore C G P) (liveSet_nonempty_of_bad bad)
  have hx := (mem_filter.mp mx).2
  by_cases gx : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨lo,en⟩ := Erdos151.Adaptive.trace_floor h4 sz fl hx
    exact ⟨0,P,x,fun _ => P,_,_,.stop hx lo en rfl,w.step hx,gx⟩
  obtain ⟨k,T,z,D,u,v,path,tail,good⟩ := buildRun h4 sz fl (w.step hx) gx
  refine ⟨k+1,T,z,Function.update D x P,payAt G P x+u,creditAt G P x+v,
    .step hx xs (by simp) (path.change ?_),?_,good⟩
  · exact fun y hy => Function.update_of_ne (mem_erase.mp hy).1 _ _
  · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
    exact tail
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega

variable {a U : ℤ}

structure Record (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (k : ℕ) (p a U : ℤ) : Prop where
  walk : Walk G (k+1) F p a
  good : GraphColourable (restrict (markedGraph G) F)
  bill : (∑ x ∈ univ \ F, inactiveAt G x) = U

theorem Record.pool (l : Record C q β G F k p a U) : Pool G F k U := by
  refine ⟨by rw [root_live]; exact walk_erased_sub l.walk,?_,l.bill.le⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have := (accounting l.walk).1
  omega

theorem Record.width (l : Record C q β G F k p a U) :
    graphWidth G - residual G F = p + 2*a := by
  have h := (accounting l.walk).2.2.2
  rw [residual_root_eq_graphWidth] at h
  omega

#print axioms buildRun
#print axioms Run.bill
#print axioms Run.threshold

end
end Erdos151.Cap21.Priority
