import LoadLedger

/-! Record the actual remaining set at the time of each deletion.
T is the set just before the terminal deletion z. D is unconstrained
off the chosen vertices, which lets us extend the labels backwards. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

inductive Series {n : ℕ} (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (z : Fin n) (D : Fin n → Finset (Fin n)) :
    Finset (Fin n) → ℕ → ℤ → Prop where
  | stop (hz : Live G T z) (lo : q ≤ (liveSet G T).card) (en : β ≤ energy G T)
      (eq : D z = T) : Series C q β G T z D T 0 (payAt G T z)
  | step {P k x p} (hx : Live G P x)
      (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)
      (eq : D x = P) (next : Series C q β G T z D (P.erase x) k p) :
      Series C q β G T z D P (k+1) (payAt G P x+p)

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)} {T P F : Finset (Fin n)}
  {z : Fin n} {D D' : Fin n → Finset (Fin n)}

theorem Series.change (s : Series C q β G T z D P k p) (eq : ∀ y ∈ P, D' y = D y) :
    Series C q β G T z D' P k p := by
  induction s with
  | stop hz lo en atZ => exact .stop hz lo en ((eq _ hz.mem).trans atZ)
  | step hx least atX _ ih =>
    exact .step hx least ((eq _ hx.mem).trans atX) (ih fun y hy => eq _ (mem_erase.mp hy).2)

theorem Route.record (r : Route C q β G F P k p) :
    ∃ T z D, F = T.erase z ∧ Series C q β G T z D P k p := by
  induction r with
  | @stop P x hx lo en _ => exact ⟨P,x,fun _ => P,rfl,.stop hx lo en rfl⟩
  | @step F P k x p hx least _ ih =>
    obtain ⟨T,z,D,eq,s⟩ := ih
    refine ⟨T,z,Function.update D x P,eq,.step hx least (by simp) (s.change ?_)⟩
    exact fun y hy => Function.update_of_ne (mem_erase.mp hy).1 _ _

theorem Series.last (s : Series C q β G T z D P k p) :
    T ⊆ P ∧ Live G T z ∧ q ≤ (liveSet G T).card ∧ β ≤ energy G T ∧ D z = T := by
  induction s with
  | stop hz lo en eq => exact ⟨Subset.rfl,hz,lo,en,eq⟩
  | step _ _ _ _ ih => exact ⟨ih.1.trans (erase_subset ..),ih.2⟩

theorem Series.pre (s : Series C q β G T z D P k p) {x : Fin n} (hx : x ∈ P \ T) :
    T ⊆ D x ∧ Live G (D x) x ∧
      ∀ y ∈ liveSet G (D x), adaptiveScore C G (D x) x ≤ adaptiveScore C G (D x) y := by
  induction s with
  | stop => simp at hx
  | @step P l y b hy least eq next ih =>
    by_cases h : x = y
    · rw [h,eq]
      exact ⟨next.last.1.trans (erase_subset ..),hy,least⟩
    exact ih (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,(mem_sdiff.mp hx).1⟩,(mem_sdiff.mp hx).2⟩)

theorem Series.chosen (s : Series C q β G T z D P k p) {x : Fin n}
    (hx : x ∈ P \ T.erase z) : T ⊆ D x ∧ Live G (D x) x := by
  by_cases h : x = z
  · rw [h,s.last.2.2.2.2]
    exact ⟨Subset.rfl,s.last.2.1⟩
  have sel := s.pre (x := x) (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
    fun i => (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨h,i⟩)⟩)
  exact ⟨sel.1,sel.2.1⟩

theorem Series.bill (s : Series C q β G T z D P k p) :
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

theorem score_mono {Q : Finset (Fin n)} (sub : Q ⊆ P) (C : ℕ) (G : SimpleGraph (Fin n))
    (y : Fin n) : adaptiveScore C G P y ≤ adaptiveScore C G Q y := by
  have := into_mono (bare G) sub y
  have := into_mono (markedGraph G) (liveSet_subset (G := G) sub) y
  unfold adaptiveScore gapAt shortfall deficit extraAt
  omega

def peakAt (C : ℕ) (G : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n)) (x : Fin n) :=
  -adaptiveScore C G (D x) x

def early (C : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (D : Fin n → Finset (Fin n)) (r : ℤ) :=
  (univ \ T).filter fun x => r ≤ peakAt C G D x

/-- The preterminal peaks decrease weakly. For each threshold above
the last maximum, the early rows are exactly a prefix. -/
theorem Series.threshold (s : Series C q β G T z D P k p) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < adaptiveScore C G T y) :
    ∃ Q l b, Series C q β G T z D Q l b ∧ Q ⊆ P ∧
      P \ Q = (P \ T).filter (fun x => r ≤ peakAt C G D x) ∧
      ∀ y ∈ liveSet G Q, -r < adaptiveScore C G Q y := by
  induction s with
  | stop hz lo en eq => exact ⟨T,0,_,.stop hz lo en eq,Subset.rfl,by simp,low⟩
  | @step P l x b hx least eq next ih =>
    by_cases hit : r ≤ peakAt C G D x
    · obtain ⟨Q,i,v,suf,sub,mask,cut⟩ := ih
      refine ⟨Q,i,v,suf,sub.trans (erase_subset ..),?_,cut⟩
      ext y
      by_cases h : y = x
      · have nt : x ∉ T := fun t => (mem_erase.mp (next.last.1 t)).1 rfl
        have nq : x ∉ Q := fun t => (mem_erase.mp (sub t)).1 rfl
        simp [h,hx.mem,nt,nq,hit]
      simpa [h] using Finset.ext_iff.mp mask y
    · have quiet : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y := by
        intro y hy
        have := least y hy
        unfold peakAt at hit
        rw [eq] at hit
        omega
      refine ⟨P,l+1,_,.step hx least eq next,Subset.rfl,?_,quiet⟩
      rw [sdiff_self]
      symm
      apply filter_eq_empty_iff.mpr
      intro y hy
      have ⟨_,live,_⟩ := (Series.step hx least eq next).pre hy
      have sub : D y ⊆ P := by
        have sub' : ∀ {W a t}, Series C q β G T z D W a t → y ∈ W \ T → D y ⊆ W := by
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
      have := score_mono sub C G y
      unfold peakAt
      omega

#print axioms Route.record
#print axioms Series.chosen
#print axioms Series.bill
#print axioms Series.threshold
end
end Erdos151.Adaptive
