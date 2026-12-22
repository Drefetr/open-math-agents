import order67_lean.master.BusyConflict35
import order67_lean.pathrank.Eleven

/-! Split a zero's link at the single users that block it.
The two other zeros and the twelve-set already contribute three
edges among the remaining positions. -/
namespace Erdos151.Order67.Master.Busy35
open Reduction Exterior41 LowerPrices PathRank
open LowerPrices.Pure (zeros)
open scoped Classical
open private zero_pair card_pair from order67_lean.master.PureTwelve
open private Eleven.split from order67_lean.pathrank.Eleven
variable {G : Host} {x a b c i j : V} {S R : Set67}

def others (b c : V) : Set67 := fun y => y = b ∨ y = c

theorem first_hit (m : S j) (e : G.adj i j) : 1 ≤ into G S i := by
  rw [← count_singleton j]
  exact count_mono fun _ h => h.symm ▸ ⟨m,e⟩

private theorem per_row (hits : ∀ i, S i → ∃ j, R j ∧ G.adj i j) :
    (count S : Int) ≤ mass G S R := by
  rw [← indicator]
  apply Exterior41.total_le
  intro i
  by_cases si : S i
  · obtain ⟨j,r,e⟩ := hits i si
    have := first_hit r e
    simp [keep,si,this]
  simp [keep,si]

theorem contacts {v w : V} (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hv : zeros G x v) (tr : Reduction.Tri G a v w) :
    ∃ i, anchors G x a i ∧ G.adj v i := by
  have ne : a ≠ v := fun h => G.loopless _ (h ▸ tr.1)
  obtain ⟨_,i,ix,ia,iv⟩ := zero_pair cap d ha hv ne
    (fun q => q.2 ⟨w,tr.2.2,G.symm tr.2.1⟩)
  exact ⟨i,⟨ix,G.symm ia⟩,G.symm iv⟩

private theorem core (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) (pos : ∀ i, others b c i → R i)
    (inc : ∀ i, anchors G x a i → R i) :
    3 ≤ edges (cut G R) := by
  let B := others b c
  let N := fun y => R y ∧ ¬ B y
  have no : ∀ i, anchors G x a i → N i := by
    rintro i h
    refine ⟨inc i h,?_⟩
    rintro (rfl|rfl)
    · exact hb.2.1 h.1.1
    exact hc.2.1 h.1.1
  have bb : (count B:Int) ≤ mass G B B := per_row (by
    rintro y (rfl|rfl)
    · exact ⟨c,.inr rfl,tri.2.1⟩
    exact ⟨b,.inl rfl,G.symm tri.2.1⟩)
  have bn : (count B:Int) ≤ mass G B N := per_row (by
    rintro y (rfl|rfl)
    · obtain ⟨i,h,e⟩ := contacts cap d ha hb tri
      exact ⟨i,no i h,e⟩
    obtain ⟨i,h,e⟩ := contacts cap d ha hc
      (w := b) ⟨G.symm tri.2.2,G.symm tri.2.1,G.symm tri.1⟩
    exact ⟨i,no i h,e⟩)
  have n : 2 ≤ count B := card_pair b c (fun h => G.loopless _ (h ▸ tri.2.1))
  obtain ⟨_,eq⟩ := Eleven.split (A := B) (B := N) G pos (fun _ h => h.1)
    (fun _ h t => t.2 h) (fun i h => (Classical.em (B i)).imp_right (fun t => ⟨h,t⟩))
  have nn : 0 ≤ edges (cut G N) := Int.natCast_nonneg _
  rw [mass_eq] at bb
  omega

private theorem actual_link (G : Host) (a : V) :
    linkEdges (marked G) a = edges (cut G (G.adj a)) := by
  have eq : cut (marked G) ((marked G).adj a) = cut G (G.adj a) := by
    refine Graph.ext (fun _ _ h => ⟨h.1.1,h.2.1.1,h.2.2.1⟩) ?_
    rintro i j ⟨e,ai,aj⟩
    exact ⟨⟨e,a,ai,aj⟩,⟨ai,j,G.symm aj,G.symm e⟩,⟨aj,i,G.symm ai,e⟩⟩
  rw [linkEdges,eq]

theorem link_count (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    3 + mass G (users G x a) (anchors G x a) + mass G (users G x a) (others b c) ≤
      linkEdges (marked G) a := by
  let U := users G x a
  let A := anchors G x a
  let B := others b c
  let N := fun i => G.adj a i ∧ ¬ U i
  have an : ∀ i, A i → N i := fun _ h => ⟨h.2,fun u => (user_off u).2.1 h.1.1⟩
  have bn : ∀ i, B i → N i := by
    rintro i (rfl|rfl)
    · exact ⟨tri.1,fun u => (user_off u).2.2 hb⟩
    exact ⟨G.symm tri.2.2,fun u => (user_off u).2.2 hc⟩
  have dis : ∀ i, A i → ¬ B i := by
    rintro i h (rfl|rfl)
    · exact hb.2.1 h.1.1
    exact hc.2.1 h.1.1
  have pay : mass G U A + mass G U B ≤ mass G U N := by
    unfold mass
    rw [← total_add]
    apply Exterior41.total_le
    intro i
    have le : into G A i + into G B i ≤ into G N i :=
      count_disjoint_le (fun j h => ⟨an j h.1,h.2⟩) (fun j h => ⟨bn j h.1,h.2⟩)
        (fun j h k => dis j h.1 k.1)
    by_cases u : U i
    · simp only [keep,if_pos u]; omega
    simp [keep,u]
  have base := core cap d ha hb hc tri bn an
  obtain ⟨_,eq⟩ := Eleven.split (P := G.adj a) (A := U) (B := N) G
    (fun _ h => h.1.1) (fun _ h => h.1) (fun _ h t => t.2 h)
    (fun i h => (Classical.em (U i)).imp_right (fun t => ⟨h,t⟩))
  have nn : 0 ≤ edges (cut G U) := Int.natCast_nonneg _
  rw [actual_link,eq]
  change 3 + mass G U A + mass G U B ≤ _
  omega

end Erdos151.Order67.Master.Busy35
