import order67_lean.master.ContactFloor
import order67_lean.master.StarRemainder20
import order67_lean.master.Lower

/-! A contact count for a degree-thirteen root of a short witness.
Every exterior vertex consumes two places at the link, except for one
possible singleton per anchor. Singleton uniqueness uses the common
anchor to mark the edge between two would-be replacements. -/
namespace Erdos151.Order67.Master.Thirteen
open Reduction Exterior41 PathRank SmallStar
open scoped Classical
variable {G Q : Host} {v x z y : V}

private def single (G : Host) (v x y : V) : Prop :=
  ¬ G.adj v x ∧ G.adj v y ∧ G.adj x y ∧
    ∀ w, G.adj v w → G.adj x w → w = y

private theorem unique (f : Facts G) (d : degree G v = 13)
    (a : single G v x y) (b : single G v z y) : x = z := by
  apply Classical.byContradiction
  intro ne
  let S := fun t => G.adj v t ∧ t ≠ y
  have s : Reduction.Safe G S := ⟨fun i p j q l r => f.free v i j l p.1 q.1 r.1,
    fun _ p _ q e => e.2 ⟨v,p.1,q.1⟩⟩
  have u : fits G S x :=
    ⟨fun _ h e => h.2 (a.2.2.2 _ h.1 e.1), fun _ h _ _ e => h.2 (a.2.2.2 _ h.1 e.1)⟩
  have away (t) (h : S t) (e : G.adj z t) : False := h.2 (b.2.2.2 t h.1 e)
  have fit : fits G (fun t => t = x ∨ S t) z := by
    constructor
    · rintro t (rfl|ht) h
      · exact h.2 ⟨y,G.symm b.2.2.1,G.symm a.2.2.1⟩
      exact away _ ht h.1
    rintro p (rfl|hp) q (rfl|hq) h
    · exact G.loopless _ h.2.1
    · exact away _ hq (G.symm h.2.2)
    · exact away _ hp h.1
    exact away _ hp h.1
  have lim := f.cap _ (safe_fit (safe_fit s u) fit)
  have one := add_one (A := S) (x := x) (fun h => a.1 h.1)
  have two := add_one (A := fun t => t = x ∨ S t) (x := z)
    (fun h => h.elim (Ne.symm ne) (fun q => b.1 q.1))
  have size : degree G v ≤ count S + count (fun t => t = y) := by
    apply count_cover_le
    intro t ht
    by_cases e : t = y
    · exact .inr e
    exact .inl ⟨ht,e⟩
  rw [count_singleton] at size
  have : count S + 2 ≤ 13 := Nat.le_trans (Nat.succ_le_succ one) (Nat.le_trans two lim)
  omega

private theorem column (f : Facts G) (d : degree G v = 13) (y : V) :
    total (fun x => keep (single G v x y) 1) ≤ keep (G.adj v y) 1 := by
  rw [indicator]
  by_cases some : ∃ x, single G v x y
  · obtain ⟨x,s⟩ := some
    have one : count (fun x => single G v x y) ≤ 1 := by
      rw [← count_singleton x]
      apply count_mono
      exact fun _ t => unique f d t s
    rw [keep,if_pos s.2.1]
    exact Int.ofNat_le.mpr one
  rw [count_empty (fun i h => some ⟨i,h⟩)]
  unfold keep
  split <;> omega

private theorem row (f : Facts G) (d : degree G v = 13) (x : V) (e : ¬ G.adj v x) :
    2 ≤ into G (G.adj v) x + count (single G v x) := by
  have hits : ∃ y, G.adj v y ∧ G.adj x y := by
    apply Classical.byContradiction
    intro no
    have fit : fits G (G.adj v) x :=
      ⟨fun y h g => no ⟨y,h,g.1⟩,fun y h _ _ g => no ⟨y,h,g.1⟩⟩
    have : degree G v < 13 :=
      Nat.lt_of_lt_of_le (add_one e) (f.cap _ (safe_fit (safe_neighbourhood f.free v) fit))
    omega
  obtain ⟨y,vy,xy⟩ := hits
  by_cases two : 2 ≤ into G (G.adj v) x
  · omega
  have s : single G v x y := ⟨e,vy,xy,fun w vw xw =>
    Exterior41.one (A := fun i => G.adj v i ∧ G.adj x i)
      (by omega : into G (G.adj v) x ≤ 1) ⟨vw,xw⟩ ⟨vy,xy⟩⟩
  have a : count (fun i => i = y) ≤ into G (G.adj v) x :=
    count_mono (fun _ h => h.symm ▸ (show G.adj v y ∧ G.adj x y from ⟨vy,xy⟩))
  have b : count (fun i => i = y) ≤ count (single G v x) :=
    count_mono (fun _ h => h.symm ▸ s)
  rw [count_singleton] at a b
  omega

theorem exterior_limit (f : Facts G) (w : Witness G Q) (d : degree Q v = 13) :
    neighbours Q (fun i => degree Q i) v ≤ 48 + 2*(order Q : Int) := by
  have sub := w.1.trans (marked_sub G)
  have dg : degree G v = 13 := by
    have := degree_mono sub v
    have := degree_le f.free f.cap v
    omega
  have same : Q.adj v = G.adj v := by
    funext i
    refine propext ⟨fun e => sub e,fun e => ?_⟩
    exact Classical.byContradiction fun off => by
      have : degree Q v < degree G v := count_lt (fun _ h => sub h) e off
      omega
  let T := diff (fun _ => True) (support Q)
  have size : order Q + count T = 67 := by
    exact (part_count (R := fun _ => True) (S := support Q) (fun _ _ => trivial)).trans (count_all 67)
  have rows : (count T : Int)*2 ≤ mass G T (G.adj v) +
      total (fun x => total (fun y => keep (single G v x y) 1)) := by
    rw [← total_keep,mass,← total_add]
    apply total_le
    intro i
    rw [indicator]
    by_cases hi : T i
    · have h := row f dg i (fun e => hi.2 ⟨v,Q.symm (same.symm ▸ e)⟩)
      simp only [keep,if_pos hi]
      omega
    simp only [keep,if_neg hi]
    omega
  rw [transpose,mass_symm,← same] at rows
  have cols := total_le (column f dg)
  rw [indicator] at cols
  have bound : mass G (Q.adj v) T + neighbours Q (fun i => degree Q i) v ≤
      (count (Q.adj v) : Int)*13 := by
    rw [← total_keep,mass,neighbours,← total_add]
    apply total_le
    intro i
    have t : into G T i + degree Q i ≤ degree G i :=
      count_disjoint_le (fun _ h => h.2) (fun _ h => sub h)
        (fun _ h e => h.1.2 ⟨_,Q.symm e⟩)
    have := degree_le f.free f.cap i
    by_cases e : Q.adj v i <;> simp only [keep,e,if_true,if_false] <;> omega
  change count (G.adj v) = 13 at dg
  change count (Q.adj v) = 13 at d
  omega

end Erdos151.Order67.Master.Thirteen
