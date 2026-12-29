import CubeConnect
import CubeDiameterUnion

/-!
The Hamming diameter bound with equality cases for arbitrary finite ground
sets. Down-compressions reduce the bound to the pairwise union estimate.
Reversal at equality uses connectivity of the disjointness graph on the
boundary of a punctured ball.
-/

namespace Price58
open Finset
open scoped symmDiff

variable {α : Type*} [DecidableEq α] {a : α}
variable {s x y c : Finset α} {F : Finset (Finset α)} {k : ℕ}

private lemma add_bit (hx : a ∉ x) (hy : a ∉ y) :
    dist (insert a x) y = dist x y + 1 := by
  have e : insert a x ∆ y = insert a (x ∆ y) := by
    rw [Finset.symmDiff_def, Finset.symmDiff_def, insert_sdiff_of_notMem _ hy,
      sdiff_insert_of_notMem hy, insert_union]
  rw [dist, dist, e, card_insert_of_notMem]
  simp [mem_symmDiff, hx, hy]

private lemma both_bits (hx : a ∉ x) (hy : a ∉ y) :
    dist (insert a x) (insert a y) = dist x y := by
  simp only [dist, Finset.symmDiff_def, insert_sdiff_insert, sdiff_insert_of_notMem hx,
    sdiff_insert_of_notMem hy]

private lemma down_distance (hd : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2*k)
    (hx : x ∈ Down.compression a F) (hy : y ∈ Down.compression a F) :
    dist x y ≤ 2*k := by
  have mixed {u v : Finset α} (h1 : u ∉ F) (h2 : insert a u ∈ F)
      (h3 : v ∈ F) (h4 : v.erase a ∈ F) : dist u v ≤ 2*k := by
    have nu : a ∉ u := fun hu => h1 ((insert_eq_of_mem hu) ▸ h2)
    by_cases av : a ∈ v
    · have d := hd _ h2 _ h4
      rw [add_bit nu (notMem_erase _ _)] at d
      conv_lhs => rw [← insert_erase av, dist_comm, add_bit (notMem_erase _ _) nu, dist_comm]
      exact d
    have d := hd _ h2 _ h3
    rw [add_bit nu av] at d
    omega
  rcases Down.mem_compression.mp hx with ⟨hx, x'⟩ | ⟨hx, x'⟩ <;>
    rcases Down.mem_compression.mp hy with ⟨hy, y'⟩ | ⟨hy, y'⟩
  · exact hd _ hx _ hy
  · rw [dist_comm]
    exact mixed hy y' hx x'
  · exact mixed hx x' hy y'
  have d := hd _ x' _ y'
  rwa [both_bits (insert_ne_self.mp (ne_of_mem_of_not_mem x' hx))
    (insert_ne_self.mp (ne_of_mem_of_not_mem y' hy))] at d

private lemma down_keep {b : α} (hab : b ≠ a)
    (h : ∀ t ∈ F, t.erase b ∈ F) (hx : x ∈ Down.compression a F) :
    (x.erase b) ∈ Down.compression a F := by
  rcases Down.mem_compression.mp hx with ⟨hx, x'⟩ | ⟨hx, x'⟩
  · apply Down.mem_compression.mpr
    refine .inl ⟨h _ hx, ?_⟩
    have e : (x.erase b).erase a = (x.erase a).erase b := by ext; simp; tauto
    rw [e]
    exact h _ x'
  have e := h _ x'
  rw [erase_insert_of_ne hab.symm] at e
  have na := insert_ne_self.mp (ne_of_mem_of_not_mem x' hx)
  have d := Down.erase_mem_compression (a := a) e
  rwa [erase_insert (fun hin => na (mem_of_mem_erase hin))] at d

private lemma flip_back (x c : Finset α) : x ∆ c ∆ c = x := by
  ext
  simp only [mem_symmDiff]
  tauto

private lemma flip_weight (x c : Finset α) : dist (x ∆ c) c = x.card := by
  rw [dist, flip_back]

private lemma flip_mem (hx : x ⊆ s) (hc : c ⊆ s) (hk : x.card = k) :
    x ∆ c ∈ ball s k c :=
  mem_ball.mpr ⟨symmDiff_subset_union.trans (union_subset hx hc), by rw [flip_weight, hk]⟩

private lemma center_off (ha : a ∈ s) (hn : 2*k+2 ≤ s.card) (hc : c ⊆ s)
    (he : Down.compression a F = ball s k c) : a ∉ c := by
  intro ac
  obtain ⟨v, hv, cv⟩ := exists_subset_card_eq
    (show k ≤ (s.erase a).card by have := card_erase_add_one ha; omega)
  have off : a ∉ v := notMem_mono hv (notMem_erase _ _)
  have on : a ∈ v ∆ c := mem_symmDiff.mpr (.inr ⟨ac, off⟩)
  have m := flip_mem (hv.trans (erase_subset _ _)) hc cv
  rw [← he] at m
  have d := Down.erase_mem_compression_of_mem_compression m
  rw [he] at d
  have ub := (mem_ball.mp d).2
  have w := flip_weight v c
  have dd : dist ((v ∆ c).erase a) c = dist (v ∆ c) c + 1 := by
    have both := both_bits (notMem_erase a (v ∆ c)) (notMem_erase a c)
    rw [insert_erase on, insert_erase ac] at both
    have step := add_bit (notMem_erase a c) (notMem_erase a (v ∆ c))
    rw [insert_erase ac, dist_comm, dist_comm (c.erase a)] at step
    rwa [both]
  omega

/-- Every size-k boundary fibre must choose the same bit. -/
private lemma boundary (ha : a ∈ s) (hn : 2*k+2 ≤ s.card) (hc : c ⊆ s)
    (ac : a ∉ c) (hd : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2*k)
    (he : Down.compression a F = ball s k c) :
    ∀ x ⊆ s.erase a, x.card = k → ∀ y ⊆ s.erase a, y.card = k →
      x ∆ c ∈ F → y ∆ c ∈ F := by
  have n : 2*k + 1 ≤ (s.erase a).card := by have := card_erase_add_one ha; omega
  apply disjoint_constant (P := fun t => t ∆ c ∈ F) n
  intro u hu cu v hv cv d eu
  change u ∆ c ∈ F at eu
  by_contra ev
  have m := flip_mem (hv.trans (erase_subset _ _)) hc cv
  rw [← he] at m
  rcases Down.mem_compression.mp m with m | m
  · exact ev m.1
  have out (t : Finset α) (ht : t ⊆ s.erase a) : a ∉ t ∆ c := by
    have nt := notMem_mono ht (notMem_erase _ _)
    simp [mem_symmDiff, nt, ac]
  have b := hd _ m.2 _ eu
  rw [add_bit (out v hv) (out u hu), dist_translate, dist, Finset.symmDiff_eq_union d.symm,
    card_union_of_disjoint d.symm] at b
  omega

private lemma undo_down (ha : a ∈ s) (hn : 2*k+2 ≤ s.card) (hc : c ⊆ s)
    (hs : ∀ x ∈ F, x ⊆ s) (hd : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2*k)
    (he : Down.compression a F = ball s k c) :
    ∃ z ⊆ s, F = ball s k z := by
  have ac := center_off ha hn hc he
  have size (z : Finset α) (hz : z ⊆ s) : (ball s k z).card = F.card := by
    rw [card_ball hz, ← card_ball hc, ← he, Down.card_compression]
  have edge (x : Finset α) (hx : x ∈ F) : dist (x.erase a) c ≤ k := by
    have h := Down.erase_mem_compression (a := a) hx
    rw [he] at h
    exact (mem_ball.mp h).2
  have label (x : Finset α) (hx : x ∈ F) : x.erase a ∆ c ⊆ s.erase a := by
    apply symmDiff_subset_union.trans
    refine union_subset ?_ ?_
    · intro i hi
      obtain ⟨ne, m⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨ne, hs _ hx m⟩
    · exact fun i hi => mem_erase.mpr ⟨fun e => ac (e ▸ hi), hc hi⟩
  by_cases low : ∃ t ⊆ s.erase a, t.card = k ∧ t ∆ c ∈ F
  · obtain ⟨t, ht, ct, et⟩ := low
    refine ⟨c, hc, eq_of_subset_of_card_le ?_ (size c hc).le⟩
    intro x hx
    by_cases eq : dist (x.erase a) c = k
    · have b := boundary ha hn hc ac hd he _ ht ct _ (label x hx) eq et
      rw [flip_back] at b
      rw [← he]
      exact Down.mem_compression.mpr (.inl ⟨hx, b⟩)
    refine mem_ball.mpr ⟨hs _ hx, ?_⟩
    have d := edge x hx
    by_cases ax : a ∈ x
    · rw [← insert_erase ax, add_bit (notMem_erase _ _) ac]
      omega
    rwa [erase_eq_of_notMem ax] at d
  have z := insert_subset ha hc
  refine ⟨insert a c, z, eq_of_subset_of_card_le ?_ (size _ z).le⟩
  intro x hx
  refine mem_ball.mpr ⟨hs _ hx, ?_⟩
  have d := edge x hx
  by_cases ax : a ∈ x
  · rw [← insert_erase ax, both_bits (notMem_erase _ _) ac]
    exact d
  have ne : dist (x.erase a) c ≠ k := by
    intro eq
    refine low ⟨_, label x hx, eq, ?_⟩
    rwa [flip_back, erase_eq_of_notMem ax]
  rw [erase_eq_of_notMem ax] at d ne
  rw [dist_comm, add_bit ac ax, dist_comm]
  omega

private lemma all_down (t : Finset α) (ht : t ⊆ s)
    (hs : ∀ x ∈ F, x ⊆ s) (hd : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2*k) :
    ∃ G : Finset (Finset α), G.card = F.card ∧ (∀ x ∈ G, x ⊆ s) ∧
      (∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 2*k) ∧ (∀ a ∈ t, ∀ x ∈ G, x.erase a ∈ G) ∧
      (2*k+2 ≤ s.card → ∀ c ⊆ s, G = ball s k c → ∃ z ⊆ s, F = ball s k z) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨F, rfl, hs, hd, by simp, fun _ c hc eq => ⟨c, hc, eq⟩⟩
  | @insert a t ha ih =>
    obtain ⟨af, ts⟩ := insert_subset_iff.mp ht
    obtain ⟨G, size, sub, diam, down, inv⟩ := ih ts
    refine ⟨Down.compression a G, (Down.card_compression _ _).trans size, ?_,
      fun _ hx _ hy => down_distance diam hx hy, ?_, ?_⟩
    · intro x hx
      rcases Down.mem_compression.mp hx with h | h
      · exact sub _ h.1
      exact (subset_insert _ _).trans (sub _ h.2)
    · intro b hb x hx
      rcases mem_insert.mp hb with rfl | hb
      · exact Down.erase_mem_compression_of_mem_compression hx
      exact down_keep (ne_of_mem_of_not_mem hb ha) (down _ hb) hx
    · intro n c hc he
      obtain ⟨z, hz, ez⟩ := undo_down af n hc sub diam he
      exact inv n z hz ez

/-- Diameter at most 2k on a d-cube permits at most a radius-k ball, when
d ≥ 2k+1. If d ≥ 2k+2, every family attaining this size is itself a ball. -/
theorem cube_diameter (hn : 2*k+1 ≤ s.card)
    (hs : ∀ x ∈ F, x ⊆ s) (hd : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 2*k) :
    F.card ≤ (ball s k ∅).card ∧
      (2*k+2 ≤ s.card → F.card = (ball s k ∅).card → ∃ c ⊆ s, F = ball s k c) := by
  obtain ⟨G, size, sub, diam, down, inv⟩ := all_down s (Subset.refl s) hs hd
  have hu : ∀ x ∈ G, ∀ y ∈ G, (x ∪ y).card ≤ 2*k := by
    intro x hx y hy
    have small : y \ x ∈ G := by
      have xs := sub x hx
      clear hx
      induction x using Finset.induction_on with
      | empty => simpa using hy
      | @insert a x _ ih =>
        obtain ⟨as', xs'⟩ := insert_subset_iff.mp xs
        rw [Finset.sdiff_insert]
        exact down a as' _ (ih xs')
    have d := diam _ hx _ small
    rw [dist, Finset.symmDiff_eq_union (by
      exact disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1),
      union_sdiff_self_eq_union] at d
    exact d
  obtain ⟨le, eq⟩ := cube_union hn sub hu
  refine ⟨size ▸ le, ?_⟩
  intro n e
  exact inv n ∅ (empty_subset _) (eq n (size.trans e))

end Price58
