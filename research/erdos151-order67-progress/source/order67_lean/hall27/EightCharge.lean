import order67_lean.hall27.EightDensity
import order67_lean.hall27.SharedMask

/-! At eight anchors a triple with disjoint masks would leave a
small induced subgraph on positions missed by all its members. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

structure EightData (F : Host) (W T : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 5
  combined : SmallAlpha F (fun i => W i ∨ T i) 6
  sep : ∀ i, T i → ¬ W i
  ind : Independent F T
  n : count T = 3
  no : ¬ ∃ y, W y ∧ 2 ≤ into F T y
  z : count W = 17

namespace EightData
variable {F : Host} {W T : Set67} (h : EightData F W T) {t y : V}
include h

theorem ht (C U : Set67) (sub : ∀ b, C b → T b) (inside : ∀ i, U i → W i)
    (ind : Independent F U) (miss : ∀ b i, C b → U i → ¬ F.adj b i) :
    count C + count U ≤ 6 :=
  Eight.union_cap h.combined (fun _ a => .inr (sub _ a)) (fun _ a => .inl (inside _ a))
    (fun i c u => h.sep i (sub i c) (inside i u))
    (fun i j a b => h.ind i j (sub i a) (sub j b)) ind miss

theorem mask_size (tt : T t) : count (L F W t) ≤ 4 := by
  let J := fun i => T i ∧ i ≠ t
  have cov := count_cover_le (S := J) (T := fun i => i = t) (U := T)
    (fun i a => (Classical.em (i = t)).symm.imp_left (fun ne => ⟨a,ne⟩))
  rw [count_singleton,h.n] at cov
  have p := h.ht J (L F W t) (fun _ a => a.1) (fun _ a => a.1)
    (fun i j a b e => h.tf t i j ⟨a.2,e,F.symm b.2⟩)
    (fun b y u v e => u.2 (one (A := L F T y)
      (show into F T y ≤ 1 from Nat.le_of_not_lt fun m => h.no ⟨y,v.1,m⟩)
      ⟨u.1,F.symm e⟩ ⟨tt,F.symm v.2⟩))
  omega

theorem missed_small : SmallAlpha F (missed F W T) 3 := by
  intro U sub ind
  have k := h.ht T U (fun _ a => a) (fun i a => (sub i a).1)
    ind (fun i j a b => (sub j b).2 i a)
  rw [h.n] at k
  omega

theorem missed_size : 5 ≤ count (missed F W T) ∧ count (missed F W T) ≤ 8 := by
  have lo : (count W : Int) ≤ (count (missed F W T) : Int) + mass F W T := by
    unfold mass
    rw [← indicator,← indicator,← total_add]
    apply total_le
    intro i
    by_cases wi : W i
    · by_cases m : missed F W T i
      · simp [keep,wi,m]; omega
      · have pos : 0 < into F T i := by
          apply Classical.byContradiction
          intro no
          apply m
          refine ⟨wi,fun t tt e => ?_⟩
          have p : count (fun z => z = t) ≤ into F T i :=
            count_mono (fun _ eq => eq.symm ▸ And.intro tt (F.symm e))
          rw [count_singleton] at p
          omega
        simp only [keep,if_pos wi,if_neg m]
        omega
    · simp [keep,wi,missed]
  have up : mass F W T ≤ (count T : Int)*4 := by
    rw [mass_symm,← total_keep]
    apply total_le
    intro t
    by_cases tt : T t
    · simp only [keep,if_pos tt]
      exact Int.ofNat_le.mpr (h.mask_size tt)
    · simp [keep,tt]
  rw [h.n] at up
  have := h.z
  exact ⟨by omega,alpha_three h.tf _ h.missed_small⟩

theorem mask_lower (tt : T t) :
    2 ≤ count (L F W t) ∧
      (count (L F W t) = 2 → ∀ j, T j → j ≠ t → count (L F W j) = 4) := by
  let H := fun i => W i ∨ T i
  have size : 20 ≤ count H := by
    have add := count_disjoint_le (S := W) (T := T) (U := H) (fun _ a => .inl a)
      (fun _ a => .inr a) (fun i w b => h.sep i b w)
    rw [h.z,h.n] at add
    exact add
  have same (i) (ti : T i) : into F H i ≤ count (L F W i) :=
    count_mono (fun _ e => ⟨e.1.resolve_right (fun tj => h.ind _ _ ti tj e.2),e.2⟩)
  have a := rem_small (r := 5) (W := H) (.inr tt) h.combined
  have bound := alpha_five h.tf _ a
  have cnt := rem_count (F := F) (W := H) (.inr tt)
  have le := same t tt
  refine ⟨by omega,?_⟩
  intro two j tj ne
  have low := Eight.degree17 h.tf a (by omega)
    (show remSet F H t j from ⟨.inr tj,ne,h.ind t j tt tj⟩)
  have incl : into F (remSet F H t) j ≤ into F H j :=
    count_mono (fun _ e => ⟨e.1.1,e.2⟩)
  have upper := h.mask_size tj
  have := same j tj
  omega

theorem mask_alpha (tt : T t) :
    SmallAlpha F (fun i => missed F W T i ∨ L F W t i) 4 := by
  intro U sub ind
  let J := fun i => T i ∧ i ≠ t
  have cov := count_cover_le (S := J) (T := fun i => i = t) (U := T)
    (fun i a => (Classical.em (i = t)).symm.imp_left (fun ne => ⟨a,ne⟩))
  rw [count_singleton,h.n] at cov
  have p := h.ht J U (fun _ a => a.1)
    (fun i a => (sub i a).elim (fun b => b.1) (fun b => b.1)) ind (by
      intro b j u v e
      rcases sub j v with m|l
      · exact m.2 b u.1 e
      · exact u.2 (one (A := L F T j)
          (show into F T j ≤ 1 from Nat.le_of_not_lt fun k => h.no ⟨j,l.1,k⟩)
          ⟨u.1,F.symm e⟩ ⟨tt,F.symm l.2⟩))
  omega

theorem regular (nine : ∀ {G U R}, NineData G U R → False) (my : missed F W T y) : into F W y = 5 := by
  have deg : into F W y ≤ 5 := h.alpha (L F W y) (fun _ a => a.1)
    (fun i j a b e => h.tf y i j ⟨a.2,e,F.symm b.2⟩)
  have gap := rem_count (F := F) my.1
  rw [h.z] at gap
  by_cases u : 12 ≤ count (remSet F W y)
  · apply False.elim
    apply nine (G := F) (U := remSet F W y) (R := T)
    refine ⟨h.tf,rem_small my.1 h.alpha,?_,h.n,?_,u⟩
    · intro C U ct us ind avoid
      let V' := fun i => i = y ∨ U i
      have ext := h.ht C V' ct
        (fun i hi => hi.elim (fun e => e.symm ▸ my.1) (fun a => (us i a).1))
        (by
          rintro i j (rfl|p) (rfl|q)
          · exact F.loopless _
          · exact (us j q).2.2
          · exact fun e => (us i p).2.2 (F.symm e)
          · exact ind i j p q)
        (fun b i a v => v.elim (fun e => e.symm ▸ my.2 b (ct b a)) (avoid b i a))
      have more : count U < count V' :=
        count_lt (v := y) (fun _ p => .inr p) (.inl rfl) (fun a => (us y a).2.1 rfl)
      omega
    · rintro ⟨i,wi,rep⟩
      exact h.no ⟨i,wi.1,rep⟩
  · omega

theorem mask_cross (tt : T t) :
    ((count (missed F W T) : Int) - 2) * count (L F W t) - (2 * (count (missed F W T) : Int) - 4) ≤
      mass F (missed F W T) (L F W t) := by
  have a := h.mask_alpha tt
  have sep (i) (m : missed F W T i) (l : L F W t i) := m.2 t tt l.2
  have ind : Independent F (L F W t) := fun i j b c e => h.tf t i j ⟨b.2,e,F.symm c.2⟩
  by_cases full : count (L F W t) = 4
  · have e := mask_mass_full h.tf (by rw [full]; exact a) sep ind
    rw [full] at e ⊢
    omega
  by_cases pair : count (L F W t) = 3
  · have e := mask_mass_spare h.tf (by rw [pair]; exact a) sep ind
    rw [pair]
    omega
  have nn : 0 ≤ mass F (missed F W T) (L F W t) := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro i
    unfold keep
    split <;> omega
  have := h.mask_size tt
  have := (h.mask_lower tt).1
  rw [show count (L F W t) = 2 by omega]
  omega

theorem missed_edges :
    let q := (count (missed F W T) : Int)
    (q - 2) * (17 - q) - 3 * (2*q - 4) + twice (cut F (missed F W T)) ≤ q * 5 := by
  have e := mask_aggregate (c := (count (missed F W T) : Int) - 2)
    (p := 2*(count (missed F W T) : Int) - 4) (fun _ => 0) h.no
    (fun _ tt => by rw [Int.add_zero]; exact h.mask_cross tt)
  have used : mass F (missed F W T) W ≤ (count (missed F W T) : Int) * 5 :=
    Eight.mass_hi (fun i _ => Int.ofNat_le.mpr (h.alpha (L F W i) (fun _ e => e.1)
      (fun j k a b f => h.tf i j k ⟨a.2,f,F.symm b.2⟩)))
  rw [h.n,h.z,mass_self] at e
  simpa [keep] using Int.le_trans e used

end EightData

/-- Two leaves in a seven-set of independence number at most three
force an isolated edge and a regular five-set. -/
def LeafPair (F : Host) (R : Set67) : Prop :=
  ∃ a b, R a ∧ R b ∧ F.adj a b ∧ into F R a = 1 ∧ into F R b = 1 ∧
    count (remSet F R a) = 5 ∧
    ∀ i, remSet F R a i → into F (remSet F R a) i = 2 ∧ into F R i = 2

theorem seven_leaves {F : Host} {R : Set67} (tf : ∀ i j k, ¬ Tri F i j k)
    (small : SmallAlpha F R 3) (q : count R = 7) (hi : twice (cut F R) ≤ 14) :
    count (fun i => R i ∧ 3 ≤ into F R i) ≤ 1 ∧ (twice (cut F R) ≤ 12 → LeafPair F R) := by
  let leaves := fun i => R i ∧ into F R i = 1
  let high := fun i => R i ∧ 3 ≤ into F R i
  have sum : (count R : Int)*2 - count leaves + count high ≤ twice (cut F R) := by
    rw [← total_keep,← indicator,← indicator,← total_sub,← total_add,← mass_self]
    apply total_le
    intro y
    by_cases ry : R y
    · have := alpha_step (r := 2) tf (alpha_two tf) small y ry
      simp only [high,leaves,keep,ry,true_and,if_true]
      split <;> split <;> omega
    · simp [high,leaves,keep,ry]
  change count high ≤ 1 ∧ _
  by_cases few : count leaves ≤ 1
  · exact ⟨by omega,by intro low; omega⟩
  have ex : ∃ i, leaves i := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := leaves) (fun i a => no ⟨i,a⟩)
    omega
  obtain ⟨a,ra,da⟩ := ex
  have other : ∃ b, leaves b ∧ b ≠ a := by
    apply Classical.byContradiction
    intro no
    have oneLeaf := count_mono (S := leaves) (T := fun i => i = a)
      (fun i l => Classical.byContradiction (fun e => no ⟨i,l,e⟩))
    rw [count_singleton] at oneLeaf
    omega
  obtain ⟨b,⟨rb,db⟩,ne⟩ := other
  let D := remSet F R a
  have size : count D = 5 := by
    have e : count D + into F R a + 1 = count R := rem_count ra
    omega
  have deg (i) (di : D i) : into F D i = 2 := by
    have e := alpha_step (r := 1) tf (alpha_one tf) (rem_small ra small) i di
    change count D ≤ 1 + into F D i + 2 ∧ into F D i ≤ 2 at e
    omega
  have ab : F.adj a b := by
    apply Classical.byContradiction
    intro no
    have m : into F D b ≤ into F R b := count_mono (fun _ h => ⟨h.1.1,h.2⟩)
    have := deg b ⟨rb,ne,no⟩
    omega
  have full (i) (di : D i) : into F R i = 2 := by
    have eq : L F R i = L F D i := by
      funext j
      apply propext
      refine ⟨fun u => ⟨⟨u.1,?_,?_⟩,u.2⟩,fun v => ⟨v.1.1,v.2⟩⟩
      · intro ja
        exact di.2.2 (F.symm (ja ▸ u.2))
      · intro aj
        have jb := one (A := L F R a) (Nat.le_of_eq da) ⟨u.1,aj⟩ ⟨rb,ab⟩
        have ia := one (A := L F R b) (Nat.le_of_eq db) ⟨di.1,F.symm (jb ▸ u.2)⟩ ⟨ra,F.symm ab⟩
        exact di.2.1 ia
    exact (congrArg count eq).trans (deg i di)
  have empty : count high = 0 := by
    apply count_empty
    rintro i ⟨ri,h⟩
    by_cases ia : i = a
    · subst i
      omega
    by_cases ai : F.adj a i
    · have ib := one (A := L F R a) (Nat.le_of_eq da) ⟨ri,ai⟩ ⟨rb,ab⟩
      subst i
      omega
    have := full i ⟨ri,ia,ai⟩
    omega
  exact ⟨by omega,fun _ => ⟨a,b,ra,rb,ab,da,db,size,fun i di => ⟨deg i di,full i di⟩⟩⟩

/-- A three-element mask costs at least q−1 against q ≥ 7 unused vertices
under the degree constraint at q = 7.
For a missed vertex, restrict to its non-neighbours. There the mask is
saturated and the full-mask estimate gives an extra edge. -/
theorem triple_cost {F : Host} {R M : Set67}
    (tf : ∀ i j k, ¬ Tri F i j k) (small : SmallAlpha F R 3)
    (mixed : SmallAlpha F (fun i => R i ∨ M i) 4)
    (sep : ∀ y, R y → ¬ M y) (ind : Independent F M)
    (q : 7 ≤ count R)
    (few : count R = 7 → count (fun i => R i ∧ 3 ≤ into F R i) ≤ 1)
    (r : count M = 3) : (count R : Int) - 1 ≤ mass F R M := by
  let K := missed F R M
  have mk : count K ≤ 2 := by
    apply alpha_one tf
    intro U sub iu
    have lo := Eight.union_cap mixed (A := U) (B := M) (fun i u => .inl (sub i u).1)
      (fun _ m => .inr m) (fun i u => sep i (sub i u).1) iu ind
      (fun i j u m e => (sub i u).2 j m (F.symm e))
    omega
  have pos (i) (a : R i) (nk : ¬ K i) : 1 ≤ into F M i := by
    apply Classical.byContradiction
    intro no
    exact nk ⟨a,fun b m e => no (Eight.positive m (F.symm e))⟩
  by_cases meet : ∃ y, K y
  · have good : ∃ y, K y ∧ (count R = 7 → count K = 2 → into F R y ≤ 2) := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨b,kb⟩ := meet
      have eq : count R = 7 := Classical.byContradiction
        (fun ne => bad ⟨b,kb,fun e => (ne e).elim⟩)
      have eq' : count K = 2 := Classical.byContradiction
        (fun ne => bad ⟨b,kb,fun _ e => (ne e).elim⟩)
      have le := count_mono (S := K) (T := fun i => R i ∧ 3 ≤ into F R i)
        (fun i k => ⟨k.1,Nat.le_of_not_lt (fun lo => bad ⟨i,k,fun _ _ => by omega⟩)⟩)
      have := Nat.le_trans le (few eq)
      omega
    obtain ⟨y,ky,more⟩ := good
    let D := remSet F R y
    have deg : into F R y ≤ 3 := small (L F R y) (fun _ l => l.1)
      (fun i j a b e => tf y i j ⟨a.2,e,F.symm b.2⟩)
    have n : count K + 2 ≤ count D := by
      have e : count D + into F R y + 1 = count R := rem_count ky.1
      by_cases eq : count R = 7
      · by_cases two : count K = 2
        · have := more eq two
          omega
        · omega
      · omega
    have am : SmallAlpha F (fun i => D i ∨ M i) (count M) := by
      rw [r]
      have k := rem_small (r := 3) (W := fun i => R i ∨ M i) (.inl ky.1) mixed
      intro U sub iu
      apply k U _ iu
      intro i u
      rcases sub i u with d|m
      · exact ⟨.inl d.1,d.2⟩
      · exact ⟨.inr m,fun e => sep y ky.1 (e ▸ m),fun f => ky.2 i m (F.symm f)⟩
    have low := mask_mass_full tf am (fun i d => sep i d.1) ind
    rw [r] at low
    have rest : mass F D M + count R - count D - count K ≤ mass F R M := by
      unfold mass
      rw [← indicator,← indicator,← indicator,← total_add,← total_sub,← total_sub]
      apply total_le
      intro i
      by_cases ri : R i
      · by_cases di : D i
        · simp only [keep,if_pos ri,if_pos di]
          split <;> omega
        by_cases ki : K i
        · simp [keep,ki,di,ri]
        · have := pos i ri ki
          simp only [keep,if_pos ri,if_neg ki,if_neg di]
          omega
      · have di : ¬ D i := fun d => ri d.1
        have ki : ¬ K i := fun k => ri k.1
        simp [keep,di,ki,ri]
    omega
  · have lo := Eight.mass_lo (A := R) (B := M) (F := F) (c := 1)
      (fun i a => Int.ofNat_le.mpr (pos i a (fun k => meet ⟨i,k⟩)))
    omega

theorem EightData.large_cross {F W T} (h : EightData F W T)
    (q : 7 ≤ count (missed F W T)) (t) (tt : T t) :
    let k := (count (missed F W T) : Int)
    (k - 3) * (count (L F W t) : Int) - (2*k - 8) ≤ mass F (missed F W T) (L F W t) := by
  let R := missed F W T
  let k := (count R : Int)
  have few (eq : count R = 7) : count (fun i => R i ∧ 3 ≤ into F R i) ≤ 1 := by
    have m := h.missed_edges
    dsimp only at m
    change count (missed F W T) = 7 at eq
    rw [eq] at m
    have := twice_edges (cut F (missed F W T))
    exact (seven_leaves h.tf h.missed_small eq (by omega)).1
  change (k - 3) * (count (L F W t) : Int) - (2*k - 8) ≤ mass F R (L F W t)
  have sep (i) (v : R i) (m : L F W t i) := v.2 t tt m.2
  have ind : Independent F (L F W t) := fun i j a b e => h.tf t i j ⟨a.2,e,F.symm b.2⟩
  have low := (h.mask_lower tt).1
  have hi := h.mask_size tt
  by_cases four : count (L F W t) = 4
  · have paid := h.mask_cross tt
    rw [four] at paid
    rw [four]
    dsimp only [k,R]
    omega
  by_cases triple : count (L F W t) = 3
  · rw [triple]
    have := triple_cost h.tf h.missed_small (h.mask_alpha tt) sep ind q few triple
    dsimp only [k,R]
    omega
  have pair : count (L F W t) = 2 := by omega
  have left : SmallAlpha F (missed F R (L F W t)) 2 := by
    intro U sub iu
    have sum := Eight.union_cap (h.mask_alpha tt) (A := U) (B := L F W t)
      (fun i u => .inl (sub i u).1) (fun _ m => .inr m) (fun i u => sep i (sub i u).1)
      iu ind (fun i j u m e => (sub i u).2 j m (F.symm e))
    omega
  have mk := alpha_two h.tf _ left
  have add : (count R : Int) - count (missed F R (L F W t)) ≤ mass F R (L F W t) := by
    rw [← indicator,← indicator,← total_sub]
    apply total_le
    intro i
    by_cases ri : R i
    · by_cases m : missed F R (L F W t) i
      · simp [keep,ri,m]
      · have hit : 1 ≤ into F (L F W t) i := by
          apply Classical.byContradiction
          intro no
          exact m ⟨ri,fun b mb e => no (Eight.positive mb (F.symm e))⟩
        simp only [keep,if_pos ri,if_neg m]
        omega
    · simp [keep,ri,missed]
  change 7 ≤ count R at q
  rw [pair]
  omega

theorem EightData.sparse {F W T} (h : EightData F W T)
    (q : 7 ≤ count (missed F W T)) :
    let k := (count (missed F W T) : Int)
    (k - 3) * (17 - k) - 3 * (2*k - 8) + twice (cut F (missed F W T)) ≤ k * 5 := by
  let k := (count (missed F W T) : Int)
  have charge (t) (tt : T t) :
      (k - 3) * (count (L F W t) : Int) - (2*k - 8) + 0 ≤ mass F (missed F W T) (L F W t) :=
    by
      rw [Int.add_zero]
      exact h.large_cross q t tt
  have e := mask_aggregate (c := k-3) (p := 2*k-8) (fun _ => 0) h.no charge
  have high : mass F (missed F W T) W ≤ (count (missed F W T) : Int) * 5 :=
    Eight.mass_hi (fun i _ => Int.ofNat_le.mpr (h.alpha (L F W i) (fun _ e => e.1)
      (fun j k a b f => h.tf i j k ⟨a.2,f,F.symm b.2⟩)))
  rw [mass_self,h.n,h.z] at e
  simpa [keep] using Int.le_trans e high

theorem EightData.not_eight {F W T} (h : EightData F W T)
    (q : count (missed F W T) = 8) : False := by
  have lo := density8 h.tf h.missed_small q
  have e := h.sparse (by omega)
  dsimp only at e
  rw [q] at e
  omega

theorem EightData.seven {F W T} (h : EightData F W T)
    (q : count (missed F W T) = 7) : LeafPair F (missed F W T) := by
  have e := h.sparse (by omega)
  dsimp only at e
  rw [q] at e
  have := twice_edges (cut F (missed F W T))
  exact (seven_leaves h.tf h.missed_small q (by omega)).2 (by omega)

/-- Restrict to the positions that can join an independent selection
inside the missed part. The old triple still has disjoint masks. -/
def extendible (F : Host) (W I : Set67) : Set67 :=
  fun i => W i ∧ ¬ I i ∧ ∀ j, I j → ¬ F.adj j i

theorem EightData.restrict {F W T I} (h : EightData F W T)
    (inside : ∀ i, I i → missed F W T i) (ind : Independent F I) :
    let D := extendible F W I
    (count I = 2 → count D ≤ 7) ∧ (count I = 3 → count D ≤ 3) := by
  let D := extendible F W I
  have sub (i) (a : I i) : W i := (inside i a).1
  have join (U : Set67) (u : ∀ i, U i → D i) (indU : Independent F U) :
      Independent F (fun i => I i ∨ U i) := by
    rintro i j (a|a) (b|b)
    · exact ind i j a b
    · exact (u j b).2.2 i a
    · exact fun e => (u i a).2.2 j b (F.symm e)
    · exact indU i j a b
  have size (U : Set67) (u : ∀ i, U i → D i) :
      count I + count U ≤ count (fun i => I i ∨ U i) :=
    count_disjoint_le (fun _ a => .inl a) (fun _ a => .inr a)
      (fun i a b => (u i b).2.1 a)
  have part (U : Set67) (u : ∀ i, U i → D i) (i) (e : I i ∨ U i) : W i :=
    e.elim (sub i) (fun a => (u i a).1)
  have ht (C U : Set67) (ct : ∀ i, C i → T i) (u : ∀ i, U i → D i) (indU : Independent F U)
      (avoid : ∀ b i, C b → U i → ¬ F.adj b i) : count I + count C + count U ≤ 6 := by
    have hi := h.ht C (fun i => I i ∨ U i) ct (part U u) (join U u indU)
      (fun b i c e => e.elim (fun a => (inside i a).2 b (ct b c)) (avoid b i c))
    have := Nat.le_trans (Nat.add_le_add_left (size U u) (count C)) hi
    omega
  constructor
  · intro two
    have small : SmallAlpha F D 3 := by
      intro U u indU
      have hi := h.alpha (fun i => I i ∨ U i) (part U u) (join U u indU)
      have := Nat.le_trans (size U u) hi
      omega
    apply Nat.le_of_not_lt
    intro many
    obtain ⟨y,dy,hit⟩ := triple_repeat_eight_core (T := T) h.tf small many
      (fun C U c u a b => by have := ht C U c u a b; omega) h.n
    exact h.no ⟨y,dy.1,hit⟩
  · intro three
    have atMost (t) (tt : T t) : into F D t ≤ 1 := by
      let J := fun i => T i ∧ i ≠ t
      have cov := count_cover_le (S := J) (T := fun i => i = t) (U := T)
        (fun i a => (Classical.em (i = t)).symm.imp_left (fun ne => ⟨a,ne⟩))
      rw [count_singleton,h.n] at cov
      have p := ht J (L F D t) (fun _ a => a.1) (fun _ a => a.1)
        (fun i j a b e => h.tf t i j ⟨a.2,e,F.symm b.2⟩)
        (fun b y u v e => u.2 (one (A := L F T y)
          (show into F T y ≤ 1 from Nat.le_of_not_lt fun m => h.no ⟨y,v.1.1,m⟩)
          ⟨u.1,F.symm e⟩ ⟨tt,F.symm v.2⟩))
      change count (L F D t) ≤ 1
      omega
    have full : (count D : Int) * 1 ≤ mass F D T := by
      apply Eight.mass_lo
      intro i di
      apply Int.ofNat_le.mpr
      apply Classical.byContradiction
      intro no
      have e := ht T (fun j => j = i) (fun _ t => t) (fun _ eq => eq.symm ▸ di)
        (by rintro _ _ rfl rfl; exact F.loopless _)
        (fun b _ t eq f => no (Eight.positive t (F.symm (eq ▸ f))))
      rw [h.n,count_singleton] at e
      omega
    have cap : mass F T D ≤ (count T : Int) * 1 :=
      Eight.mass_hi (fun t tt => Int.ofNat_le.mpr (atMost t tt))
    rw [mass_symm,h.n] at cap
    change count D ≤ 3
    omega

/-- A partition test on the seventeen positions. T only indexes the three
masks. All masks live in W. R is their unused complement. -/
structure EightMasks (F : Host) (W T R : Set67) (M : V → Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 5
  size : count W = 17
  dense : 80 ≤ twice (cut F W)
  three : count T = 3
  partition : ∀ y, W y ↔ R y ∨ ∃ t, T t ∧ M t y
  sep : ∀ t, T t → ∀ y, R y → ¬ M t y
  unique : ∀ t u, T t → T u → ∀ y, M t y → M u y → t = u
  ind : ∀ t, T t → Independent F (M t)
  range : ∀ t, T t → 2 ≤ count (M t) ∧ count (M t) ≤ 4
  pair : ∀ t, T t → count (M t) = 2 → ∀ j, T j → j ≠ t → count (M j) = 4
  left : 5 ≤ count R ∧ count R ≤ 7
  seven : count R = 7 → LeafPair F R
  regular : ∀ y, R y → into F W y = 5
  small : SmallAlpha F R 3
  remainder : ∀ I, (∀ i, I i → R i) → Independent F I →
    (count I = 2 → count (extendible F W I) ≤ 7) ∧
    (count I = 3 → count (extendible F W I) ≤ 3)
  mixed : ∀ t, T t → SmallAlpha F (fun i => R i ∨ M t i) 4
  cross : ∀ t, T t → ((count R : Int) - 2) * count (M t) - (2 * (count R : Int) - 4) ≤
    mass F R (M t)
  seven_cross : count R = 7 → ∀ t, T t → 4 * (count (M t) : Int) - 6 ≤ mass F R (M t)
  room : let q := (count R : Int)
         (q - 2) * (17 - q) - 3 * (2*q - 4) + twice (cut F R) ≤ q * 5

/-- The possible rows in nondecreasing mask-size order. -/
theorem EightMasks.profile {F W T R M} (h : EightMasks F W T R M)
    {i j k : V} (ti : T i) (tj : T j) (tk : T k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ab : count (M i) ≤ count (M j)) (bc : count (M j) ≤ count (M k)) :
    let a := count (M i)
    let b := count (M j)
    let c := count (M k)
    (count R = 5 ∧ a = 4 ∧ b = 4 ∧ c = 4) ∨
    (count R = 6 ∧ a = 3 ∧ b = 4 ∧ c = 4) ∨
    (count R = 7 ∧ ((a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 4))) := by
  have form (t) (tt : T t) : t = i ∨ t = j ∨ t = k := by
    let N := fun x => T x ∧ x ≠ i
    let L' := fun x => N x ∧ x ≠ j
    have n : count N < count T := count_lt (fun _ u => u.1) ti (fun u => u.2 rfl)
    have l : count L' < count N := count_lt (fun _ u => u.1)
      (v := j) ⟨tj,Ne.symm ij⟩ (fun u => u.2 rfl)
    have := h.three
    by_cases e : t = i
    · exact .inl e
    by_cases f : t = j
    · exact .inr (.inl f)
    exact .inr (.inr (one (A := L') (by omega) ⟨⟨tt,e⟩,f⟩ ⟨⟨tk,Ne.symm ik⟩,Ne.symm jk⟩))
  have calcSize : (count W : Int) = count R + (count (M i) : Int) + count (M j) + count (M k) := by
    rw [← indicator,← indicator,← indicator,← indicator,← indicator,← total_add,← total_add,← total_add]
    apply total_congr
    intro y
    have part : W y ↔ R y ∨ M i y ∨ M j y ∨ M k y := by
      rw [h.partition]
      constructor
      · rintro (r|⟨t,tt,m⟩)
        · exact .inl r
        rcases form t tt with rfl|rfl|rfl
        · exact .inr (.inl m)
        · exact .inr (.inr (.inl m))
        · exact .inr (.inr (.inr m))
      · rintro (r|mi|mj|mk)
        · exact .inl r
        · exact .inr ⟨i,ti,mi⟩
        · exact .inr ⟨j,tj,mj⟩
        · exact .inr ⟨k,tk,mk⟩
    by_cases ry : R y
    · simp [keep,part,ry,h.sep i ti y ry,h.sep j tj y ry,h.sep k tk y ry]
    by_cases mi : M i y
    · have mj : ¬ M j y := fun m => ij (h.unique i j ti tj y mi m)
      have mk : ¬ M k y := fun m => ik (h.unique i k ti tk y mi m)
      simp [keep,part,ry,mi,mj,mk]
    by_cases mj : M j y
    · have mk : ¬ M k y := fun m => jk (h.unique j k tj tk y mj m)
      simp [keep,part,ry,mi,mj,mk]
    · by_cases mk : M k y <;> simp [keep,part,ry,mi,mj,mk]
  rw [h.size] at calcSize
  have := h.range i ti
  have := h.range k tk
  have := h.left
  dsimp only
  by_cases pair : count (M i) = 2
  · have := h.pair i ti pair j tj (Ne.symm ij)
    omega
  omega

def NoEightMasks : Prop := ∀ {F W T R M}, EightMasks F W T R M → False

theorem EightData.masks {F W T} (h : EightData F W T)
    (nine : ∀ {G U R}, NineData G U R → False) (dense : 80 ≤ twice (cut F W)) :
    EightMasks F W T (missed F W T) (L F W) := by
  refine ⟨h.tf,h.alpha,h.z,dense,h.n,?_,fun t tt y r m => r.2 t tt m.2,?_,
    fun t _ i j a b e => h.tf t i j ⟨a.2,e,F.symm b.2⟩,
    fun _ tt => ⟨(h.mask_lower tt).1,h.mask_size tt⟩,fun _ tt => (h.mask_lower tt).2,
    ⟨h.missed_size.1,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h.missed_size.2 h.not_eight)⟩,
    h.seven,fun _ my => h.regular nine my,h.missed_small,
    fun _ sub ind => h.restrict sub ind,
    fun _ tt => h.mask_alpha tt,fun _ tt => h.mask_cross tt,?_,h.missed_edges⟩
  · intro y
    constructor
    · intro wy
      by_cases meet : ∃ t, T t ∧ F.adj t y
      · obtain ⟨t,tt,e⟩ := meet
        exact .inr ⟨t,tt,wy,e⟩
      · exact .inl ⟨wy,fun t tt e => meet ⟨t,tt,e⟩⟩
    · rintro (m|⟨_,_,w,_⟩)
      · exact m.1
      · exact w
  · intro t u tt tu y m n
    exact one (A := L F T y)
      (show into F T y ≤ 1 from Nat.le_of_not_lt fun k => h.no ⟨y,m.1,k⟩)
      ⟨tt,F.symm m.2⟩ ⟨tu,F.symm n.2⟩
  · intro q t tt
    have cost := h.large_cross (Nat.le_of_eq q.symm) t tt
    dsimp only at cost
    rw [q] at cost
    exact cost

theorem eight_charge {F : Host} {A W : Set67} {B : V → Set67}
    (nine : ∀ {G U R}, NineData G U R → False) (test : NoEightMasks)
    (h : GroupData F A W B) (d : count A = 8) (z : count W = 17)
    (dense : 80 ≤ twice (cut F W)) : budget A B ≤ 21 := by
  have a := base_alpha h
  rw [d] at a
  have b := budget_charge h (by
    intro x ax
    apply repeat_charge
    intro T sub n
    apply Classical.byContradiction
    intro no
    apply test (F := F) (W := W) (T := T) (R := missed F W T) (M := L F W)
    apply EightData.masks _ nine dense
    refine ⟨h.triangleFree,a,?_,fun i ti => h.separate x ax i (sub i ti),
      fun i j ti tj => h.indep x ax i j (sub i ti) (sub j tj),n,no,z⟩
    intro U u ind
    have e := h.extend (fun i => i = x) U (fun _ eq => eq.symm ▸ ax)
      (fun i ui => (u i ui).imp_right (fun t => ⟨x,rfl,sub i t⟩)) ind
    rw [count_singleton,d] at e
    omega)
  rw [d,z] at b
  omega

end Erdos151.Order67.LocalHall
