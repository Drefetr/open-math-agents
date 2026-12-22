import order67_lean.hall27.Eight
import order67_lean.hall27.Density
import order67_lean.hall27.NineBase

/-! Structure forced by a low edge count on a seventeen-position base. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

def fours (F : Host) (W : Set67) : Set67 := fun i => W i ∧ into F W i = 4

structure FourStar (F : Host) (W : Set67) (v u a : V) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 5
  size : count W = 17
  lo : ∀ i, W i → 4 ≤ into F W i
  hi : ∀ i, W i → into F W i ≤ 5
  many : 7 ≤ count (fours F W)
  meet : ∀ i, fours F W i → 1 ≤ into F (fours F W) i
  center : fours F W v
  left : fours F W u
  right : fours F W a
  vu : F.adj v u
  va : F.adj v a
  ne : u ≠ a
  base : count (remSet F (remSet F W u) a) = 8

def StarBound : Prop := ∀ {F W v u a}, FourStar F W v u a → 80 ≤ twice (cut F W)

namespace Eight
variable {F : Host} {W : Set67} {v u a : V}

theorem degree17 (tf : ∀ i j k, ¬ Tri F i j k) (alpha : SmallAlpha F W 5)
    (size : count W = 17) (wv : W v) : 4 ≤ into F W v := by
  have bound := alpha_step (r := 4) (n := 13) tf (alpha_four tf) alpha v wv
  by_cases low : into F W v = 3
  · have s := rem_count (F := F) wv
    have num : count (remSet F W v) = 13 := by omega
    have small := rem_small (r := 4) wv alpha
    suffices p : NineData F (remSet F W v) (L F W v) by
      have := p.twelve
      omega
    refine ⟨tf,small,?_,low,?_,by omega⟩
    · intro C U subC subU ind miss
      exact union_cap alpha (fun _ c => (subC _ c).1) (fun _ t => (subU _ t).1)
        (fun i c t => (subU i t).2.2 (subC i c).2)
        (fun i j p q e => tf v i j ⟨(subC i p).2,e,F.symm (subC j q).2⟩) ind miss
    · rintro ⟨y,wy,many⟩
      have lowy := alpha_step (r := 3) (n := 8) tf (alpha_three tf) small y wy
      have highy := (alpha_step (r := 4) (n := 13) tf (alpha_four tf) alpha y wy.1).2
      have split : into F (remSet F W v) y + into F (L F W v) y ≤ into F W y :=
        far_neighbors F W v y
      omega
  · omega

theorem fours_count (lo : ∀ i, W i → 4 ≤ into F W i)
    (hi : ∀ i, W i → into F W i ≤ 5) :
    twice (cut F W) + (count (fours F W) : Int) = (count W : Int)*5 := by
  rw [← mass_self,← indicator,← total_keep]
  unfold mass
  rw [← total_add]
  apply total_congr
  intro i
  by_cases wi : W i
  · have := lo i wi
    have := hi i wi
    simp only [fours,keep,wi,true_and,if_true]
    split <;> omega
  · simp [keep,fours,wi]

theorem fours_meet (tf : ∀ i j k, ¬ Tri F i j k) (alpha : SmallAlpha F W 5)
    (size : count W = 17) (lo : ∀ i, W i → 4 ≤ into F W i)
    (bad : ¬ 80 ≤ twice (cut F W)) (fv : fours F W v) :
    1 ≤ into F (fours F W) v := by
  apply Classical.byContradiction
  intro no
  have cap : (count (L F W v) : Int) * 5 ≤ mass F (L F W v) W := by
    apply mass_lo
    intro i p
    have n : into F W i ≠ 4 := fun k => no (positive (A := fours F W) ⟨p.1,k⟩ p.2)
    have := lo i p.1
    omega
  rw [show count (L F W v) = 4 from fv.2] at cap
  have eq := rem_count (F := F) fv.1
  rw [fv.2,size] at eq
  have d := density12 tf (rem_small (r := 4) fv.1 alpha) (by omega)
  have cut := rem_edges tf W v
  omega

theorem pair_base (tf : ∀ i j k, ¬ Tri F i j k) (alpha : SmallAlpha F W 5)
    (size : count W = 17) (wv : W v) (fu : fours F W u) (fa : fours F W a)
    (vu : F.adj v u) (va : F.adj v a) (ne : u ≠ a) :
    count (remSet F (remSet F W u) a) = 8 := by
  have far : remSet F W u a := ⟨fa.1,Ne.symm ne,fun f => tf v u a ⟨vu,f,F.symm va⟩⟩
  have top := alpha_three tf _ (rem_small (r := 3) far (rem_small (r := 4) fu.1 alpha))
  have first := rem_count (F := F) fu.1
  rw [fu.2,size] at first
  have next := rem_count (F := F) far
  have strict : into F (remSet F W u) a < into F W a :=
    count_lt (v := v) (fun _ p => ⟨p.1.1,p.2⟩) ⟨wv,F.symm va⟩ (fun p => p.1.2.2 (F.symm vu))
  rw [fa.2] at strict
  omega

end Eight

/-- If all degree-four vertices had just one degree-four neighbour, their
induced degree sum would be odd. The center of the resulting path
and its leaves are all measured in the original W. -/
theorem density17 {F : Host} {W : Set67}
    (cap : StarBound) (tf : ∀ i j k, ¬ Tri F i j k) (alpha : SmallAlpha F W 5)
    (n : count W = 17) : 80 ≤ twice (cut F W) := by
  apply Classical.byContradiction
  intro bad
  have lo (i) (wi : W i) := Eight.degree17 tf alpha n wi
  have hi (i) (wi : W i) := (alpha_step (r := 4) (n := 13) tf (alpha_four tf) alpha i wi).2
  have sum := Eight.fours_count (W := W) lo hi
  rw [n,twice_edges] at sum
  have meet (i) (fi : fours F W i) := Eight.fours_meet tf alpha n lo bad fi
  rw [twice_edges] at bad
  have many : 7 ≤ count (fours F W) := by omega
  have hub : ∃ v, fours F W v ∧ 2 ≤ into F (fours F W) v := by
    apply Classical.byContradiction
    intro none
    have upper : mass F (fours F W) (fours F W) ≤ (count (fours F W) : Int) * 1 := by
      apply Eight.mass_hi
      intro i fi
      have : ¬ 2 ≤ into F (fours F W) i := fun p => none ⟨i,fi,p⟩
      omega
    have lower : (count (fours F W) : Int) * 1 ≤ mass F (fours F W) (fours F W) :=
      Eight.mass_lo (fun i fi => Int.ofNat_le.mpr (meet i fi))
    rw [mass_self,twice_edges] at upper lower
    omega
  obtain ⟨v,fv,deg⟩ := hub
  let N := L F (fours F W) v
  change 2 ≤ count N at deg
  have yes : ∃ u, N u := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := N) (fun i p => no ⟨i,p⟩)
    omega
  obtain ⟨u,p⟩ := yes
  have other : ∃ a, N a ∧ u ≠ a := by
    apply Classical.byContradiction
    intro no
    have le : count N ≤ count (fun i => i = u) :=
      count_mono fun i t => Classical.byContradiction fun ne => no ⟨i,t,Ne.symm ne⟩
    rw [count_singleton] at le
    omega
  obtain ⟨a,q,ne⟩ := other
  have base := Eight.pair_base tf alpha n fv.1 p.1 q.1 p.2 q.2 ne
  have close := cap (v := v) (u := u) (a := a) (F := F) (W := W) ⟨tf,alpha,n,lo,hi,many,meet,fv,p.1,q.1,p.2,q.2,ne,base⟩
  rw [twice_edges] at close
  exact bad close

end Erdos151.Order67.LocalHall
