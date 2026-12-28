import DuoRows173

/-! The local contact term adds a charge to the host sum and a
support-dependent allowance to the target. -/
namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section


open Erdos151.Cap21.Priority
open Reach (links twenty)
variable {G : SimpleGraph (Fin 173)} {T : Finset (Fin 173)} {z : Fin 173}
  {D : Fin 173 → Finset (Fin 173)} {k : ℕ} {p a U m : ℤ}

private theorem host173 (L : Record 21 20 16 G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (b : Bid) :
    (b.paid:ℤ)*graphWidth G + b.inactive*loadOn G univ (univ \ activeSet G) +
      (b.f:ℤ)*(3*base179 k - 24*(supportSize G:ℤ)) + ((b.root:ℤ)+b.energy)*exc (J G) ≤
      ∑ y, b.host (supportSize G) (cutRow G y) := by
  have floor : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  have tri := walk_triangle_rank (β := 16) h4 L.walk (by decide) floor
  have roots := active_reserve_sum_rank covers21 h4 cap tri
  have shift (x : CutRow) : x.activeAt bill21 173 =
      x.activeAt bill21 179 + 24*x.count := by
    unfold CutRow.activeAt CutRow.activeCharge CutRow.count
    split <;> norm_num
    ring
  simp only [shift,sum_add_distrib,← mul_sum,count_live] at roots
  simp only [Bid.host,hostBase,sum_add_distrib,← mul_sum,bareFlow_zero,markFlow_zero,width_sum,
    inactive_width179,excess_live,mul_zero,zero_add]
  unfold base179
  have first := mul_le_mul_of_nonneg_left roots (Int.natCast_nonneg b.f)
  have second := mul_nonneg (Int.natCast_nonneg b.g) (inactive_reserve_sum_of covers21 h4 cap)
  have third := mul_nonneg (Int.natCast_nonneg b.h) (hit_at_sum covers21 h4 cap le_rfl)
  linarith only [first,second,third]

private theorem chooseTwenty (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (low : ∀ y ∈ liveSet G T, -m ≤ priorityScore 21 G T y) :
    ∃ A ⊆ T.erase z ∩ liveSet G univ, A.card = 19 ∧
      (∀ y ∈ A, into (bare G) (T.erase z) y ≤ m) ∧
      40*((173-supportSize G:ℕ):ℤ) ≤ (∑ y, (Reach.supply (cutRow G y):ℤ)) +
        (∑ y ∈ A, (links (cutRow G y):ℤ)) + links (cutRow G z) := by
  have hz := s.last.2.1
  have mem : z ∈ liveSet G T := mem_filter.mpr ⟨hz.mem,hz⟩
  have enough : 19 ≤ ((liveSet G T).erase z).card := by
    have := s.last.2.2.1
    rw [card_erase_of_mem mem]
    omega
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq enough
  have exc : z ∉ A := fun h => (mem_erase.mp (sub h)).1 rfl
  have inA (y) (hy : y ∈ A) := (mem_erase.mp (sub hy)).2
  have inc : liveSet G T ⊆ liveSet G univ := liveSet_subset (subset_univ _)
  refine ⟨A,fun y hy => mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (sub hy)).1,
    (mem_filter.mp (inA y hy)).1⟩,inc (inA y hy)⟩,size,?_,?_⟩
  · intro y hy
    have nn := (deficit_bounds h4 cap (inA y hy)).1
    have lo := low y (inA y hy)
    have bare := into_mono (bare G) (erase_subset z T) y
    unfold priorityScore at lo
    omega
  · rw [root_live] at inc
    have all : insert z A ⊆ activeSet G :=
      insert_subset (inc mem) (fun y hy => inc (inA y hy))
    have h := twenty h4 cap all (by rw [card_insert_of_notMem exc,size])
    rw [sum_insert exc,add_comm (links _),← add_assoc] at h
    exact_mod_cast h

set_option maxHeartbeats 2400000 in
theorem lower (s : Run 21 20 16 G T z D univ k p)
    (L : Record 21 20 16 G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (low : ∀ y ∈ liveSet G T, -m ≤ priorityScore 21 G T y) (d : Offer) {x : Fin 173}
    (matchR : d.window.matches (supportSize G) k (atRoot G x)) :
    target d (supportSize G) k m + (d.dir.b.paid:ℤ)*(2*a) ≤
      (∑ y, value G T z D d m y) +
      (-(d.dir.b.paid:ℤ)*(graphWidth G-p-2*a) -
        d.dir.b.inactive*(loadOn G univ (univ \ activeSet G)-U)) := by
  have sub : univ \ T ⊆ liveSet G univ :=
    (sdiff_subset_sdiff (Subset.refl _) (erase_subset z T)).trans L.pool.active
  have host := host173 L h4 cap d.dir.b
  obtain ⟨root,excess⟩ := suffix175 s h4 cap (s.length) sub
  simp only [energy_root,show ((univ : Finset (Fin 173)) \ univ).card = 0 by simp,
    Nat.cast_zero,mul_zero,add_zero] at root excess
  obtain ⟨A,inc,size,lo,reach⟩ := chooseTwenty s h4 cap low
  have ctr : (∑ y ∈ univ \ T, (flag G D y:ℤ)) ≤ (((supportSize G-20-k)/11:ℕ):ℤ) := by
    have h := Priority.count s
    rw [root_live] at h
    change 20+k+11*(∑ y ∈ univ \ T, flag G D y) ≤ supportSize G at h
    rw [← Nat.cast_sum]
    omega
  have save := mul_le_mul_of_nonneg_left ctr (Int.natCast_nonneg d.dir.counter)
  have cover := mul_le_mul_of_nonneg_left reach (Int.natCast_nonneg d.dir.rate)
  have extra := mul_le_mul_of_nonneg_left root (Int.natCast_nonneg d.dir.b.root)
  have time := mul_le_mul_of_nonneg_left excess (Int.natCast_nonneg d.dir.b.energy)
  have cuts := Priority.cuts_bound s h4 cap sub low d.dir.b.cuts
  have balance := Priority.sum_charge s L inc lo d.dir
  rw [size] at balance
  unfold cutSum at balance
  have active : z ∈ activeSet G := by
    rw [← root_live]
    exact L.pool.active (mem_sdiff.mpr ⟨mem_univ _,notMem_erase z T⟩)
  have localBound := extra_le (a:=d) h4 cap active matchR
  unfold target Reach.budget value
  rw [sum_add_distrib,sum_add_distrib]
  simp only [Finset.sum_ite_eq',mem_univ,if_true]
  push_cast at balance save ⊢
  linarith only [host,extra,time,cuts,balance,save,cover,localBound]

#print axioms lower
end
end Erdos151.Cap21.Nested.Duo
