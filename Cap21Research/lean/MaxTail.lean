import MaxProfile

/-! Retain the threshold-independent part of the overflow when passing
    from finite checks to arbitrary thresholds. Dropping it in the tail
    would be too strong at the two high-support (1,1) maxima. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)

def fixedPart (L : Profile) (k : ℤ) :=
  ws L fun y => if y.gone then 2 * max 0 (y.e-k) else 0

section
open Erdos151.PriceCheck.Paired.Live.Shared

def paidShared (b : Branch) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  0 < D ∧ 0 ≤ sharedBalance b .crossing D L U ∧ 0 ≤ sharedBalance b .difference D L U ∧
  ∀ wide, 0 ≤ sharedBalance b (.mass wide) D L U ∧ 0 ≤ sharedBalance b (.empty wide) D L U ∧
    (∀ m : Fin 22, 0 ≤ sharedBalance b (.trigger wide m.val) D L U) ∧
    D * target b (.trigger wide 22) ≤ sharedBase b (.trigger wide 22) L U + fixedPart L 8

instance (b : Branch) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (paidShared b D L U) := by unfold paidShared; infer_instance

theorem paidShared.all {b : Branch} {D : ℤ} {L : Profile} {U : Entries}
    (h : paidShared b D L U) (t : Test) : 0 ≤ sharedBalance b t D L U := by
  obtain ⟨pos,cross,diff,wide⟩ := h
  cases t with
  | mass w => exact (wide w).1
  | empty w => exact (wide w).2.1
  | difference => exact diff
  | crossing => exact cross
  | trigger w m =>
    obtain ⟨_,_,small,large⟩ := wide w
    by_cases lt : m < 22
    · exact small ⟨m,lt⟩
    have le : target b (.trigger w m) ≤ target b (.trigger w 22) := by
      simp only [target]
      apply mul_le_mul_of_nonneg_right <;> omega
    have nn : fixedPart L 8 ≤ sharedOver (.trigger w m) L := by
      apply Seven.ws_mono
      intro a _
      split
      · simp only [overflow]
        omega
      · exact le_rfl
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le pos.le).trans
      (large.trans (add_le_add_right nn _)))

end

section
open Erdos151.PriceCheck.Paired.Live.Layers

def paidCorner (b : Branch) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  jointStage 177 D L U true ∧ paidShared b D L U ∧
  ∀ w, 0 ≤ layerBalance b w .crossing D L U ∧
    (∀ i : Fin 22, 0 ≤ layerBalance b w (.contacts i.val) D L U ∧
      0 ≤ layerBalance b w (.combined i.val) D L U) ∧
    D*target b w (.contacts 22) ≤ layerBase w (.contacts 22) L U ∧
    D*target b w (.combined 22) ≤ layerBase w (.combined 22) L U + fixedPart L 11

instance (b : Branch) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (paidCorner b D L U) := by unfold paidCorner; infer_instance

theorem paidCorner.all {b : Branch} {D : ℤ} {L : Profile} {U : Entries}
    (h : paidCorner b D L U) (sharp : Bool) : jointShared b 177 D L U sharp := by
  obtain ⟨stage,shared,tests⟩ := h
  refine ⟨⟨Erdos151.Cap21.Paired.stageBoth177 shared.1.le stage sharp,?_⟩,shared.all⟩
  intro w t
  have tail (a c : Test) (fee : ℤ) (pay : fee ≤ layerOver a L) (le : coeff a ≤ coeff c)
      (same : layerBase w c L U = layerBase w a L U)
      (ok : D*target b w c ≤ layerBase w c L U + fee) : 0 ≤ layerBalance b w a D L U := by
    have bound : target b w a ≤ target b w c :=
      mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _)
    rw [same] at ok
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left bound shared.1.le).trans
      (ok.trans (add_le_add_right pay _)))
  obtain ⟨cross,small,contacts,both⟩ := tests w
  cases t with
  | crossing => exact cross
  | contacts m =>
    by_cases lt : m < 22
    · exact (small ⟨m,lt⟩).1
    exact tail _ (.contacts 22) 0 (by
      rw [← show ws L (fun _ => 0) = 0 by simp [ws]]
      apply Seven.ws_mono
      intro i _
      split <;> simp [overflow]) (by simp only [coeff]; omega) rfl (by simpa using contacts)
  | combined m =>
    by_cases lt : m < 22
    · exact (small ⟨m,lt⟩).2
    exact tail _ (.combined 22) (fixedPart L 11) (by
      apply Seven.ws_mono
      intro i _
      split
      · simp only [overflow]
        omega
      · exact le_rfl) (by simp only [coeff]; omega) rfl both

end

open Erdos151.PriceCheck.Paired.Live.Fork

def paidFork (b : Branch) (f : Support) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  paidCorner b D L U ∧ supportOK f D L U ∧
  0 ≤ forkBalance b f .survivor D L U ∧ 0 ≤ forkBalance b f .deletion D L U ∧
  ∀ w, (∀ ext, 0 ≤ forkBalance b f (.outside w ext) D L U) ∧
    (∀ m : Fin 22, 0 ≤ forkBalance b f (.delayed w m.val) D L U) ∧
    D*target b f (.delayed w 22) ≤ forkBase f (.delayed w 22) L U

instance (b : Branch) (f : Support) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (paidFork b f D L U) := by unfold paidFork; infer_instance

theorem paidFork.all {b : Branch} {f : Support} {D : ℤ} {L : Profile} {U : Entries}
    (h : paidFork b f D L U) (sharp : Bool) : jointFork b f 177 D L U sharp := by
  obtain ⟨prior,ok,a,c,tests⟩ := h
  refine ⟨prior.all sharp,ok,fun t => ?_⟩
  cases t with
  | survivor => exact a
  | deletion => exact c
  | outside w ext => exact (tests w).1 ext
  | delayed w m =>
    obtain ⟨_,small,large⟩ := tests w
    by_cases lt : m < 22
    · exact small ⟨m,lt⟩
    have le : target b f (.delayed w m) ≤ target b f (.delayed w 22) := by
      simp only [target]
      apply mul_le_mul_of_nonneg_right <;> omega
    have nn : 0 ≤ forkOver f (.delayed w m) L := by
      unfold forkOver ws
      apply List.sum_nonneg
      intro i hi
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
      apply mul_nonneg (Int.natCast_nonneg _)
      dsimp only
      split
      · simp only [overflow]; positivity
      · exact le_rfl
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le prior.2.1.1.le).trans
      (large.trans (le_add_of_nonneg_right nn)))

#print axioms paidFork.all
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck.Paired.Live
open LiveCell

def Point.tailCheck (p : Point) (h a : ℕ) (D : ℤ) (L : Profile) (U : Entries) :=
  paidFork p.pair p.flags D L U ∧ firstUnit D L (First.root p.flags) ∧
    (supportMass L U).1 = D*h ∧ eightMass L U = D*a ∧ bareMass L U = D*p.bound

instance (p : Point) (h a : ℕ) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (p.tailCheck h a D L U) := by unfold Point.tailCheck; infer_instance

theorem Point.tailCheck.sound {p : Point} {h a D L U} (ok : p.tailCheck h a D L U) :
    p.attained := by
  obtain ⟨paid,unit,fringe,eight,bare⟩ := ok
  exact ⟨h,a,D,L,U,unit,fun sharp =>
    ⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit⟩⟩,fringe⟩,eight⟩,bare⟩⟩

#print axioms Point.tailCheck.sound
end Erdos151.Cap21.Limit.Maximum
