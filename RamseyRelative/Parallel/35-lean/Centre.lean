import FreeRows

/-!
Exact compression at a fixed centre (16, Pivot §1). The centre is removed
from both rows in the compressed top hit. We also give a sufficient
condition for all preliminary tests from the beginning of §2.
-/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

variable {α : Type}

/-- Open neighbourhood relative to P. -/
def centreN (J : α → α → Prop) (P : α → Prop) (q i : α) : Prop :=
  P i ∧ J q i

/-- The exterior outside the closed neighbourhood of q. -/
def centreR (J : α → α → Prop) (P : α → Prop) (q i : α) : Prop :=
  P i ∧ i ≠ q ∧ ¬ J q i

structure CentrePre (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' : α → Prop) (q : α) (Y₀ W₀ T : α → Prop) : Prop where
  subY : Inside Y₀ (centreR J P q)
  subW : Inside W₀ (centreR J P q)
  subT : Inside T (centreR J P q)
  indY : Independent J Y₀
  indW : Independent J W₀
  indT : Independent J T
  outer : Inside Y₀ (outside P X X')
  offT : Apart T (BothRows W₀ Y₀)
  top : Hits J d.card (C - 1) P (BothRows Y₀ W₀)

structure CentreLast (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' : α → Prop) (q : α) (Y₀ V W₀ T : α → Prop) : Prop where
  subV : Inside V (centreR J P q)
  indV : Independent J V
  offV : Apart V (BothRows X' W₀)
  omitQ : FilterHits d J (C - 1) P (fun I => ¬ I q) (BothRows Y₀ V)
  top : Hits J d.card (C - 1) P (BothRows V T)
  near : FilterHits d J (C - 2) P (fun I => Apart I X) (BothRows V T)

variable {d : Enumeration α} {J : α → α → Prop} {C : Nat}
    {P X X' Y₀ V W₀ T I : α → Prop} {q : α}

private theorem add_centre (ext : Exterior d J P C) (qp : P q)
    (sub : Inside I (centreR J P q)) (ind : Independent J I) :
    Inside (DegreeThree.Insert q I) P ∧ Independent J (DegreeThree.Insert q I) ∧
      d.card (DegreeThree.Insert q I) = d.card I + 1 := by
  refine ⟨?_, ?_, d.counts q I (fun h => (sub q h).2.1 rfl)⟩
  · rintro i (rfl | hi)
    · exact qp
    · exact (sub i hi).1
  · rintro i j (rfl | hi) (rfl | hj)
    · exact ext.irr _ qp
    · exact (sub j hj).2.2
    · exact fun e => (sub i hi).2.2 (ext.symm _ _ (sub i hi).1 qp e)
    · exact ind i j hi hj

private theorem miss_centre (ip : Inside I P)
    (miss : Apart I (BothRows (centreN J P q) (DegreeThree.Insert q W₀))) :
    Inside I (centreR J P q) :=
  fun i hi => ⟨ip i hi, fun e => miss i hi (.inr (.inl e)),
    fun e => miss i hi (.inl ⟨ip i hi, e⟩)⟩

/-- A top through q gives a near by deleting q. It cannot hit N(q),
so the yuw test requires a hit on one of the two residual rows. -/
private theorem centre_top (ext : Exterior d J P C)
    (pre : Preliminary d J P C X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) (DegreeThree.Insert q W₀) T) :
    Hits J d.card (C - 1) P (BothRows Y₀ W₀) := by
  intro I ip ii sz
  apply Classical.byContradiction
  intro no
  have miss (i : α) (hi : I i) (ne : i ≠ q) : ¬ DegreeThree.Insert q Y₀ i :=
    fun m => ne (m.resolve_right fun yi => no ⟨i, hi, .inl yi⟩)
  by_cases iq : I q
  · let A : α → Prop := fun i => I i ∧ i ≠ q
    have eq : DegreeThree.Insert q A = I := by
      funext i
      apply propext
      constructor
      · rintro (rfl | h)
        · exact iq
        · exact h.1
      · intro h
        by_cases e : i = q
        · exact .inl e
        · exact .inr ⟨h, e⟩
    have count := d.counts q A (fun h => h.2 rfl)
    rw [eq] at count
    have ge := ext.ge
    obtain ⟨i, ⟨hi, ne⟩, hit⟩ := pre.nearK A (fun i h => ip i h.1)
      (fun i j a b => ii i j a.1 b.1) (by omega)
      (.inr (.inr (fun i h => miss i h.1 h.2)))
    rcases hit with adj | e | wi
    · exact ii q i iq hi adj.2
    · exact ne e
    · exact no ⟨i, hi, .inr wi⟩
  · have ne (i : α) (hi : I i) : i ≠ q := by
      rintro rfl
      exact iq hi
    obtain ⟨i, hi, e | wi⟩ := pre.topW I ip ii sz (fun i h => miss i h (ne i h))
    · exact ne i hi e
    · exact no ⟨i, hi, .inr wi⟩

/-- Adding q promotes a missed near to a top and a missed lower to a near.
For the yuw case, the hit on the promoted trace cannot be q. -/
private theorem centre_sufficient (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (hq : outside P X X' q) (p : CentrePre d J P C X X' q Y₀ W₀ T) :
    Preliminary d J P C X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) (DegreeThree.Insert q W₀) T := by
  have ge := ext.ge
  obtain ⟨_, yi, _⟩ := add_centre ext hq.1 p.subY p.indY
  obtain ⟨wp, wi, _⟩ := add_centre ext hq.1 p.subW p.indW
  have openHit (I : α → Prop) (ip : Inside I P) (ii : Independent J I)
      (sz : d.card I = C - 1) (nq : ¬ I q) : ∃ i, I i ∧ centreN J P q i := by
    apply Classical.byContradiction
    intro no
    have ir : Inside I (centreR J P q) := by
      intro i hi
      refine ⟨ip i hi, ?_, fun e => no ⟨i, hi, ip i hi, e⟩⟩
      rintro rfl
      exact nq hi
    obtain ⟨ap, ai, count⟩ := add_centre ext hq.1 ir ii
    have bound := ext.cap _ ap ai
    omega
  refine ⟨?_, fun _ h => h.1, wp, fun i h => (p.subT i h).1,
    yi, ?_, wi, p.indT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl | h)
    · exact hq
    · exact p.outer i h
  · intro i j hi hj ij
    exact ext.tf q i j hq.1 hi.1 hj.1 hi.2 ij (ext.symm _ _ hq.1 hj.1 hj.2)
  · rintro i ti ((a | e | h) | e | h)
    · exact (p.subT i ti).2.2 a.2
    · exact (p.subT i ti).2.1 e
    · exact p.offT i ti (.inl h)
    · exact (p.subT i ti).2.1 e
    · exact p.offT i ti (.inr h)
  · intro I ip ii sz miss
    exact openHit I ip ii sz (fun iq => miss q iq (.inl rfl))
  · intro I ip ii sz miss
    obtain ⟨i, hi, yi | wi⟩ := p.top I ip ii sz
    · exact False.elim (miss i hi (.inr yi))
    · exact ⟨i, hi, .inr wi⟩
  · intro I ip ii sz
    by_cases iq : I q
    · exact ⟨q, iq, .inr (.inl rfl)⟩
    · obtain ⟨i, hi, a⟩ := openHit I ip ii sz iq
      exact ⟨i, hi, .inl a⟩
  · intro I ip ii sz which
    apply Classical.byContradiction
    intro no
    obtain ⟨ap, ai, count⟩ := add_centre ext hq.1
      (miss_centre ip (fun i hi k => no ⟨i, hi, k⟩)) ii
    have top : d.card (DegreeThree.Insert q I) = C - 1 := by omega
    rcases which with mx | mz | my
    · obtain ⟨i, rfl | hi, xi⟩ := anc.left.2.2 _ ap ai top
      · exact hq.2.1 xi
      · exact mx i hi xi
    · obtain ⟨i, rfl | hi, zi⟩ := anc.right.2.2 _ ap ai top
      · exact hq.2.2 zi
      · exact mz i hi zi
    · obtain ⟨i, h, hit⟩ := p.top _ ap ai top
      rcases h with rfl | hi
      · exact hit.elim (fun a => (p.subY _ a).2.1 rfl) (fun a => (p.subW _ a).2.1 rfl)
      · exact hit.elim (fun a => my i hi (.inr a)) (fun a => no ⟨i, hi, .inr (.inr a)⟩)
  · intro I iz ii sz
    apply Classical.byContradiction
    intro no
    have ip : Inside I P := fun i h => (iz i h).1
    obtain ⟨ap, ai, count⟩ := add_centre ext hq.1
      (miss_centre ip (fun i hi k => no ⟨i, hi, k⟩)) ii
    obtain ⟨i, h, hit⟩ := anc.near _ ap ai (by omega)
    have z : outside P X X' i := by
      rcases h with rfl | hi
      · exact hq
      · exact iz _ hi
    exact hit.elim z.2.1 z.2.2

theorem centre_pre_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (hq : outside P X X' q) (ny : ¬ Y₀ q) (nw : ¬ W₀ q) :
    Preliminary d J P C X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) (DegreeThree.Insert q W₀) T ↔
    CentrePre d J P C X X' q Y₀ W₀ T := by
  refine ⟨fun p => ?_, centre_sufficient ext anc hq⟩
  refine ⟨?_, ?_, miss_centre p.subT (fun i ti k => p.offT i ti (.inl k)),
    fun i j a b => p.indY i j (.inr a) (.inr b),
    fun i j a b => p.indW i j (.inr a) (.inr b), p.indT,
    fun i yi => p.subY i (.inr yi), ?_, centre_top ext p⟩
  · intro i yi
    refine ⟨(p.subY i (.inr yi)).1, ?_, p.indY q i (.inl rfl) (.inr yi)⟩
    rintro rfl
    exact ny yi
  · intro i wi
    refine ⟨p.subW i (.inr wi), ?_, p.indW q i (.inl rfl) (.inr wi)⟩
    rintro rfl
    exact nw wi
  · rintro i ti (wi | yi)
    · exact p.offT i ti (.inl (.inr (.inr wi)))
    · exact p.offT i ti (.inr (.inr yi))

/-- With the centre fixed, yv tests just the tops omitting q.
The vt and xvt tests use the same union V ∪ T. -/
theorem centre_last_iff :
    LastRow d J P C X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) V (DegreeThree.Insert q W₀) T ↔
    CentreLast d J P C X X' q Y₀ V W₀ T := by
  constructor
  · intro h
    refine ⟨miss_centre (fun i a => (h.subV i a).1)
      (fun i a => (h.subV i a).2.2), h.indV, ?_, ?_, ?_, ?_⟩
    · intro i vi hit
      exact hit.elim (h.subV i vi).2.1 (fun a => (h.subV i vi).2.2 (.inr (.inr a)))
    · intro I ip ii sz nq
      apply Classical.byContradiction
      intro no
      have miss : Apart I (DegreeThree.Insert q Y₀) := by
        rintro i hi (rfl | yi)
        · exact nq hi
        · exact no ⟨i, hi, .inl yi⟩
      obtain ⟨i, hi, vi⟩ := h.topV I ip ii sz (.inl miss)
      exact no ⟨i, hi, .inr vi⟩
    · intro I ip ii sz
      apply Classical.byContradiction
      intro no
      obtain ⟨i, hi, vi⟩ := h.topV I ip ii sz (.inr fun i hi ti => no ⟨i, hi, .inr ti⟩)
      exact no ⟨i, hi, .inl vi⟩
    · intro I ip ii sz mx
      apply Classical.byContradiction
      intro no
      obtain ⟨i, hi, vi⟩ := h.nearV I ip ii sz
        (fun i hi a => a.elim (mx i hi) (fun ti => no ⟨i, hi, .inr ti⟩))
      exact no ⟨i, hi, .inl vi⟩
  · intro h
    refine ⟨?_, h.indV, ?_, ?_⟩
    · intro i vi
      obtain ⟨pi, nq, na⟩ := h.subV i vi
      refine ⟨pi, fun zi => h.offV i vi (.inl zi), ?_⟩
      rintro (a | e | wi)
      · exact na a.2
      · exact nq e
      · exact h.offV i vi (.inr wi)
    · rintro I ip ii sz (my | mt)
      · obtain ⟨i, hi, a⟩ := h.omitQ I ip ii sz (fun iq => my q iq (.inl rfl))
        exact ⟨i, hi, a.resolve_left (fun yi => my i hi (.inr yi))⟩
      · obtain ⟨i, hi, a⟩ := h.top I ip ii sz
        exact ⟨i, hi, a.resolve_right (mt i hi)⟩
    · intro I ip ii sz miss
      obtain ⟨i, hi, a⟩ := h.near I ip ii sz (fun i hi xi => miss i hi (.inl xi))
      exact ⟨i, hi, a.resolve_right (fun ti => miss i hi (.inr ti))⟩

/-- Exact compression for the named rows. Only top and near tests remain. -/
theorem centre_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (hq : outside P X X' q) (ny : ¬ Y₀ q) (nw : ¬ W₀ q) :
    (Preliminary d J P C X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) (DegreeThree.Insert q W₀) T ∧
     LastRow d J P C X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) V (DegreeThree.Insert q W₀) T) ↔
    CentrePre d J P C X X' q Y₀ W₀ T ∧ CentreLast d J P C X X' q Y₀ V W₀ T :=
  and_congr (centre_pre_iff ext anc hq ny nw) centre_last_iff

/-- Any independent top transversal L disjoint from X with a point q off X'
provides preliminary rows with T empty. This supplies no last row. -/
theorem centre_pre_of_transversal (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    {L : α → Prop} (tr : Candidate J d.card (C - 1) P L) (off : Apart L X)
    (ql : L q) (qz : ¬ X' q) :
    Preliminary d J P C X X'
      (DegreeThree.Insert q (fun i => L i ∧ ¬ X' i ∧ i ≠ q))
      (centreN J P q)
      (DegreeThree.Insert q (fun i => X' i ∧ ¬ J q i))
      (fun _ => False) := by
  refine centre_sufficient ext anc ⟨tr.1 q ql, off q ql, qz⟩
    ⟨?_, ?_, fun _ h => h.elim, ?_, ?_, fun _ _ h => h.elim,
      ?_, fun _ h => h.elim, ?_⟩
  · intro i h
    exact ⟨tr.1 i h.1, h.2.2, tr.2.1 q i ql h.1⟩
  · intro i h
    refine ⟨anc.right.1 i h.1, ?_, h.2⟩
    rintro rfl
    exact qz h.1
  · exact fun i j a b => tr.2.1 i j a.1 b.1
  · exact fun i j a b => anc.right.2.1 i j a.1 b.1
  · exact fun i a => ⟨tr.1 i a.1, off i a.1, a.2.1⟩
  · intro I ip ii sz
    by_cases iq : I q
    · obtain ⟨i, hi, zi⟩ := anc.right.2.2 I ip ii sz
      exact ⟨i, hi, .inr ⟨zi, ii q i iq hi⟩⟩
    · obtain ⟨i, hi, li⟩ := tr.2.2 I ip ii sz
      by_cases zi : X' i
      · exact ⟨i, hi, .inr ⟨zi, tr.2.1 q i ql li⟩⟩
      · refine ⟨i, hi, .inl ⟨li, zi, ?_⟩⟩
        rintro rfl
        exact iq hi

end Erdos151.RamseyRelative.Repair
