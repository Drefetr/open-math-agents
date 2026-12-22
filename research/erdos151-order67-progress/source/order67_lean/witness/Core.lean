import order67_lean.witness.Counting
import order67_lean.witness.Restore
import order67_lean.witness.SmallLink

/-! Minimal witnesses in capped K₄-free hosts. No completion, signing, high
count range, imported witness floor or numerical search enters the degree proof. -/

namespace Erdos151.Order67.WitnessCore

open Erdos151.Order67.Reduction

variable {n q : Nat} {G Q : Graph (Fin n)} {v : Fin n} {S : Fin n → Prop}

theorem link_triangleFree (h4 : K4Free Q) (v : Fin n) : TriangleFreeOn Q (Q.adj v) :=
  h4 v

theorem minimum_degree (h4 : K4Free Q) (m : Minimal Q) (hv : support Q v) :
    8 ≤ degree Q v := by
  apply Classical.byContradiction
  intro small
  have seven : degree Q v ≤ 7 := by omega
  exact no_split m hv (split_of_le_seven (link_triangleFree h4 v) seven)

theorem minimum_positive_degree (h4 : K4Free Q) (m : Minimal Q) (hv : 0 < degree Q v) :
    8 ≤ degree Q v :=
  minimum_degree h4 m (support_iff_degree_pos.mpr hv)

theorem witness_degree (h4 : K4Free G) (w : Witness G Q) (hv : support Q v) :
    8 ≤ degree Q v :=
  minimum_degree (h4.mono (w.1.trans (marked_sub G))) w.2 hv

theorem live_degree (h4 : K4Free G) (hv : live G S v) :
    8 ≤ degree (inherited G (live G S)) v := by
  obtain ⟨Q,w,s,h⟩ := hv
  exact Nat.le_trans (witness_degree h4 w h)
    (degree_mono (sub_inherited_iff.mpr ⟨w.1,supported_live w s⟩) v)

theorem active_degree (h4 : K4Free G) (hv : active G v) :
    8 ≤ degree (critical G) v := by
  obtain ⟨Q,w,h⟩ := active_iff.mp hv
  have sub : Sub Q (critical G) := fun _ _ e => ⟨Q,w,e⟩
  exact Nat.le_trans (witness_degree h4 w h) (degree_mono sub v)

/-- The cap enters only through the safe neighbourhood of v in G. -/
theorem degree_add_bare (h4 : K4Free G) (cap : Cap G) (w : Witness G Q) (v : Fin n) :
    degree Q v + bareDegree G v ≤ 13 := by
  have marked := degree_mono w.1 v
  have bound : degree G v ≤ 13 := cap _ (safe_neighbourhood h4 v)
  have split := degree_split G v
  omega

theorem lowSupport (h4 : K4Free G) (cap : Cap G) : LowSupport G := by
  intro Q w v hv
  have := witness_degree h4 w hv
  have := degree_add_bare h4 cap w v
  omega

theorem active_low (h4 : K4Free G) (cap : Cap G) (hv : active G v) :
    bareDegree G v ≤ 5 :=
  active_low_of (lowSupport h4 cap) hv

theorem order_bounds (h4 : K4Free G) (cap : Cap G) (w : Witness G Q) :
    order Q ≤ supportSize G ∧ supportSize G ≤ n - highCount G := by
  have := supportSize_add_highCount_of (lowSupport h4 cap)
  exact ⟨order_le_supportSize w,by omega⟩

/-- Extract one witness separately from the proof that each has order ≥ q. -/
theorem floor_add_highCount (h4 : K4Free G) (cap : Cap G)
    (floor : OrderFloor G q) (bad : ¬ Colourable (marked G)) : q + highCount G ≤ n := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  exact add_highCount_of_witness (lowSupport h4 cap) w (floor Q w)

theorem floor_add_highCount67 {H : Graph (Fin 67)} (h4 : K4Free H) (cap : Cap H)
    (floor : OrderFloor H q) (bad : ¬ Colourable (marked H)) : q + highCount H ≤ 67 :=
  floor_add_highCount h4 cap floor bad

/-- Lean 08 can supply a floor on the ambient host. No noncolourability
hypothesis and no floor for a relabelled restricted graph are required. -/
theorem colourable_of_few_lows (h4 : K4Free G) (cap : Cap G)
    (floor : OrderFloor G q) (few : lowsIn G S < q) : Colourable (inherited G S) :=
  colourable_of_few_lows_of (lowSupport h4 cap) floor few

/-- The strict threshold is exact. Taking S to be the support of Q recovers
the individual order bound from the universal colouring guarantee. -/
theorem orderFloor_iff_few_lows (h4 : K4Free G) (cap : Cap G) :
    OrderFloor G q ↔ ∀ S, lowsIn G S < q → Colourable (inherited G S) := by
  refine ⟨fun f _ => colourable_of_few_lows h4 cap f,?_⟩
  intro good Q w
  have bound : lowsIn G (support Q) ≤ order Q := count_mono (fun _ h => h.1)
  exact Nat.le_of_not_gt (fun lt => w.2.1
    ((good _ (Nat.lt_of_le_of_lt bound lt)).mono (sub_own_support w)))

theorem good_on_subset (h4 : K4Free G) (cap : Cap G)
    (floor : ∀ Q, Witness G Q → q ≤ count (support Q))
    (few : count (fun v => S v ∧ bareDegree G v ≤ 5) < q) :
    ∃ c, Good (pull (marked G) (@Subtype.val (Fin n) S)) c :=
  inherited_pull_iff.mp (colourable_of_few_lows h4 cap (q := q) (S := S) floor few)

end Erdos151.Order67.WitnessCore
