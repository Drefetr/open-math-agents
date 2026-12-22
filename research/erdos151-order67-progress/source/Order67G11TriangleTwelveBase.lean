import Order67G11TriangleSevenCoverage

/-! For the three orders used below each local slack is nonnegative.
Their sum is zero, seventeen or four respectively. -/
namespace Erdos151.Order67.G11.TriangleTwelve
open Finset SimpleGraph TriangleSeven
open scoped Classical

variable {n s q E : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

theorem current_floor (tri : G.CliqueFree 3) (hs : s ≤ 13) (cap : Cap G W s) :
    ∃ t, (sevenRow s)[W.card]? = some t ∧ 2*t ≤ arcs G W W := by
  let f : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (by simp)).symm
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  let J := G.comap e
  let : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  have inside (i) : e i ∈ W := (f i).property
  have hp : univ.map e = W := by
    ext y
    constructor
    · intro hy; obtain ⟨i,_,rfl⟩ := mem_map.mp hy; exact inside i
    · intro hy; obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hc (T : Finset (Fin W.card)) (hi : J.IsIndepSet T) : T.card ≤ s := by
    rw [← card_map (f := e)]
    refine cap _ (by intro y hy; obtain ⟨j,_,rfl⟩ := mem_map.mp hy; exact inside j) ?_
    intro a ha b hb ne adj
    obtain ⟨i,hiT,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hjT,rfl⟩ := mem_map.mp hb
    exact hi hiT hjT (fun h => ne (congrArg e h)) adj
  obtain ⟨t,ht,he⟩ := seven_graph_bound hs J
    (tri.comap (Embedding.comap e G).isContained) hc
  refine ⟨t,ht,(Nat.mul_le_mul_left 2 he).trans_eq ?_⟩
  rw [← J.sum_degrees_eq_twice_card_edges]
  unfold arcs
  refine sum_bij (fun i _ => e i) (fun i _ => inside i) (fun _ _ _ _ h => e.injective h)
    (fun y hy => by obtain ⟨a,ha,h⟩ := mem_map.mp (show y ∈ univ.map e from hp.symm ▸ hy); exact ⟨a,ha,h⟩) ?_
  intro i _
  have h : (J.neighborFinset i).map e = nb G W (e i) := by
    ext y
    simp only [mem_map,mem_nb,mem_neighborFinset]
    have mem : y ∈ W ↔ ∃ j, e j = y := by
      calc _ ↔ y ∈ univ.map e := by simp only [hp]
           _ ↔ _ := by simp
    rw [mem]
    exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,h⟩,h ▸ (show G.Adj (e i) (e j) from hj)⟩,
      fun ⟨⟨j,h⟩,hj⟩ => ⟨j,show G.Adj (e i) (e j) from h.symm ▸ hj,h⟩⟩
  rw [← J.card_neighborFinset_eq_degree,dg,← h,card_map]


noncomputable abbrev weight (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (x : Fin n) :=
  arcs G (nb G W x) W

def cost (s q d : Nat) := ((sevenRow s)[q-1-d]?).getD 0

theorem local_bound (R : Row G W (s+1) q E) (hs : s ≤ 13) (hx : x ∈ W) :
    weight G W x + cost s q (dg G W x) ≤ E := by
  obtain ⟨e,re,eq⟩ := row_delete R hx
  obtain ⟨t,ht,he⟩ := current_floor R.tri hs re.cap
  rw [re.size] at ht
  rw [re.sum] at he
  unfold weight cost
  rw [ht,Option.getD_some]
  omega

noncomputable def penalty (a b : Nat) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (x : Fin n) :=
  dg G W x * dg G W x + b - (weight G W x + a*dg G W x)

theorem local_cases (R : Row G W (s+1) q E) (hs : s ≤ 13) (hx : x ∈ W)
    {p : Nat → Nat → Prop} [∀ d z, Decidable (p d z)]
    (ok : ((List.range (s+2)).all fun d =>
      decide (d + cost s q d ≤ E → p d (E - cost s q d))) = true) :
    ∃ z, weight G W x ≤ z ∧ p (dg G W x) z := by
  have u := local_bound R hs hx
  have d := nb_arcs_pos (G:=G) hx
  unfold weight at *
  exact ⟨E-cost s q (dg G W x),by omega,
    of_decide_eq_true (checked_entry ok (row_degree R hx)) (by omega)⟩

theorem penalty_total (R : Row G W s q E) (a b : Nat)
    (pos : ∀ x ∈ W, weight G W x + a*dg G W x ≤ dg G W x * dg G W x + b) :
    (∑ x ∈ W, penalty a b G W x) + a*(2*E) = q*b := by
  have h := sum_congr (rfl : W = W) (fun x hx =>
    show penalty a b G W x + (weight G W x + a*dg G W x) =
      dg G W x * dg G W x + b from Nat.sub_add_cancel (pos x hx))
  unfold weight at h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,dd,sum_add_distrib,sum_const,smul_eq_mul,
    R.size,show (∑ x ∈ W, dg G W x) = 2*E from R.sum] at h
  omega

set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

theorem tight48 (R : Row G W 11 48 172) (hx : x ∈ W) :
    dg G W x = 7 ∨ dg G W x = 8 := by
  have local' (z) (hz : z ∈ W) : weight G W z + 6*dg G W z ≤ dg G W z * dg G W z + 43 ∧
      (weight G W z + 6*dg G W z = dg G W z * dg G W z + 43 →
        dg G W z = 7 ∨ dg G W z = 8) := by
    obtain ⟨s,le,bd,eq⟩ := local_cases (p:=fun d w =>
      w+6*d ≤ d*d+43 ∧ (w+6*d=d*d+43 → d=7 ∨ d=8)) R (by decide) hz (by decide +kernel)
    omega
  have tot := penalty_total R 6 43 (fun z hz => (local' z hz).1)
  have le := single_le_sum (f:=penalty 6 43 G W) (fun _ _ => Nat.zero_le _) hx
  unfold penalty at le tot
  exact (local' x hx).2 (by have := (local' x hx).1;omega)

theorem cases57 (R : Row G W 12 57 239) (hx : x ∈ W) :
    weight G W x + 7*dg G W x ≤ dg G W x * dg G W x + 59 ∧
    (dg G W x < 12 → weight G W x + 13 ≤ 10*dg G W x) ∧
    (dg G W x = 12 → 11 ≤ penalty 7 59 G W x) ∧
    9 ≤ dg G W x + penalty 7 59 G W x +
      (if dg G W x = 8 ∧ weight G W x = 67 then 1 else 0) := by
  obtain ⟨s,le,bd,lw,ex,t⟩ := local_cases (p:=fun d w =>
    w+7*d ≤ d*d+59 ∧ (d<12 → w+13≤10*d) ∧ (d=12 → 11≤d*d+59-(w+7*d)) ∧
    9 ≤ d+(d*d+59-(w+7*d))+(if d=8 ∧ w=67 then 1 else 0)) R (by decide) hx (by decide +kernel)
  unfold penalty
  split at t <;> split <;> omega

theorem cases58 (R : Row G W 12 58 251) (hx : x ∈ W) :
    weight G W x + 6*dg G W x ≤ dg G W x * dg G W x + 52 ∧
    (penalty 6 52 G W x ≤ 4 → weight G W x + 20 ≤ 11*dg G W x) ∧
    dg G W x ≤ 8 + penalty 6 52 G W x +
      (if dg G W x = 9 ∧ weight G W x = 79 then 1 else 0) := by
  obtain ⟨s,le,bd,lw,t⟩ := local_cases (p:=fun d w =>
    w+6*d ≤ d*d+52 ∧ (d*d+52-(w+6*d)≤4 → w+20≤11*d) ∧
    d ≤ 8+(d*d+52-(w+6*d))+(if d=9 ∧ w=79 then 1 else 0)) R (by decide) hx (by decide +kernel)
  unfold penalty
  split at t <;> split <;> omega

#print axioms tight48
#print axioms cases57
#print axioms cases58
end Erdos151.Order67.G11.TriangleTwelve
