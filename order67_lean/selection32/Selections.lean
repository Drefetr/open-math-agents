import order67_lean.selection32.Run
import order67_lean.selection32.Covering
import order67_lean.selection32.Inactive
import order67_lean.selection32.Accounting
import order67_lean.selection32.Expensive

/-! Two separate choices of a single order and a single exterior triple. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical
noncomputable section

theorem smallCover (G : Host) : SmallCover G :=
  fun _ c tf six => covering_extension tf six c

/-- A saved amount belongs to one order and one triple of selections. -/
structure Selection (G : Host) (S : Int) (r : V → Nat) (c : Triple) : Prop where
  ord : Ordered G r
  good : Admissible G (outside G) c
  need : Needed G (outside G) c
  initial : UniqueCopy G (inactive G) c
  price : ∀ v, highs G v → surplus (s G r) (z G r c) v ≤ q (s G r v)
  saving : S ≤ 102 * highSum G (fun v => (q (j G v) : Int) - surplus (s G r) (z G r c) v)

variable {G : Host} {r : V → Nat} {i0 : Nat}

theorem s_le (k : K4Free G) (cap : Cap G) (v : V) : s G r v ≤ j G v :=
  count_mono fun _ h => ⟨past_out k cap h.1,h.2⟩

def uniformSaving (G : Host) (i0 : Nat) := highSum G (savedProfile G i0)

theorem uniform_selection (k : K4Free G) (cap : Cap G)
    (room : count (inactive G) ≤ i0) (sm : count (inactive G) ≤ 8) :
    ∃ r c, Selection G (uniformSaving G i0) r c := by
  obtain ⟨c,good,cov,one,b⟩ := inactive_start k room sm
  obtain ⟨r,ord,all,save⟩ := uniform_saved k cap room
  obtain ⟨d,ok,need,init,price⟩ := fixed_order k cap (smallCover G) ord all good cov one b
  refine ⟨r,d,ord,ok,need,init,fun v hv =>
    Int.le_trans (price v hv) (Int.ofNat_le.mpr (qStep_le _ _ _)),?_⟩
  apply Int.le_trans save
  apply Int.mul_le_mul_of_nonneg_left _ (by decide)
  apply total_le
  intro v
  by_cases hv : highs G v
  · have := price v hv
    simp only [keep,if_pos hv]
    omega
  · simp [keep,hv]

def front (B : Set67) (v : V) : Nat := if B v then v.val else 67 + v.val

theorem front_ord (G : Host) (B : Set67) : Ordered G (front B) := by
  intro x y _ _ h
  apply Fin.ext
  unfold front at h
  split at h <;> split at h <;> omega

theorem front_iff (B : Set67) (v) : front B v < 67 ↔ B v := by
  by_cases h : B v <;> simp [front,h, v.isLt]

def topSaving (G : Host) (m a : Nat) : Int :=
  102 * ((m : Int) * a + highSum G (fun v => ((q (j G v) - a : Nat) : Int)))

def Level (G : Host) (m a : Nat) : Prop :=
  (a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 5) ∧
  count (fun v => highs G v ∧ a < q (j G v)) ≤ m ∧
  m ≤ count (fun v => highs G v ∧ a ≤ q (j G v))

/-- The top-k argument has a separate order-ten colouring input. It is
never required by the retained level −1 systems. -/
theorem expensive_selection (k : K4Free G) (cap : Cap G) (h32 : highCount G = 32)
    (low : 26 ≤ supportSize G) (hi : supportSize G ≤ 28)
    (ten : ∀ Y : Set67, count Y = 10 → Four G Y) :
    let m := supportSize G - 25
    ∃ a r c, Level G m a ∧ Selection G (topSaving G m a) r c := by
  let m := supportSize G - 25
  obtain ⟨a,B,vals,gt,ge,sub,len,_,_,sum⟩ := expensive G (k := m)
    (by unfold m; omega) (by unfold m; omega)
  let r := front B
  have ord : Ordered G r := front_ord G B
  have card : count (past G r 67) = 10 := by
    have part (v) : past G r 67 v ↔ inactive G v ∨ B v := by
      simp only [past,r,front_iff]
      exact ⟨Or.imp_right And.right,Or.imp_right fun t => ⟨sub v t,t⟩⟩
    have l := count_disjoint_le (S := inactive G) (T := B)
      (fun v h => (part v).mpr (.inl h)) (fun v h => (part v).mpr (.inr h))
      (fun v h t => h.2 (sub v t))
    have u := count_cover_le (fun v => (part v).mp)
    have := inactive_size k cap
    unfold m at len
    omega
  obtain ⟨c,good,cov,one⟩ := four_start (ten _ card)
  let cost := fun v => if B v then 0 else q (s G r v)
  have offer : Offers G r 67 c cost := by
    intro v _ le lt
    have off : ¬ B v := fun h => Nat.not_lt_of_ge le ((front_iff B v).mpr h)
    simp [cost,off] at lt
  have all (v) (_ : highs G v) : r v < 134 := by unfold r front; split <;> omega
  obtain ⟨d,ok,need,init,price⟩ :=
    finish k cap (smallCover G) ord good cov one offer (by decide : 67 ≤ 134) all
  refine ⟨a,r,d,⟨vals,gt,ge⟩,ord,ok,need,init,?_,?_⟩
  · intro v hv
    have p := price v hv
    unfold cost at p
    split at p <;> omega
  · unfold topSaving highSum
    rw [← sum]
    apply Int.mul_le_mul_of_nonneg_left _ (by decide)
    apply total_le
    intro v
    by_cases hv : highs G v
    · have p := price v hv
      have le := q_mono (s_le (r := r) k cap v)
      by_cases b : B v <;> simp [cost,b,hv,keep] at p ⊢ <;> omega
    · simp [keep,hv,show ¬ B v from fun b => hv (sub v b)]

end
end Erdos151.Order67.Selection32
