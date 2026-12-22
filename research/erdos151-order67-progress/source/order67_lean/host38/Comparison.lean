import order67_lean.host38.RootGraph

/-! A single Ramsey input on orders 40 through 52. The degree pairs, both
sums and the two applications of the priced comparison are derived below. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates Certificates.H38
open scoped Classical
noncomputable section

variable {K G : Net} {S : Domain} {x y : V}

/-- T₁₁ values indexed by the order of the triangle-free graph. -/
def floor11 : Nat → Int
  | 40 => 100 | 41 => 109 | 42 => 119 | 43 => 128 | 44 => 139
  | 45 => 149 | 46 => 159 | 47 => 170 | 48 => 180 | 49 => 191
  | 50 => 203 | 51 => 216 | 52 => 229 | _ => 0

def Ramsey11 : Prop := ∀ (J : Net) (T : Domain), On J T → TF J → Alpha J T 11 →
  40 ≤ count T → count T ≤ 52 → floor11 (count T) ≤ edges J

theorem tf_ind (tf : TF K) (x : V) : Independent K (K.adj x) :=
  fun _ _ a b e => tf _ _ _ ⟨a,e,K.symm b⟩

theorem le_twelve (onS : On K S) (tf : TF K) (ind : Alpha K S 12) (x : V) :
    degree K x ≤ 12 := ind _ (fun _ e => onS (K.symm e)) (tf_ind tf x)

def remainder (K : Net) (S : Domain) (x : V) : Domain := fun z => S z ∧ outside K x z

theorem alpha_drop (ind : Alpha K S 12) (hx : S x) :
    Alpha (within K (outside K x)) (remainder K S x) 11 := by
  intro T sub independent
  let U := fun z => T z ∨ z = x
  have a : count U ≤ 12 := by
    apply ind _ (fun z h => h.elim (fun e => (sub z e).1) (fun e => e.symm ▸ hx))
    rintro i j (hi|rfl) (hj|rfl) e
    · exact independent hi hj ⟨e,(sub _ hi).2,(sub _ hj).2⟩
    · exact (sub _ hi).2.2 (K.symm e)
    · exact (sub _ hj).2.2 e
    · exact K.loopless _ e
  have l : count T < count U := count_lt (fun _ h => Or.inl h) (.inr rfl)
    (fun h => (sub x h).2.1 rfl)
  omega

theorem deleted_edges (tf : TF K) (x : V) :
    edges K = edges (within K (outside K x)) + vol K (K.adj x) := by
  have e := loss (G := K) (fun _ _ h => h) x (tf_ind tf x) allV
  simp only [gate,show ∀ z, allV z from fun _ => trivial,if_true,hits_all,sigma_add,
    handshake] at e
  unfold vol
  omega

theorem one_floor (ram : Ramsey11) (onS : On K S) (size : count S = 53)
    (tf : TF K) (ind : Alpha K S 12) (hx : S x) :
    vol K (K.adj x) + floor11 (52 - degree K x) ≤ edges K := by
  let T := remainder K S x
  have card : count T + degree K x + 1 = count S :=
    rest_size hx (fun _ e => onS (K.symm e))
  have small := le_twelve onS tf ind x
  have a := ram (within K (outside K x)) T (fun _ _ e => ⟨onS e.1,e.2.1⟩)
    (fun _ _ _ t => tf _ _ _ (t.mono (fun _ _ e => e.1))) (alpha_drop ind hx)
    (by omega) (by omega)
  rw [show count T = 52 - degree K x by omega] at a
  have := deleted_edges tf x
  omega

theorem sum_squares (onS : On K S) :
    sigma S (fun x => vol K (K.adj x)) = sigma S (fun y => d K y * d K y) := by
  rw [mask, mask S (fun y => d K y * d K y)]
  have a (x : V) : gate (S x) (vol K (K.adj x)) = vol K (K.adj x) := by
    by_cases h : S x
    · simp [gate,h]
    · have z : vertices (K.adj x) = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun y e => h (onS ((mem_vertices _).mp e)))
      simp [gate,h,vol,sigma,z,sumBy]
  have b (x : V) : gate (S x) (d K x * d K x) = d K x * d K x := by
    by_cases h : S x
    · simp [gate,h]
    · have z : degree K x = 0 := count_empty fun _ e => h (onS e)
      simp [gate,h,d,z]
  simp only [a,b,squares]

def label (K : Net) (x : V) : Int × Int := (d K x, floor11 (52 - degree K x))
def labels (K : Net) (S : Domain) := (vertices S).map (label K)

theorem table_pair {i : Nat} (hi : i ≤ 12) :
    ((i : Int),floor11 (52-i)) ∈ Root.table := by
  have ok : (List.range 13).all (fun j =>
      decide (((j : Int),floor11 (52-j)) ∈ Root.table)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))

theorem neighbourhood (ram : Ramsey11) (onS : On K S) (size : count S = 53)
    (tf : TF K) (ind : Alpha K S 12) :
    sigma S (fun x => Root.f (label K x)) ≤ 0 := by
  have a := sigma_le (S := S) (fun x hx => one_floor ram onS size tf ind hx)
  rw [sigma_add, sum_squares onS, sigma_const, size] at a
  have b : sigma S (d K) = 2 * edges K := (vol_on onS).trans (handshake K)
  have eq (x : V) : Root.f (label K x) =
      2 * (d K x * d K x + floor11 (52 - degree K x)) + (-53) * d K x := by
    unfold Root.f label
    simp [Int.neg_mul,Int.sub_eq_add_neg]
  simp only [eq]
  rw [sigma_add, sigma_mul, sigma_mul, sigma_add, b]
  omega

theorem sum_labels (K : Net) (S : Domain) (f : Int × Int → Int) :
    sumBy f (labels K S) = sigma S (fun x => f (label K x)) := by
  unfold labels sigma
  induction vertices S with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,sumBy,sumBy,ih]

theorem both_lists (r : MixedRoot G y) (K : Net) (f : Int × Int → Int) :
    sumBy f (labels K (users G y)) + sumBy f (labels K (others G y)) =
      sigma (outside G y) (fun x => f (label K x)) := by
  rw [sum_labels, sum_labels, users_eq r]
  exact sigma_split _ (positive G) _

theorem degree_sum (r : MixedRoot G y) (onS : On K (outside G y)) :
    sumBy Prod.fst (labels K (users G y)) + sumBy Prod.fst (labels K (others G y)) =
      2 * edges K := by
  rw [both_lists r]
  exact (vol_on onS).trans (handshake K)

theorem apply_comparison (ram : Ramsey11) (r : MixedRoot G y)
    (onS : On K (outside G y)) (tf : TF K) (ind : Alpha K (outside G y) 12) :
    Root.fee ≤ 1000 * edges K + 100 * vol K (users G y) := by
  have mem (D : Domain) (t : Int × Int) (ht : t ∈ labels K D) : t ∈ Root.table := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact table_pair (le_twelve onS tf ind x)
  have a := Root.comparison (labels K (users G y)) (labels K (others G y)) (edges K)
    (by rw [labels,List.length_map,size_vertices,r.sizes.2.1])
    (by rw [labels,List.length_map,size_vertices,r.sizes.2.2.1])
    (fun t h => (List.mem_append.mp h).elim (mem _ t) (mem _ t))
    (degree_sum r onS) (by rw [both_lists r]; exact neighbourhood ram onS r.sizes.1 tf ind)
  rw [sum_labels] at a
  exact a

theorem colour_fee (ram : Ramsey11) (r : MixedRoot G y) {c : Colour}
    (good : Good (inherited G y) c) (b : Bool) :
    Root.fee ≤ 1000 * edges (keep G y c good b) + 100 * vol (keep G y c good b) (users G y) :=
  apply_comparison ram r (keep_on good b) (keep_tf good b) (keep_alpha good b r.cap)

end
end Erdos151.Order67.Host38
