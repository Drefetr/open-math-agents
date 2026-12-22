import Order67G11CoreDiamondPorts

/-! Realize one centre or leaf row in the original graph. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {x y z w : Fin n} {O : Fin n → Prop}

theorem pin_range {L : List V} {a i : V} {k u : Nat}
    (h : (i,u) ∈ pins L a k) : k ≤ u ∧ u < k+2 := by
  rw [(pin_info h).2]
  split <;> omega

theorem unique_join {P Q : List Pin} (p : Unique P) (q : Unique Q)
    (sep : ∀ i j k, (i,k) ∈ P → (j,k) ∈ Q → False) : Unique (P ++ Q) := by
  intro i j k hi hj
  rcases List.mem_append.mp hi with u|u <;> rcases List.mem_append.mp hj with v|v
  · exact p _ _ _ u v
  · exact (sep _ _ _ u v).elim
  · exact (sep _ _ _ v u).elim
  · exact q _ _ _ u v

theorem unique_zero {L : List V} (le : L.toFinset.card ≤ 1) :
    Unique (L.map (fun t => (t,0))) := by
  intro i j k hi hj
  obtain ⟨u,hu,h⟩ := List.mem_map.mp hi
  obtain ⟨v,hv,g⟩ := List.mem_map.mp hj
  cases h
  cases g
  exact card_le_one.mp le _ (List.mem_toFinset.mpr hu) _ (List.mem_toFinset.mpr hv)

theorem actual_shape {bank : List Nat} (hbank : bankOK bank = true)
    {A : List (List Nat)} {D : List V} {P : List Pin} {i j : V} {k r : Nat}
    {ch : Chart Q x 8} (ext : Exterior ch D O)
    (pi : Unique P) (bound : ∀ u t, (u,t) ∈ P → t < k)
    (li : (ports (R ch) D i).toFinset.card ≤ 2)
    (lj : (ports (R ch) D j).toFinset.card ≤ 2)
    (c : Fin n → Fin n → Bool) (sym : ∀ u v, c u v = c v u)
    (good : shape bank A (R ch) D P i j k r = true) :
    ∃ L ∈ A, ∀ a ∈ L, ∃ f, Fan Q O x c f ∧
      (∀ t m, (t,m) ∈ P → f (ch.f t) = bit a m) ∧
      Tracks (common Q O x (ch.f i)) f k a ∧ Tracks (common Q O x (ch.f j)) f (k+2) a := by
  let I := ports (R ch) D i
  let J := ports (R ch) D j
  obtain ⟨s,hs,fs⟩ := pin_choice ext i k
  obtain ⟨t,ht,ft⟩ := pin_choice ext j (k+2)
  let U := P ++ pins I s k ++ pins J t (k+2)
  have uniq : Unique U := by
    apply unique_join (unique_join pi (pin_unique li hs k) ?_) (pin_unique lj ht (k+2))
    · intro u v m h g
      have e := pin_range g
      rcases List.mem_append.mp h with h|h
      · have := bound u m h; omega
      · have := pin_range h; omega
    · intro u v m h g
      have := bound u m h
      have := pin_range g
      omega
  have ok := Bool.and_eq_true_iff.mp good
  have recov := List.all_eq_true.mp (List.all_eq_true.mp ok.2 s hs) t ht
  have irr (i) : R ch i i = false := Bool.eq_false_iff.mpr
    (fun e => (at_R.mp e).ne rfl)
  have comm (i j) : R ch i j = R ch j i := Bool.eq_iff_iff.mpr
    ⟨fun e => at_R.mpr (at_R.mp e).symm,fun e => at_R.mpr (at_R.mp e).symm⟩
  obtain ⟨L,hL,get⟩ := at_covered (A := R ch) (B := D) (r := r) (Z := A)
    hbank uniq (fun u v => c (ch.f u) (ch.f v)) (fun _ _ => sym _ _) irr comm
    (of_decide_eq_true ok.1) recov
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨m,on,atPin⟩ := get a ha
  let f (v) := bit m (Function.invFun ch.f v).val
  have value (u) : f (ch.f u) = bit m u.val := by
    simp [f,Function.leftInverse_invFun ch.inj u]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro u v ou ov xu xv uv
    obtain ⟨b,rfl⟩ := ch.onto u xu
    obtain ⟨d,rfl⟩ := ch.onto v xv
    rw [value,value]
    exact on b d ((ext b).mpr ou) ((ext d).mpr ov) (at_R.mpr uv)
  · intro b u pin
    exact (value b).trans (atPin b u (List.mem_append_left _ (List.mem_append_left _ pin)))
  · intro v hv
    rw [← port_image ext i] at hv ⊢
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have pin := fs b (List.mem_toFinset.mp hb)
    rw [← port_image ext i] at pin
    exact (value b).trans (atPin _ _ (List.mem_append_left _ (List.mem_append_right _ pin)))
  · intro v hv
    rw [← port_image ext j] at hv ⊢
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have pin := ft b (List.mem_toFinset.mp hb)
    rw [← port_image ext j] at pin
    exact (value b).trans (atPin _ _ (List.mem_append_right _ pin))

#print axioms actual_shape
end Erdos151.Order67.G11Core.Diamond
