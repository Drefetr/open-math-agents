import Order67G11PureTwelvePairs

/-! Two parts of an octahedron consume three units of anchor defect.
Any anchor paying for two different pairs of parts would see a triangle. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x a b c d w : V}

private theorem split_pair {u v : V} (ab : ¬ G.Adj a b)
    (hu : u ∈ ({a,b} : Finset V)) (hv : v ∈ ({a,b} : Finset V)) : ¬ G.Adj u v := by
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact fun h => h.ne rfl
  · exact ab
  · exact fun h => ab h.symm
  · exact fun h => h.ne rfl

private theorem cross {T : Finset V} (ab : ¬ G.Adj a b)
    (h : ∃ u ∈ ({c,a,b} : Finset V), ∃ v ∈ ({c,a,b} : Finset V),
      G.Adj u v ∧ u ∈ T ∧ v ∈ T) : c ∈ T ∧ (a ∈ T ∨ b ∈ T) := by
  obtain ⟨u,hu,v,hv,uv,ut,vt⟩ := h
  rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
  · exact (uv.ne rfl).elim
  · refine ⟨ut,?_⟩
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl <;> simp [vt]
  · refine ⟨vt,?_⟩
    simp only [mem_insert,mem_singleton] at hu'
    rcases hu' with rfl|rfl <;> simp [ut]
  · exact (split_pair ab hu' hv' uv).elim

private theorem octa_support (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (deg : G.degree x = 11)
    (ha : a ∈ Z G x) (hc : c ∈ Z G x) (hd : d ∈ Z G x)
    (cd : ¬ G.Adj c d) (ne : c ≠ d) (ac : G.Adj a c) (ad : G.Adj a d)
    (wa : G.Adj w a) (wc : G.Adj w c) (wd : G.Adj w d) :
    ∃ y ∈ S G x, a ∈ J G x y ∧ (c ∈ J G x y ∨ d ∈ J G x y) := by
  let T : Finset V := {a,c,d}
  have size : T.card = 3 := card_eq_three.mpr ⟨a,c,d,ac.ne,ad.ne,ne,rfl⟩
  have sub : T ⊆ Z G x := insert_subset ha (insert_subset hc (singleton_subset_iff.mpr hd))
  have near (i) (hi : i ∈ T) : G.Adj w i := by
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have free : TriangleFree G T := by
    rintro u hu v hv z hz ⟨uv,uz,vz⟩
    rcases mem_insert.mp hu with rfl|hu'
    · exact split_pair cd ((mem_insert.mp hv).resolve_left uv.ne.symm)
        ((mem_insert.mp hz).resolve_left uz.ne.symm) vz
    rcases mem_insert.mp hv with rfl|hv'
    · exact split_pair cd hu' ((mem_insert.mp hz).resolve_left vz.ne.symm) uz
    · exact split_pair cd hu' hv' uv
  obtain ⟨y,hy,pair⟩ := support_Z pure cap sub (by rw [r,deg,size]) free
    (fun i hi j hj h => h.2 ⟨w,near i hi,near j hj⟩)
  exact ⟨y,hy,cross cd pair⟩

private def meets (T : Finset V) (a b : V) : Prop := a ∈ T ∨ b ∈ T

private noncomputable def bill (G : SimpleGraph V) (x a b c d y : V) : Nat :=
  if meets (J G x y) a b ∧ meets (J G x y) c d then m G x y else 0

private theorem part_price (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (ab : ¬ G.Adj a b) (ne : a ≠ b)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d)
    (ha : ∃ y ∈ S G x, a ∈ J G x y ∧ (c ∈ J G x y ∨ d ∈ J G x y))
    (hb : ∃ y ∈ S G x, b ∈ J G x y ∧ (c ∈ J G x y ∨ d ∈ J G x y)) :
    3 ≤ ∑ i ∈ S G x, bill G x a b c d i := by
  let f := bill G x a b c d
  have charge {i : V} (hi : i ∈ S G x)
      (aa : meets (J G x i) a b) (cc : meets (J G x i) c d) :
      f i = m G x i ∧ 1 ≤ f i := by
    have eq : f i = m G x i := if_pos ⟨aa,cc⟩
    refine ⟨eq,?_⟩
    rw [eq]
    rcases aa with h|h <;> exact defect_of_member h4 pure cap hi h
  obtain ⟨y,hy,ay,cy⟩ := ha
  obtain ⟨ey,py⟩ := charge hy (Or.inl ay) cy
  rw [← add_sum_erase _ f hy]
  by_cases by' : b ∈ J G x y
  · have high : 2 ≤ m G x y := by
      by_contra! low
      obtain ⟨_,_,u,hu,v,hv,uv,_⟩ := support_J h4 pure cap hy
        (insert_subset ay (singleton_subset_iff.mpr by'))
        (by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩]; omega)
      exact split_pair ab hu hv uv
    by_cases large : 3 ≤ m G x y
    · omega
    have extra {v : V} (hv : v ∈ J G x y) (sel : v = c ∨ v = d) :
        1 ≤ ∑ i ∈ (S G x).erase y, f i := by
      have va : v ≠ a := by
        rcases sel with rfl|rfl
        · exact ac.ne.symm
        · exact ad.ne.symm
      have vb : v ≠ b := by
        rcases sel with rfl|rfl
        · exact bc.ne.symm
        · exact bd.ne.symm
      obtain ⟨z,hz,pair⟩ := support_J h4 pure cap hy
        (insert_subset hv (insert_subset ay (singleton_subset_iff.mpr by')))
        (by rw [card_eq_three.mpr ⟨v,a,b,va,vb,ne,rfl⟩]; omega)
      obtain ⟨vz,az⟩ := cross ab pair
      have cz : meets (J G x z) c d := by
        rcases sel with rfl|rfl
        · exact Or.inl vz
        · exact Or.inr vz
      exact (charge (mem_of_mem_erase hz) az cz).2.trans
        (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hz)
    have : 1 ≤ ∑ i ∈ (S G x).erase y, f i := by
      rcases cy with h|h
      · exact extra h (Or.inl rfl)
      · exact extra h (Or.inr rfl)
    omega
  obtain ⟨z,hz,bz,cz⟩ := hb
  have hz' : z ∈ (S G x).erase y := mem_erase.mpr ⟨fun e => by' (e ▸ bz),hz⟩
  obtain ⟨ez,pz⟩ := charge hz (Or.inr bz) cz
  rw [← add_sum_erase _ f hz']
  by_cases large : 2 ≤ m G x z
  · omega
  have extra {v : V} (hv : v ∈ J G x z) (sel : v = c ∨ v = d) (bv : b ≠ v) :
      1 ≤ ∑ i ∈ ((S G x).erase y).erase z, f i := by
    obtain ⟨k,hk,u,hu,w,hw,uw,uk,wk⟩ := support_J h4 pure cap hz
      (insert_subset bz (singleton_subset_iff.mpr hv))
      (by rw [card_eq_two.mpr ⟨b,v,bv,rfl⟩]; omega)
    have both : b ∈ J G x k ∧ v ∈ J G x k := by
      simp only [mem_insert,mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
      · exact (uw.ne rfl).elim
      · exact ⟨uk,wk⟩
      · exact ⟨wk,uk⟩
      · exact (uw.ne rfl).elim
    obtain ⟨diff,mem⟩ := mem_erase.mp hk
    have ck : meets (J G x k) c d := by
      rcases sel with rfl|rfl
      · exact Or.inl both.2
      · exact Or.inr both.2
    exact (charge mem (Or.inr both.1) ck).2.trans (single_le_sum (f:=f)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨diff,mem_erase.mpr
        ⟨fun e => by' (e ▸ both.1),mem⟩⟩))
  have : 1 ≤ ∑ i ∈ ((S G x).erase y).erase z, f i := by
    rcases cz with h|h
    · exact extra h (Or.inl rfl) bc.ne
    · exact extra h (Or.inr rfl) bd.ne
  omega

theorem octa_bound (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (p : Fin 6 ↪ V) (hz : ∀ i, p i ∈ Z G x)
    (hadj : ∀ i j : Fin 6, G.Adj (p i) (p j) ↔ i.val / 2 ≠ j.val / 2) :
    9 ≤ ∑ y ∈ S G x, m G x y := by
  have price (i j k l r : Fin 6)
      (ij : i ≠ j) (kl : k ≠ l)
      (eq : i.val/2 = j.val/2) (eq' : k.val/2 = l.val/2)
      (diff : i.val/2 ≠ k.val/2) (ri : r.val/2 ≠ i.val/2) (rk : r.val/2 ≠ k.val/2) :
      3 ≤ ∑ y ∈ S G x, bill G x (p i) (p j) (p k) (p l) y := by
    refine part_price h4 pure cap (fun h => (hadj _ _).mp h eq) (p.injective.ne ij)
      ((hadj _ _).mpr diff) ((hadj _ _).mpr (by omega))
      ((hadj _ _).mpr (by omega)) ((hadj _ _).mpr (by omega)) ?_ ?_
    · exact octa_support pure cap d (hz i) (hz k) (hz l)
        (fun h => (hadj _ _).mp h eq') (p.injective.ne kl)
        ((hadj _ _).mpr diff) ((hadj _ _).mpr (by omega))
        ((hadj r i).mpr ri) ((hadj _ _).mpr rk) ((hadj _ _).mpr (by omega))
    · exact octa_support pure cap d (hz j) (hz k) (hz l)
        (fun h => (hadj _ _).mp h eq') (p.injective.ne kl)
        ((hadj _ _).mpr (by omega)) ((hadj _ _).mpr (by omega))
        ((hadj r j).mpr (by omega)) ((hadj _ _).mpr rk) ((hadj _ _).mpr (by omega))
  have bound (y : V) :
      bill G x (p 0) (p 1) (p 2) (p 3) y + bill G x (p 0) (p 1) (p 4) (p 5) y +
        bill G x (p 2) (p 3) (p 4) (p 5) y ≤ m G x y := by
    have no (a : meets (J G x y) (p 0) (p 1)) (b : meets (J G x y) (p 2) (p 3))
        (c : meets (J G x y) (p 4) (p 5)) : False := by
      rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
        exact free_J G x y h4 _ a _ b _ c
          ⟨(hadj _ _).mpr (by decide),(hadj _ _).mpr (by decide),(hadj _ _).mpr (by decide)⟩
    unfold bill
    by_cases h : meets (J G x y) (p 0) (p 1)
    · by_cases k : meets (J G x y) (p 2) (p 3)
      · have miss : ¬ meets (J G x y) (p 4) (p 5) := no h k
        simp [h,k,miss]
      · simp [h,k]; split <;> omega
    · simp [h]; split <;> omega
  have all := sum_le_sum (s:=S G x) fun y _ => bound y
  rw [sum_add_distrib,sum_add_distrib] at all
  have ab := price 0 1 2 3 4 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have ac := price 0 1 4 5 2 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have bc := price 2 3 4 5 0 (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  omega

#print axioms octa_bound
end Erdos151.Order67.G11.PureAnchor
