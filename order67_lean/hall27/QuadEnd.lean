import order67_lean.hall27.Seven

/-! A forced pair of singleton contacts inside a quad.
The third position shares a singleton with one of the first two. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

theorem quad_end {F : Host} {W Q : Set67} {w a b p r : V}
    (tf : ∀ i j k, ¬ Tri F i j k) (alpha : SmallAlpha F W 3) (four : count Q = 4)
    (ext : ∀ C U : Set67, (∀ i, C i → Q i) → (∀ i, U i → W i) →
      Independent F U → avoids F C U → count C + count U ≤ 4)
    (_ww : W w) (_wa : W a) (wb : W b) (qp : Q p) (qr : Q r) (pr : p ≠ r)
    (w_b : ¬ F.adj w b) (b_a : ¬ F.adj b a) (_w_a : F.adj w a)
    (deg : into F W w = 3) (bp : ¬ F.adj b p) (br : ¬ F.adj b r)
    (rest : ∀ i, L F W w i → i ≠ a → ¬ F.adj i p ∧ ¬ F.adj i r ∧
      ∃ q, Q q ∧ q ≠ p ∧ q ≠ r ∧ ¬ F.adj i q) : False := by
  let N := L F W w
  have n : count N = 3 := deg
  have meet (v) (wv : W v) : ∃ q, Q q ∧ F.adj v q := by
    apply Classical.byContradiction
    intro no
    have t := ext Q (fun i => i = v) (fun _ e => e) (fun _ e => e.symm ▸ wv)
      (by rintro _ _ rfl rfl; exact F.loopless _)
      (by rintro q _ h rfl e; exact no ⟨q,h,F.symm e⟩)
    rw [count_singleton] at t
    omega
  have adj : ∃ i, N i ∧ F.adj b i := by
    apply Classical.byContradiction
    intro no
    let U := fun i => i = b ∨ N i
    have low := count_lt (S := N) (T := U) (v := b) (fun _ e => .inr e)
      (.inl rfl) (fun e => w_b e.2)
    have hi := alpha U (fun i e => e.elim (fun h => h.symm ▸ wb) (fun h => h.1))
      (by
        rintro i j (rfl|ni) (rfl|nj)
        · exact F.loopless _
        · exact fun e => no ⟨j,nj,e⟩
        · exact fun e => no ⟨i,ni,F.symm e⟩
        · exact fun e => tf w i j ⟨ni.2,e,F.symm nj.2⟩)
    omega
  obtain ⟨i,ni,bi⟩ := adj
  have ia : i ≠ a := fun e => b_a (e ▸ bi)
  have next : ∃ j, N j ∧ j ≠ i ∧ j ≠ a := by
    apply Classical.byContradiction
    intro no
    have bd := count_cover_le (S := fun t => t = i) (T := fun t => t = a)
      (U := N) (fun t nt => (Classical.em (t = i)).imp_right fun ne =>
        Classical.byContradiction fun na => no ⟨t,nt,ne,na⟩)
    rw [count_singleton,count_singleton] at bd
    omega
  obtain ⟨j,nj,ji,ja⟩ := next
  let R := fun q => Q q ∧ q ≠ p ∧ q ≠ r
  have two : count R ≤ 2 := by
    let P := fun q => q = p ∨ q = r
    have both := count_lt (S := fun q => q = p) (T := P) (v := r)
      (fun _ e => .inl e) (.inr rfl) (Ne.symm pr)
    rw [count_singleton] at both
    have bd := count_disjoint_le (S := R) (T := P) (U := Q)
      (fun _ e => e.1) (fun _ e => e.elim (fun h => h.symm ▸ qp) (fun h => h.symm ▸ qr))
      (fun _ e u => u.elim e.2.1 e.2.2)
    omega
  have sole (v q) (vp : ¬ F.adj v p) (vr : ¬ F.adj v r)
      (rq : R q) (vq : ¬ F.adj v q) : into F Q v ≤ 1 := by
    have lt : into F Q v < count R := count_lt (v := q)
      (fun _ t => ⟨t.1,fun e => vp (e ▸ t.2),fun e => vr (e ▸ t.2)⟩) rq
      (fun t => vq t.2)
    omega
  obtain ⟨ip,ir,q,qQ,qP,qR,iq⟩ := rest i ni ia
  obtain ⟨jp,jr,u,uQ,uP,uR,ju⟩ := rest j nj ja
  have si := sole i q ip ir ⟨qQ,qP,qR⟩ iq
  have sj := sole j u jp jr ⟨uQ,uP,uR⟩ ju
  obtain ⟨s,qs,is⟩ := meet i ni.1
  have rs : R s := ⟨qs,fun e => ip (e ▸ is),fun e => ir (e ▸ is)⟩
  have sb := sole b s bp br rs (fun e => tf b i s ⟨bi,is,F.symm e⟩)
  obtain ⟨t,qt,bt⟩ := meet b wb
  have rt : R t := ⟨qt,fun e => bp (e ▸ bt),fun e => br (e ▸ bt)⟩
  have st : s ≠ t := fun e => tf b i t ⟨bi,e ▸ is,F.symm bt⟩
  obtain ⟨v,qv,jv⟩ := meet j nj.1
  have rv : R v := ⟨qv,fun e => jp (e ▸ jv),fun e => jr (e ▸ jv)⟩
  have diff (x) (wx : W x) (jx : j ≠ x) (sx : into F Q x ≤ 1) (xv : F.adj x v) : False := by
    let C := fun q => Q q ∧ q ≠ v
    let U := fun y => y = j ∨ y = x
    have big := count_cover_le (S := C) (T := fun q => q = v) (U := Q)
      (fun _ h => (Classical.em (_ = v)).symm.imp_left fun ne => ⟨h,ne⟩)
    have low := count_lt (S := fun y => y = j) (T := U) (v := x)
      (fun _ e => .inl e) (.inr rfl) (Ne.symm jx)
    rw [count_singleton] at big low
    have upper := ext C U (fun _ e => e.1)
      (fun _ e => e.elim (fun h => h.symm ▸ nj.1) (fun h => h.symm ▸ wx))
      (by
        rintro y z (rfl|rfl) (rfl|rfl)
        · exact F.loopless _
        · exact fun e => tf _ _ _ ⟨e,xv,F.symm jv⟩
        · exact fun e => tf _ _ _ ⟨e,jv,F.symm xv⟩
        · exact F.loopless _)
      (by
        rintro y z hy (rfl|rfl) e
        · exact hy.2 (one (A := L F Q _) sj ⟨hy.1,F.symm e⟩ ⟨qv,jv⟩)
        · exact hy.2 (one (A := L F Q _) sx ⟨hy.1,F.symm e⟩ ⟨qv,xv⟩))
    omega
  have vs : v ≠ s := fun e => diff i ni.1 ji si (e.symm ▸ is)
  have jb : j ≠ b := fun e => w_b (e ▸ nj.2)
  have vt : v ≠ t := fun e => diff b wb jb sb (e.symm ▸ bt)
  have small := count_lt (S := fun q => q = s ∨ q = t) (T := R) (v := v)
    (fun _ e => e.elim (fun h => h.symm ▸ rs) (fun h => h.symm ▸ rt)) rv
    (fun e => e.elim vs vt)
  have pair := count_lt (S := fun q => q = s) (T := fun q => q = s ∨ q = t) (v := t)
    (fun _ e => .inl e) (.inr rfl) (Ne.symm st)
  rw [count_singleton] at pair
  omega

end Erdos151.Order67.LocalHall
