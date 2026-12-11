import Order67PEmptyEightBareSinglesK6Rows

/-! Naming the other two double centres and their four leaves. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem zero_pair_named_remaining_doubles
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {A D E x a d e : Fin 67}
    (hUH : U ⊆ H) (hH : H.card = 13) (hU : U.card = 8)
    (hOne : ∀ u ∈ U, bareContacts G H u = 1)
    (hNo : ∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) :
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    A ∈ X → D ∈ X → E ∈ X → A ≠ D → A ≠ E → D ≠ E →
    x ∈ F A → a ∈ F A → d ∈ F D → e ∈ F E → x ≠ a →
    (∀ p ∈ X, p ≠ D → p ≠ E → bareContacts G U p = 2) →
    ∃ B C b₁ b₂ c₁ c₂ : Fin 67,
      X = {A,B,C,D,E} ∧ ([A,B,C,D,E] : List (Fin 67)).Nodup ∧
      U = {x,a,d,e,b₁,b₂,c₁,c₂} ∧
      ({x,a,b₁,b₂} : Finset (Fin 67)).card = 4 ∧
      ({x,a,c₁,c₂} : Finset (Fin 67)).card = 4 ∧
      ({x,a,d,e} : Finset (Fin 67)).card = 4 ∧
      (∀ z ∈ ({b₁,b₂,c₁,c₂} : Finset (Fin 67)), z ≠ d ∧ z ≠ a ∧ z ≠ e ∧ z ≠ x) ∧
      Bare G B b₁ ∧ Bare G B b₂ ∧ Bare G C c₁ ∧ Bare G C c₂ := by
  intro X F hA hD hE hAD hAE hDE hx ha hd he hxa hDouble
  let K := ((X.erase D).erase E).erase A
  have hX : X.card = 5 := by rw [card_sdiff_of_subset hUH,hH,hU]
  have hE' : E ∈ X.erase D := mem_erase.mpr ⟨hDE.symm,hE⟩
  have hA' : A ∈ (X.erase D).erase E := mem_erase.mpr ⟨hAE,mem_erase.mpr ⟨hAD,hA⟩⟩
  have hK : K.card = 2 := by rw [card_erase_of_mem hA',card_erase_of_mem hE',card_erase_of_mem hD,hX]
  obtain ⟨B,C,hBC,hPair⟩ := card_eq_two.mp hK
  have hB' : B ∈ K := hPair.symm ▸ by simp
  have hC' : C ∈ K := hPair.symm ▸ by simp
  have hKRows (p : Fin 67) (hp : p ∈ K) : p ∈ X ∧ p ≠ A ∧ p ≠ D ∧ p ≠ E := by
    obtain ⟨hpA,hp'⟩ := mem_erase.mp hp
    obtain ⟨hpE,hp''⟩ := mem_erase.mp hp'
    obtain ⟨hpD,hpX⟩ := mem_erase.mp hp''
    exact ⟨hpX,hpA,hpD,hpE⟩
  obtain ⟨hB,hBA,hBD,hBE⟩ := hKRows B hB'
  obtain ⟨hC,hCA,hCD,hCE⟩ := hKRows C hC'
  have hXB : X = {A,B,C,D,E} := by
    have hSub : ({A,B,C,D,E} : Finset (Fin 67)) ⊆ X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hCard : ({A,B,C,D,E} : Finset (Fin 67)).card = 5 := by
      rw [card_insert_of_notMem (by simp [hBA.symm,hCA.symm,hAD,hAE]),
        card_insert_of_notMem (by simp [hBC,hBD,hBE]),
        card_insert_of_notMem (by simp [hCD,hCE]),card_pair hDE]
    exact (eq_of_subset_of_card_le hSub (by rw [hCard,hX])).symm
  have hCenterNodup : ([A,B,C,D,E] : List (Fin 67)).Nodup := by
    simp [hBA.symm,hCA.symm,hAD,hAE,hBC,hBD,hBE,hCD,hCE,hDE]
  obtain ⟨b₁,b₂,hbne,hFB⟩ := card_eq_two.mp (show (F B).card = 2 from hDouble B hB hBD hBE)
  obtain ⟨c₁,c₂,hcne,hFC⟩ := card_eq_two.mp (show (F C).card = 2 from hDouble C hC hCD hCE)
  have hb₁ : b₁ ∈ F B := hFB.symm ▸ by simp
  have hb₂ : b₂ ∈ F B := hFB.symm ▸ by simp
  have hc₁ : c₁ ∈ F C := hFC.symm ▸ by simp
  have hc₂ : c₂ ∈ F C := hFC.symm ▸ by simp
  have hFU (p y : Fin 67) (h : y ∈ F p) : y ∈ U := (mem_filter.mp h).1
  have hBare (p y : Fin 67) (h : y ∈ F p) : Bare G p y := (mem_filter.mp h).2
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hNe {s t i j : Fin 67} (hs : s ∈ X) (ht : t ∈ X) (hst : s ≠ t)
      (hi : i ∈ F s) (hj : j ∈ F t) : i ≠ j := by
    intro h
    subst j
    obtain ⟨w,_,hRow,_⟩ := noP_eight_zero_pair_leaf_row hUH hOne hNo (hFU s i hi)
    have hmem₁ : s ∈ H.filter (Bare G i) := mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hSym (hBare s i hi)⟩
    have hmem₂ : t ∈ H.filter (Bare G i) := mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hSym (hBare t i hj)⟩
    rw [hRow] at hmem₁ hmem₂
    exact hst ((mem_singleton.mp hmem₁).trans (mem_singleton.mp hmem₂).symm)
  have hn_x_a : x ≠ a := hxa
  have hn_x_d : x ≠ d := hNe hA hD hAD hx hd
  have hn_x_e : x ≠ e := hNe hA hE hAE hx he
  have hn_x_b₁ : x ≠ b₁ := hNe hA hB hBA.symm hx hb₁
  have hn_x_b₂ : x ≠ b₂ := hNe hA hB hBA.symm hx hb₂
  have hn_x_c₁ : x ≠ c₁ := hNe hA hC hCA.symm hx hc₁
  have hn_x_c₂ : x ≠ c₂ := hNe hA hC hCA.symm hx hc₂
  have hn_a_d : a ≠ d := hNe hA hD hAD ha hd
  have hn_a_e : a ≠ e := hNe hA hE hAE ha he
  have hn_a_b₁ : a ≠ b₁ := hNe hA hB hBA.symm ha hb₁
  have hn_a_b₂ : a ≠ b₂ := hNe hA hB hBA.symm ha hb₂
  have hn_a_c₁ : a ≠ c₁ := hNe hA hC hCA.symm ha hc₁
  have hn_a_c₂ : a ≠ c₂ := hNe hA hC hCA.symm ha hc₂
  have hn_d_e : d ≠ e := hNe hD hE hDE hd he
  have hn_d_b₁ : d ≠ b₁ := hNe hD hB hBD.symm hd hb₁
  have hn_d_b₂ : d ≠ b₂ := hNe hD hB hBD.symm hd hb₂
  have hn_d_c₁ : d ≠ c₁ := hNe hD hC hCD.symm hd hc₁
  have hn_d_c₂ : d ≠ c₂ := hNe hD hC hCD.symm hd hc₂
  have hn_e_b₁ : e ≠ b₁ := hNe hE hB hBE.symm he hb₁
  have hn_e_b₂ : e ≠ b₂ := hNe hE hB hBE.symm he hb₂
  have hn_e_c₁ : e ≠ c₁ := hNe hE hC hCE.symm he hc₁
  have hn_e_c₂ : e ≠ c₂ := hNe hE hC hCE.symm he hc₂
  have hn_b₁_b₂ : b₁ ≠ b₂ := hbne
  have hn_b₁_c₁ : b₁ ≠ c₁ := hNe hB hC hBC hb₁ hc₁
  have hn_b₁_c₂ : b₁ ≠ c₂ := hNe hB hC hBC hb₁ hc₂
  have hn_b₂_c₁ : b₂ ≠ c₁ := hNe hB hC hBC hb₂ hc₁
  have hn_b₂_c₂ : b₂ ≠ c₂ := hNe hB hC hBC hb₂ hc₂
  have hn_c₁_c₂ : c₁ ≠ c₂ := hcne
  have hAllCard : ({x,a,d,e,b₁,b₂,c₁,c₂} : Finset (Fin 67)).card = 8 := by
    rw [card_insert_of_notMem (by simp [hn_x_a,hn_x_d,hn_x_e,hn_x_b₁,hn_x_b₂,hn_x_c₁,hn_x_c₂]),
      card_insert_of_notMem (by simp [hn_a_d,hn_a_e,hn_a_b₁,hn_a_b₂,hn_a_c₁,hn_a_c₂]),
      card_insert_of_notMem (by simp [hn_d_e,hn_d_b₁,hn_d_b₂,hn_d_c₁,hn_d_c₂]),
      card_insert_of_notMem (by simp [hn_e_b₁,hn_e_b₂,hn_e_c₁,hn_e_c₂]),
      card_insert_of_notMem (by simp [hn_b₁_b₂,hn_b₁_c₁,hn_b₁_c₂]),
      card_insert_of_notMem (by simp [hn_b₂_c₁,hn_b₂_c₂]),card_pair hn_c₁_c₂]
  have hCoreB : ({x,a,b₁,b₂} : Finset (Fin 67)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hn_x_a,hn_x_b₁,hn_x_b₂]),
      card_insert_of_notMem (by simp [hn_a_b₁,hn_a_b₂]),card_pair hn_b₁_b₂]
  have hCoreC : ({x,a,c₁,c₂} : Finset (Fin 67)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hn_x_a,hn_x_c₁,hn_x_c₂]),
      card_insert_of_notMem (by simp [hn_a_c₁,hn_a_c₂]),card_pair hn_c₁_c₂]
  have hCoreD : ({x,a,d,e} : Finset (Fin 67)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hn_x_a,hn_x_d,hn_x_e]),
      card_insert_of_notMem (by simp [hn_a_d,hn_a_e]),card_pair hn_d_e]
  have hAll : U = {x,a,d,e,b₁,b₂,c₁,c₂} := by
    have hs : ({x,a,d,e,b₁,b₂,c₁,c₂} : Finset (Fin 67)) ⊆ U := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with h | h | h | h | h | h | h | h <;> subst z
      exacts [hFU A x hx,hFU A a ha,hFU D d hd,hFU E e he,
        hFU B b₁ hb₁,hFU B b₂ hb₂,hFU C c₁ hc₁,hFU C c₂ hc₂]
    exact (eq_of_subset_of_card_le hs (by rw [hAllCard,hU])).symm
  refine ⟨B,C,b₁,b₂,c₁,c₂,hXB,hCenterNodup,hAll,hCoreB,hCoreC,hCoreD,?_,
    hBare B b₁ hb₁,hBare B b₂ hb₂,hBare C c₁ hc₁,hBare C c₂ hc₂⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with h | h | h | h <;> subst z
  exacts [⟨hn_d_b₁.symm,hn_a_b₁.symm,hn_e_b₁.symm,hn_x_b₁.symm⟩,
    ⟨hn_d_b₂.symm,hn_a_b₂.symm,hn_e_b₂.symm,hn_x_b₂.symm⟩,
    ⟨hn_d_c₁.symm,hn_a_c₁.symm,hn_e_c₁.symm,hn_x_c₁.symm⟩,
    ⟨hn_d_c₂.symm,hn_a_c₂.symm,hn_e_c₂.symm,hn_x_c₂.symm⟩]

#print axioms zero_pair_named_remaining_doubles
end Erdos151.Order67.ThirteenHighThirteen
