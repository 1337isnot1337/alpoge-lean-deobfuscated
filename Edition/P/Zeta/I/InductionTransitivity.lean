/- Reading edition
Proves induction of functions is linear and transitive through an intermediate subgroup,
identifying the image subgroup, and deduces virtual induced combinations are closed
under induction. No conjugation invariance is assumed. The names inducedFunction_linear
and inducedFunction_trans state facts about inducedFunction2. The suffix is dropped in
those two names.
-/

module

public import P.Zeta.I.InducedCharacterPredicates

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module

namespace InductionTrans

variable {G : Type*} [Group G] [Fintype G]

noncomputable def mapSubgroupEquiv (H : Subgroup G) (K : Subgroup H) : K ≃* K.map H.subtype :=
  K.equivMapOfInjective H.subtype H.subtype_injective

theorem mapSubgroupEquiv_coe (H : Subgroup G) (K : Subgroup H) (w : K) :
    ((mapSubgroupEquiv H K w : K.map H.subtype) : G) = ((w : H) : G) := by
  first
    | rfl
    | simp [mapEquiv, Subgroup.coe_equivMapOfInjective_apply]

theorem inducedFunction_linear (H : Subgroup G) {ι : Type*} [Fintype ι] (c : ι → ℂ) (u : ι → H → ℂ)
    (g : G) : inducedFunction2 H (fun h => ∑ i, c i * u i h) g = ∑ i, c i * inducedFunction2 H (u i) g := by
  unfold inducedFunction2
  have hx : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then ∑ i, c i * u i ⟨x⁻¹ * g * x, h⟩ else 0) =
      ∑ i, c i * (if h : x⁻¹ * g * x ∈ H then u i ⟨x⁻¹ * g * x, h⟩ else 0) := by
    intro x
    split_ifs <;> simp
  simp_rw [hx, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem inducedFunction_trans (H : Subgroup G) (K : Subgroup H) (φ : K → ℂ) (g : G) :
    inducedFunction2 H (inducedFunction2 K φ) g =
      inducedFunction2 (K.map H.subtype) (fun z => φ ((mapSubgroupEquiv H K).symm z)) g := by
  let F : G → ℂ := fun z =>
    if h : z ∈ K.map H.subtype then φ ((mapSubgroupEquiv H K).symm ⟨z, h⟩) else 0
  have hMemMap : ∀ {z : G}, z ∈ K.map H.subtype → z ∈ H := by
    intro z hz
    obtain ⟨w, -, rfl⟩ := Subgroup.mem_map.mp hz
    exact w.2
  have hinner : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then inducedFunction2 K φ ⟨x⁻¹ * g * x, h⟩ else 0) =
      (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    intro x
    by_cases h : x⁻¹ * g * x ∈ H
    · rw [dif_pos h]
      unfold inducedFunction2
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have hConj : ((y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y : H) : G) = (x * y)⁻¹ * g * (x * y) := by
        show (y : G)⁻¹ * (x⁻¹ * g * x) * y = (x * y)⁻¹ * g * (x * y)
        group
      by_cases hk : y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y ∈ K
      · have hm : (x * y)⁻¹ * g * (x * y) ∈ K.map H.subtype := by
          rw [← hConj]
          exact Subgroup.mem_map_of_mem _ hk
        rw [dif_pos hk]
        simp only [F, dif_pos hm]
        congr 1
        rw [eq_comm, MulEquiv.symm_apply_eq]
        apply Subtype.ext
        rw [mapSubgroupEquiv_coe]
        exact hConj.symm
      · have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          rw [← hConj]
          intro hm'
          exact hk ((Subgroup.mem_map_iff_mem H.subtype_injective).mp hm')
        rw [dif_neg hk]
        simp only [F, dif_neg hm]
    · rw [dif_neg h]
      have hz : ∀ y : H, F ((x * y)⁻¹ * g * (x * y)) = 0 := by
        intro y
        have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          intro hm'
          apply h
          have hconj : x⁻¹ * g * x = (y : G) * ((x * y)⁻¹ * g * (x * y)) * (y : G)⁻¹ := by
            group
          rw [hconj]
          exact H.mul_mem (H.mul_mem y.2 (hMemMap hm')) (H.inv_mem y.2)
        simp only [F, dif_neg hm]
      rw [Finset.sum_congr rfl fun y _ => hz y]
      simp
  have hL : inducedFunction2 H (inducedFunction2 K φ) g =
      (Nat.card H : ℂ)⁻¹ * ∑ x : G, (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    show (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, (if h : x⁻¹ * g * x ∈ H then inducedFunction2 K φ ⟨x⁻¹ * g * x, h⟩ else 0) = _
    congr 1
    exact Finset.sum_congr rfl fun x _ => hinner x
  have hswap : ∑ x : G, ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) =
      (Nat.card H : ℂ) * ∑ z : G, F (z⁻¹ * g * z) := by
    rw [Finset.sum_comm]
    have hy : ∀ y : H, ∑ x : G, F ((x * y)⁻¹ * g * (x * y)) = ∑ z : G, F (z⁻¹ * g * z) :=
      fun y => Equiv.sum_comp (Equiv.mulRight (y : G)) (fun z => F (z⁻¹ * g * z))
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hcard : Nat.card (K.map H.subtype) = Nat.card K :=
    (Nat.card_congr (mapSubgroupEquiv H K).toEquiv).symm
  have hR : inducedFunction2 (K.map H.subtype) (fun z => φ ((mapSubgroupEquiv H K).symm z)) g =
      (Nat.card K : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) := by
    show (Nat.card (K.map H.subtype) : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) = _
    rw [hcard]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hL, hR, ← Finset.mul_sum, hswap, mul_left_comm, inv_mul_cancel_left₀ hH]

theorem inducedCharacter_trans (H : Subgroup G) (K : Subgroup H) (ψ : K →* ℂˣ) (g : G) :
    inducedFunction2 H (inducedCharacter K ψ) g =
      inducedCharacter (K.map H.subtype) (ψ.comp (mapSubgroupEquiv H K).symm.toMonoidHom) g :=
  inducedFunction_trans H K (fun k => (ψ k : ℂ)) g

end InductionTrans

theorem isIntCombInducedLinear.inducedFunction2 {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {f : H → ℂ}
    (hf : isIntCombInducedLinear f) : isIntCombInducedLinear (inducedFunction2 H f) := by
  obtain ⟨ι, hι, K, ψ, n, hfK⟩ := hf
  refine ⟨ι, hι, fun i => (K i).map H.subtype,
    fun i => (ψ i).comp (InductionTrans.mapSubgroupEquiv H (K i)).symm.toMonoidHom, n, fun g => ?_⟩
  have hFEq : f = fun h => ∑ i, (n i : ℂ) * inducedCharacter (K i) (ψ i) h := funext hfK
  calc ZetaTheory.inducedFunction2 H f g
      = ZetaTheory.inducedFunction2 H (fun h => ∑ i, (n i : ℂ) * inducedCharacter (K i) (ψ i) h) g := by rw [hFEq]
    _ = ∑ i, (n i : ℂ) * ZetaTheory.inducedFunction2 H (inducedCharacter (K i) (ψ i)) g :=
        InductionTrans.inducedFunction_linear H _ _ g
    _ = ∑ i, (n i : ℂ) * inducedCharacter ((K i).map H.subtype)
          ((ψ i).comp (InductionTrans.mapSubgroupEquiv H (K i)).symm.toMonoidHom) g :=
        Finset.sum_congr rfl fun i _ => by rw [InductionTrans.inducedCharacter_trans]

end ZetaTheory
