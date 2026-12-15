/- Reading edition
Combines local branch normalization and filtration hypotheses to establish good reduction
when the scaled form is integral and its discriminant and prescribed genus factor are
units.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.UnitDiscriminantGoodReduction
open Genus2 Genus2.LaurentFiltrations

theorem aeval_mul_of_homogeneous7 {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : MvPolynomial σ R}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (f : σ → S) :
    aeval (fun i => r * f i) G = r ^ n * aeval f G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hDegSum : ∑ i ∈ s.support, s i = n := by
    have := hG.degree_eq_sum_deg_support hs
    simpa [Finsupp.degree] using this.symm
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hDegSum]
  ring

theorem map_aeval5 {σ τ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : map φ (aeval f p) = aeval (fun i => map φ (f i)) (map φ p) := by
  rw [MvPolynomial.map_aeval, aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  ext r : 1
  simp [algebraMap_eq]

theorem value_map4 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : CoordDual R) : coeffInvariant Δ (map φ G) = φ (coeffInvariant Δ G) := by
  simp only [coeffInvariant, coeff_map]
  exact (MvPolynomial.comp_aeval_apply (f := fun m => G.coeff m) φ.toIntAlgHom Δ).symm


def placeSubring {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

section IndexSet
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

theorem mem_place_subring_iff {a : F} : a ∈ placeSubring w ↔ w a ≤ 1 := Iff.rfl

theorem isUnit_iff_place_eq_one {a : placeSubring w} : IsUnit a ↔ w (a : F) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : placeSubring w) : F) ≤ 1 := (u : placeSubring w).2
    have h2 : w (((u⁻¹ : (placeSubring w)ˣ) : placeSubring w) : F) ≤ 1 := ((u⁻¹ : (placeSubring w)ˣ) : placeSubring w).2
    have h3 : w ((u : placeSubring w) : F) * w (((u⁻¹ : (placeSubring w)ˣ) : placeSubring w) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
      simp
    nlinarith [apply_nonneg w ((u : placeSubring w) : F), apply_nonneg w (((u⁻¹ : (placeSubring w)ˣ) : placeSubring w) : F)]
  · intro h
    have ha : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    let b : placeSubring w := ⟨(a : F)⁻¹, by
      show w (a : F)⁻¹ ≤ 1
      rw [map_inv₀, h]
      simp⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, ha])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

theorem orderRing_isLocalRing : IsLocalRing (placeSubring w) := IsLocalRing.of_nonunits_add fun a b ha hb => by
  simp only [mem_nonunits_iff, isUnit_iff_place_eq_one] at ha hb ⊢
  have ha' : w (a : F) < 1 := lt_of_le_of_ne a.2 ha
  have hb' : w (b : F) < 1 := lt_of_le_of_ne b.2 hb
  have := (w.add_le a b).trans_lt (max_lt ha' hb')
  push_cast
  exact this.ne

theorem place_nat_cast_le_one2 (n : ℕ) : w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

end IndexSet

theorem factorial_degree_add_two_dvd_small {δ : ℕ} (hδ : 3 ≤ δ) : (δ + 2).factorial ∣ small (genus2 δ) := by
  unfold small
  apply Nat.factorial_dvd_factorial
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
  have h1 : k + 1 ≤ genus2 (k + 3) := by
    simp only [genus2, show k + 3 - 1 = k + 2 by omega, Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith
  calc k + 3 + 2 ≤ 4 * genus2 (k + 3) + 2 := by omega
    _ ≤ (4 * genus2 (k + 3) + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

theorem smooth_of_isUnit_discriminant {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : IsPlaneDiscriminant δ Δ) {O : Type}
    [CommRing O] {G : CoordDual O} (hG : G.IsHomogeneous δ) (hu : IsUnit (coeffInvariant Δ G)) : DefinesSmoothPlaneCurve G := by
  intro L _ ρ y _ hNonzero62
  by_contra hy
  let ρ' : O →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp ρ
  have hz : ∃ z ≠ (0 : Fin 3 → AlgebraicClosure L), evalGradient (map ρ' G) z = 0 := by
    refine ⟨fun i => algebraMap L (AlgebraicClosure L) (y i), ?_, ?_⟩
    · intro h
      apply hy
      funext i
      have := congrFun h i
      simpa using this
    · funext i
      simp only [evalGradient, pderiv_map, aeval_def, eval₂_map, Pi.zero_apply]
      rw [show (algebraMap (AlgebraicClosure L) (AlgebraicClosure L)).comp ρ' =
        (algebraMap L (AlgebraicClosure L)).comp ρ from rfl]
      have := MvPolynomial.eval₂_comp_left (algebraMap L (AlgebraicClosure L)) ρ y (pderiv i G)
      rw [hNonzero62 i, map_zero] at this
      exact this.symm
  have := (hΔ.2.2 (AlgebraicClosure L) (map ρ' G) (hG.map ρ')).2 hz
  rw [value_map4] at this
  exact (hu.map ρ').ne_zero this

theorem value_zero {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsPlaneDiscriminant δ Δ) {R : Type}
    [CommRing R] : coeffInvariant Δ (0 : CoordDual R) = 0 := by
  have h0 : Δ.coeff 0 = 0 := hΔ.1.coeff_eq_zero (by
    have : 0 < (δ - 1) ^ 2 := pow_pos (by omega) 2
    simp [Finsupp.degree]
    omega)
  have hc : (fun m => (0 : CoordDual R).coeff m) = (0 : (Fin 3 →₀ ℕ) → R) := by
    funext m
    simp
  rw [coeffInvariant, hc, aeval_zero, constantCoeff_eq, h0,
    map_zero]

theorem good_reduction_of_unit_discriminant (cellData2 : LaurentBranchProperties) (position : LocalPlaneBranchNormalization) (goodReduction3 : GoodReductionOfNormalFiltration) {δ : ℕ}
    (saturated_of_lift_base : ∀ {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : CoordDual O} {X₀ : Fin 3 → O⸨X⸩},
      IsNormalizedPlaneBranch δ G₀ X₀ → ∃ D : SaturatedFiltration O (genus2 δ), D.IsStandard ∧ D.DetectsGeometricGoodReduction (fun _ : Unit => 1) ∧
        ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = regularSubalgebra3 fun i => (X₀ i).map φ)
    {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsPlaneDiscriminant δ Δ) {F : Type} [Field F]
    [NumberField F] {G : CoordDual F} {x : Fin 3 → F} (hG : G.IsHomogeneous δ) (hNoPoint2 : DefinesSmoothPlaneCurve G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) {X : Fin 3 → F⸨X⸩} {ρ : F⸨X⸩} (hX : IsLaurentParametrization2 G x X ρ) (w : FinitePlace F) (a : F)
    (hw : w (small (genus2 δ)) = 1) (ha : ∀ m, w (a * G.coeff m) ≤ 1) (hValContent : w (coeffInvariant Δ (C a * G)) = 1) :
    HasSmoothIntegralModel (genus2 δ) (regularSubalgebra3 X) w.1 := by
  classical
  have : IsLocalRing (placeSubring w) := orderRing_isLocalRing w
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, value_zero hδ hΔ, map_zero] at hValContent
    exact zero_ne_one hValContent
  obtain ⟨G₁, hG₁⟩ : C a * G ∈ Set.range (MvPolynomial.map (placeSubring w).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hb
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [mem_place_subring_iff]
    change w ((C a * G).coeff m) ≤ 1
    rw [coeff_C_mul]
    exact ha m
  have hLeft11 : G₁.IsHomogeneous δ := by
    refine IsHomogeneous.of_map (f := (placeSubring w).subtype) Subtype.val_injective ?_
    rw [show (MvPolynomial.map (placeSubring w).subtype G₁) = C a * G from hG₁]
    simpa using hG.C_mul a
  have hu : IsUnit (coeffInvariant Δ G₁) := by
    rw [isUnit_iff_place_eq_one]
    have := value_map4 (placeSubring w).subtype Δ G₁
    rw [hG₁] at this
    rw [show ((coeffInvariant Δ G₁ : placeSubring w) : F) = (placeSubring w).subtype (coeffInvariant Δ G₁) from rfl, ← this, hValContent]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w (x j)) Finset.univ_nonempty
  have hxi : x i ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    intro h0
    have := hi j (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hj (by simpa using le_antisymm this (apply_nonneg w _))
  have hpos : 0 < w (x i) := FinitePlace.pos_iff.2 hxi
  let x₁ : Fin 3 → placeSubring w := fun j => ⟨(x i)⁻¹ * x j, by
    rw [mem_place_subring_iff, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hi j (Finset.mem_univ _)⟩
  have hx₁ : ∀ j, ((x₁ j : placeSubring w) : F) = (x i)⁻¹ * x j := fun j => rfl
  have heval : eval x₁ G₁ = 0 := by
    apply Subtype.val_injective
    change (placeSubring w).subtype (eval x₁ G₁) = 0
    rw [show eval x₁ G₁ = eval₂ (RingHom.id _) x₁ G₁ from rfl, hom_eval₂, RingHom.comp_id, ← eval_map, hG₁,
      eval_mul, eval_C]
    have := aeval_mul_of_homogeneous7 hG (x i)⁻¹ x
    have h2 : eval (fun j => (x i)⁻¹ * x j) G = 0 := by
      have h3 : eval x G = aeval x G := rfl
      change aeval (fun j => (x i)⁻¹ * x j) G = 0
      rw [this, ← h3, hx, mul_zero]
    rw [show (fun j => (placeSubring w).subtype (x₁ j)) = fun j => (x i)⁻¹ * x j from rfl, h2, mul_zero]
  have hunit : IsUnit (x₁ i) := by
    rw [isUnit_iff_place_eq_one, hx₁, inv_mul_cancel₀ hxi, map_one]
  have hfac : IsUnit (((δ + 2).factorial : ℕ) : placeSubring w) := by
    rw [isUnit_iff_place_eq_one]
    obtain ⟨k, hk⟩ := factorial_degree_add_two_dvd_small hδ
    rw [hk, Nat.cast_mul, map_mul] at hw
    have h1 := place_nat_cast_le_one2 w (δ + 2).factorial
    have h2 := place_nat_cast_le_one2 w k
    push_cast
    nlinarith [apply_nonneg w (((δ + 2).factorial : ℕ) : F), apply_nonneg w (k : F)]
  obtain ⟨M, c, X₁, hMc, hPosition2⟩ := position δ (placeSubring w) G₁ x₁ hLeft11 (smooth_of_isUnit_discriminant hΔ hLeft11 hu)
    heval ⟨i, hunit⟩ hfac
  obtain ⟨D, hDSat, hDLift, hDBase⟩ := saturated_of_lift_base hPosition2
  obtain ⟨ρ₁, hb₁⟩ := hPosition2.2.2.2.2.2
  have hbF := ((cellData2 δ (placeSubring w) _ hPosition2.1).2 _ X₁ ρ₁ hb₁).2.1 F (placeSubring w).subtype
  let M' : GL (Fin 3) F := Matrix.GeneralLinearGroup.map (placeSubring w).subtype M
  have hDetNeZero : ((x i) • M'.1).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hxi) (Matrix.GeneralLinearGroup.det_ne_zero M')
  let N : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero ((x i) • M'.1) hDetNeZero
  have hc₂ : (c : F) * a * ((x i) ^ δ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ha0) (inv_ne_zero (pow_ne_zero _ hxi))
    intro h0
    exact c.ne_zero (Subtype.val_injective h0)
  have hMapEq : (fun k => MvPolynomial.map (placeSubring w).subtype
      (((M : Matrix (Fin 3) (Fin 3) (placeSubring w)).map C *ᵥ MvPolynomial.X) k)) =
      (M'.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) := by
    funext k
    simp [M', mulVec, dotProduct]
  have hNX : (N.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) =
      fun k => C (x i) * (M'.1.map C *ᵥ MvPolynomial.X) k := by
    funext k
    simp [N, Matrix.GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have heq : MvPolynomial.map (placeSubring w).subtype
      (C (c : placeSubring w) * aeval ((M : Matrix (Fin 3) (Fin 3) (placeSubring w)).map C *ᵥ MvPolynomial.X) G₁) =
      C ((Units.mk0 _ hc₂ : Fˣ) : F) * aeval (N.1.map C *ᵥ MvPolynomial.X) G := by
    rw [map_mul, map_C, map_aeval5, hMapEq, hG₁, hNX, aeval_mul_of_homogeneous7 hG, map_mul, aeval_C,
      algebraMap_eq, Units.val_mk0]
    simp only [← mul_assoc, ← C_pow, ← C_mul]
    congr 2
    field_simp
    rfl
  obtain ⟨hreg, ρ', hb'⟩ := ((cellData2 δ F _ (hPosition2.1.map (placeSubring w).subtype)).2 _ _ _ hbF).2.2.2.1 N
    (Units.mk0 _ hc₂) G heq
  have hMulVec : N.1 *ᵥ ((placeSubring w).subtype ∘ ![0, 1, 0]) = x := by
    funext k
    have h1 := RingHom.map_mulVec (placeSubring w).subtype (M : Matrix (Fin 3) (Fin 3) (placeSubring w)) ![0, 1, 0] k
    rw [hMc] at h1
    have h2 : N.1 = (x i) • M'.1 := rfl
    rw [h2, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h3 : M'.1 = (M : Matrix (Fin 3) (Fin 3) (placeSubring w)).map (placeSubring w).subtype := rfl
    rw [h3, ← h1]
    change x i * ((x i)⁻¹ * x k) = x k
    field_simp
  rw [hMulVec] at hb'
  have hNonzero62 : evalGradient G x ≠ 0 := by
    intro h
    apply hx0
    refine hNoPoint2 F (RingHom.id F) x hx fun k => ?_
    exact congrFun h k
  obtain ⟨μ, Φ, hΦ, hPhi⟩ := ((cellData2 δ F G hG).2 x X ρ hX).2.2.2.2 (Field.toIsField F) hx0 hNonzero62 _ ρ' hb'
  have hg : 0 < genus2 δ := Nat.choose_pos (by omega)
  exact goodReduction3 F (genus2 δ) (regularSubalgebra3 X) w (placeSubring w) D μ Φ hg (fun _ => Iff.rfl) hw hDSat hDLift hΦ
    (hPhi.trans (hreg.trans (hDBase F (placeSubring w).subtype).symm))

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.UnitDiscriminantGoodReduction
