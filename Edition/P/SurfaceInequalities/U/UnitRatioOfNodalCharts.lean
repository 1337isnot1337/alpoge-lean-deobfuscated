/- Reading edition
Shows that local units are closed under products and inverses. It moves nodal chart data
toward basic opens and proves that two nodal differentials sharing a point differ by a
local unit function.
-/

import P.SurfaceInequalities.D.DerivationsUnderLocalization

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace
open scoped TensorProduct

namespace LocalizedDerivations

variable {T 𝒳 : Scheme.{0}} [IsIntegral 𝒳]

theorem is_unit_at_mul {y : 𝒳} {a b : 𝒳.functionField} (ha : IsUnitAt2 y a) (hb : IsUnitAt2 y b) : IsUnitAt2 y (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem is_unit_at_inv {y : 𝒳} {a : 𝒳.functionField} (ha : IsUnitAt2 y a) : IsUnitAt2 y a⁻¹ :=
  ⟨inv_ne_zero ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

theorem restrict_differential_to_basic_open (point_bound_inputs : GaloisBasis) (f : 𝒳 ⟶ T) {U Z : 𝒳.Opens} {V W : T.Opens} (h : U ≤ f ⁻¹ᵁ V) (g : genericPoint 𝒳 ∈ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (θ : Ω[𝒳.functionField⁄Base f]) (a : Γ(T, V)) (b : Γ(𝒳, U))
    (hW : W = T.basicOpen a) (hDataZ : Z = 𝒳.basicOpen b) (h' : Z ≤ f ⁻¹ᵁ W) (g' : genericPoint 𝒳 ∈ Z) (y : 𝒳)
    (hy : y ∈ Z) (H : letI := (f.appLE V U h).hom.toAlgebra
      ∃ δ : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), IsDualising2 δ ∧ IsNodal2 δ ∧ ∀ x, D (Base f) 𝒳.functionField
        (𝒳.presheaf.germ U _ g x) = (𝒳.presheaf.germ U _ g (δ x) : 𝒳.functionField) • θ) :
    letI := (f.appLE W Z h').hom.toAlgebra
    ∃ (δ : Derivation Γ(T, W) Γ(𝒳, Z) Γ(𝒳, Z)) (c : 𝒳.functionField), IsDualising2 δ ∧ IsUnitAt2 y c ∧
      ∀ x, D (Base f) 𝒳.functionField (𝒳.presheaf.germ Z _ g' x) =
        (𝒳.presheaf.germ Z _ g' (δ x) : 𝒳.functionField) • c • θ := by
  subst hW hDataZ
  let := (f.appLE V U h).hom.toAlgebra
  let := (f.appLE _ _ h').hom.toAlgebra
  obtain ⟨δ, hD, -, hδ⟩ := H
  have := hU.isLocalization_basicOpen b
  have := hV.isLocalization_basicOpen a
  obtain ⟨δ', hD', hDeltaSpec16⟩ := exists_localized_dualising_derivation Γ(T, T.basicOpen a) point_bound_inputs.nodeInput (B' := Γ(𝒳, 𝒳.basicOpen b)) a b
    (fun x => by
      change (T.presheaf.map (homOfLE (T.basicOpen_le a)).op ≫ f.appLE _ _ h').hom x =
        (f.appLE V U h ≫ 𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le b)).op).hom x
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]) δ hD
  let γ : Γ(𝒳, U) →+* 𝒳.functionField := (𝒳.presheaf.germ U _ g).hom
  let γ' : Γ(𝒳, 𝒳.basicOpen b) →+* 𝒳.functionField := (𝒳.presheaf.germ _ _ g').hom
  have hres : ∀ x, γ' (algebraMap Γ(𝒳, U) Γ(𝒳, 𝒳.basicOpen b) x) = γ x :=
    fun x => TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hb : IsUnitAt2 y (γ b) := ((point_bound_inputs.local_sections 𝒳).2.2 U g b y (𝒳.basicOpen_le b hy)).2.mpr hy
  have hb' : IsUnitAt2 y (-γ b) :=
    ⟨neg_ne_zero.mpr hb.1, neg_mem hb.2.1, by rw [inv_neg]; exact neg_mem hb.2.2⟩
  refine ⟨δ', (-γ b)⁻¹, hD', is_unit_at_inv hb', fun x => ?_⟩
  have h0 : ∀ z, D (Base f) 𝒳.functionField (γ' (algebraMap Γ(𝒳, U) _ z)) =
      γ' (δ' (algebraMap Γ(𝒳, U) _ z)) • (-γ b)⁻¹ • θ := fun z => by
    rw [hDeltaSpec16, map_mul, map_neg, hres, hres, hres, smul_smul, mul_right_comm, mul_inv_cancel₀ hb'.1, one_mul]
    exact hδ z
  obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj b x
  rw [← map_pow] at hz
  have h1 := h0 z
  rw [← hz, map_mul, Derivation.leibniz, Derivation.leibniz, h0, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    add_smul, mul_smul, mul_smul, add_right_inj] at h1
  refine smul_right_injective _ ?_ h1
  rw [hres, map_pow]
  exact pow_ne_zero k hb.1

end LocalizedDerivations

open LocalizedDerivations in
theorem LocalizedDerivations : ChartUnitInput := by
  rintro point_bound_inputs T 𝒳 _ f U U' θ θ' y ⟨V, h, g, hU, hV, H⟩ ⟨V', h', g', hU', hV', H'⟩ hy hy' ⟨w, hw⟩
  obtain ⟨a, a', ha, hya⟩ := exists_basicOpen_le_affine_inter hV hV' (f y) ⟨h hy, h' hy'⟩
  obtain ⟨b, b', hb, hyb⟩ := exists_basicOpen_le_affine_inter hU hU' y ⟨hy, hy'⟩
  let Z := 𝒳.basicOpen b ⊓ f ⁻¹ᵁ T.basicOpen a
  have e1 : Z = 𝒳.basicOpen (b * f.appLE V U h a) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE, ← inf_assoc, inf_eq_left.mpr (𝒳.basicOpen_le b)]
  have e2 : Z = 𝒳.basicOpen (b' * f.appLE V' U' h' a') := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE, ← inf_assoc, inf_eq_left.mpr (𝒳.basicOpen_le b'), ← ha, ← hb]
  have hyMemZ : y ∈ Z := ⟨hyb, hya⟩
  have hGenericMemZ : genericPoint 𝒳 ∈ Z := ((genericPoint_spec 𝒳).mem_open_set_iff Z.isOpen).mpr ⟨y, trivial, hyMemZ⟩
  have hDataZ : IsAffineOpen Z := e1 ▸ hU.basicOpen _
  have hle : Z ≤ f ⁻¹ᵁ T.basicOpen a := inf_le_right
  let := (f.appLE _ _ hle).hom.toAlgebra
  obtain ⟨δ, c, hD, hc, hδ⟩ := restrict_differential_to_basic_open point_bound_inputs f h g hU hV θ a _ rfl e1 hle hGenericMemZ y hyMemZ H
  obtain ⟨δ', c', hD', hc', hDeltaSpec16⟩ := restrict_differential_to_basic_open point_bound_inputs f h' g' hU' hV' θ' a' _ ha e2 hle hGenericMemZ y hyMemZ H'
  obtain ⟨s, hs⟩ := (point_bound_inputs.nodeInput _ _).2 δ δ' hD hD'
  obtain ⟨s', hs'⟩ := (point_bound_inputs.nodeInput _ _).2 δ' δ hD' hD
  let γ : Γ(𝒳, Z) →+* 𝒳.functionField := (𝒳.presheaf.germ Z _ hGenericMemZ).hom
  have : Nonempty Z := ⟨⟨y, hyMemZ⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, γ (δ x) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hk : ∀ x, D (Base f) 𝒳.functionField (γ x) = 0 := fun x => by
      have h1 : D (Base f) 𝒳.functionField (γ x) = γ (δ x) • c • θ := hδ x
      rw [h1, hn, zero_smul]
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 Z hDataZ
    obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, Z)) w
    have hpq' : γ p / γ q = w := hpq
    apply hw
    rw [← hpq', Derivation.leibniz_div, hk, hk, smul_zero, smul_zero, sub_self, smul_zero]
  have h1 : γ (δ' x) = γ s * γ (δ x) := by rw [hs, ← map_mul]; rfl
  have h2 : γ (δ x) = γ s' * γ (δ' x) := by
    rw [← map_mul]
    exact congrArg γ (DFunLike.congr_fun hs' x)
  have h3 : γ s' * γ s = 1 := by
    rw [h1, ← mul_assoc] at h2
    exact mul_right_cancel₀ hx (h2.symm.trans (one_mul _).symm)
  have hUnitAt : IsUnitAt2 y (γ s) := ⟨right_ne_zero_of_mul_eq_one h3, ((point_bound_inputs.local_sections 𝒳).2.2 Z hGenericMemZ s y hyMemZ).1, by
    rw [← eq_inv_of_mul_eq_one_left h3]
    exact ((point_bound_inputs.local_sections 𝒳).2.2 Z hGenericMemZ s' y hyMemZ).1⟩
  refine ⟨c⁻¹ * (γ s * c'), is_unit_at_mul (is_unit_at_inv hc) (is_unit_at_mul hUnitAt hc'), ?_⟩
  have h4 : γ (δ x) • c • θ = γ (δ' x) • c' • θ' := (hδ x).symm.trans (hDeltaSpec16 x)
  rw [h1, mul_comm, mul_smul] at h4
  have h5 : c • θ = γ s • c' • θ' := smul_right_injective _ hx h4
  rw [mul_smul, mul_smul, ← h5, smul_smul, inv_mul_cancel₀ hc.1, one_smul]

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
