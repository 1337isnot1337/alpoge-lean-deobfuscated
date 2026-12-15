/- Reading edition
Combines valuation bounds for ideal generators with a determinant formula for logarithmic
derivatives to derive the ideal logarithmic Jacobian valuation bound.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.T.TopDifferentialJacobianCoefficient

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveIdealJacobianValuationBound
open AlgebraicGeometry IsLocalRing ArithmeticCore.V.SchemeSetting2 Variety2

variable {k : Type} [Field k] {V : Variety2 k}

theorem exists_nonzero_ideal_germ_on_affine {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ idealGerms Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hMemOpenPrime, hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, hMemOpenPrime⟩⟩
  refine ⟨y, hyU, _, ⟨U', hMemOpenPrime, a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X hMemOpenPrime a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem exists_nonzero_generator {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : GeneratesIdealOn Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, hfNeZero2⟩ := exists_nonzero_ideal_germ_on_affine hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at hfNeZero2

theorem mem_idealGerms_of_generatesIdealOn2 {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : GeneratesIdealOn W U j) (l : Fin n) : j l ∈ idealGerms W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem valuation_le_max_generator {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : GeneratesIdealOn Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, IsRegularAt2 x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ idealGerms Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem det_log_deriv_eq_inv_prod_mul_det {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * jacobianDet4 d u := by
  rw [← Finset.prod_inv_distrib, jacobianDet4, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveIdealJacobianValuationBound

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open AlgebraicGeometry IsLocalRing ArithmeticCore.V.SchemeSetting2 Variety2 DeriveIdealJacobianValuationBound

theorem derive_ideal_jacobian_valuation_bound : DeriveIdealJacobianValuationBound := by
  intro hCReal hCastEq hFE hHeightSum k _ _ V U s n t τ shiftDerivation K φ κ Y W c h j hU ht hDerivative hK hκ hM hY hW
  obtain ⟨hYNonneg, hWNeZero, hMult⟩ := hM
  obtain ⟨i', hi'⟩ := exists_nonzero_generator hYNonneg hU hY
  refine ⟨⟨i', hi'⟩, exists_nonzero_generator hWNeZero hU hW, fun l hl O hO hTMem8 => ?_⟩
  have hWithin2 : IsDivisorial2 k V.dim O := hHeightSum k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := hWithin2.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, IsRegularAt2 x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact hTMem8.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := hCReal k V U O hU hreg
  have hLocalProperty : ∀ f, IsRegularAt2 x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have hKappaPos : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have hPhiNonneg : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : IsRegularFormAt2 x (κ⁻¹ • φ • wedge2 τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, hInvariant6, hfNeZero2, hEtaEq6, hIntegralBound4⟩ :=
    hMult x O hWithin2 hLocalProperty hdom.2 _ hη (j l) (mem_idealGerms_of_generatesIdealOn2 hxU hW l)
  have hJac := AtlasLogDerivFrameReduction.scalar_eq_mul_jacobian_of_wedge_eq hFE (hCastEq k V) shiftDerivation hDerivative hEtaEq6
  have hEq3 : κ⁻¹ * φ = g * (Matrix.of fun a b => shiftDerivation b (u a) / u a).det := by
    rw [hJac, det_log_deriv_eq_inv_prod_mul_det]
    ring
  set D := (Matrix.of fun a b => shiftDerivation b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [hKappaPos, hPhiNonneg] at hEq3
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have hBase4 : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← hEq3]; field_simp
  have hAux : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [hBase4, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have hFlatBound2 : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hIntegralBound4)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (valuation_le_max_generator hxU hY hLocalProperty hi₀ hInvariant6) _
  rw [← hAux, map_mul] at hFlatBound2
  have := mul_le_mul_left hFlatBound2 (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end ArithmeticCore.Complete2.IdealSheafHeightBounds
