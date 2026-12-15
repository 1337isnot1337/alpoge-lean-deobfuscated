/- Reading edition
Constructs scaling morphisms on patch data by tracking scaling weights of coordinate ratio
units and base derivations, using that derivations commute with powers of two.
-/

module
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

private theorem deriv_two_pow_mul {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem scale_coordRatioUnit_weight_zero {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : ScaledDerivationSetup R K g} [CommRing B] [Algebra B K] (a : F.Source2) :
    F.scale ((coordRatioUnit B F.genericCoord_ne_zero F.origin a : ratioAlgebra B F.coord) : K) =
      2 ^ (0 : ℤ) * ((coordRatioUnit B F.genericCoord_ne_zero F.origin a : ratioAlgebra B F.coord) : K) := by
  simp [coordRatioUnit, F.scaleCoord]

private theorem scale_baseDeriv_weight {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : ScaledDerivationSetup R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : MinorAndFieldScaling) {π : PolynomialFrameModel F B}
    {𝒟 : PatchDatum F B T} (hs : π.IsNormalized 𝒟) (i : Fin g) {d : ℤ} {v : ratioAlgebra B F.coord}
    (hWitness : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.baseDeriv i v : K) = 2 ^ (d + derivationWeight F i) * (𝒟.baseDeriv i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.lossWeight i)) * F.scale (𝒟.baseDeriv i v : K) =
      2 ^ (((F.rank2 + (g - 1) * F.dimension3 : ℕ) : ℤ) + d) *
        (algebraMap B K (π.lossWeight i) * 𝒟.baseDeriv i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, hWitness, deriv_two_pow_mul, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.lossWeight i = 1 := by simp [PolynomialFrameModel.lossWeight, firstOrScalar, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [derivationWeight, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.lossWeight i = π.polynomial2.minor π.base := by simp [PolynomialFrameModel.lossWeight, firstOrScalar, h0]
    have hNeZero : algebraMap B K (π.lossWeight i) ≠ 0 := hw ▸ (π.minorUnit.map _).ne_zero
    have hw' : algebraMap B K (π.lossWeight i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.minorEq, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at hNeZero
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.rank2 + g * F.dimension3) two_ne_zero) hNeZero) ?_
    have e : ((F.rank2 + (g - 1) * F.dimension3 :          ℕ) : ℤ) + d =
        ((F.rank2 + g * F.dimension3 : ℕ) : ℤ) + (d        + derivationWeight F i) := by
      simp only [derivationWeight, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem scalingMorphismReduction_holds : scalingMorphismReduction := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] ratioAlgebra B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : ratioAlgebra B F.coord) (hWitness : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 hWitness), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hComp : ((algebraMap T (T ⊗[B] ratioAlgebra B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (ratioAlgebra B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (ratioAlgebra B F.coord) (algebraMap R B (c d)) : ratioAlgebra B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := ratioAlgebra B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (ratioAlgebra B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun hComp b
  have hScale (d : ℤ) (r : T) (v : ratioAlgebra B F.coord) (hWitness : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v hWitness, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] ratioAlgebra B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.Source2) : Units.map ψ.toMonoidHom (chartUnit F B T a) = chartUnit F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (coordRatioUnit B F.genericCoord_ne_zero F.origin a : ratioAlgebra B F.coord)) = 1 ⊗ₜ[B] _
      rw [hScale 0 1 _ (scale_coordRatioUnit_weight_zero a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hScale 0 r 1 (by simp)
  have hField (i : Fin g) (s : T) (v : ratioAlgebra B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.baseDeriv i v := by
    have e (w : ratioAlgebra B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.field_red, ← e]
  refine ⟨{ onBase2 := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-derivationWeight F i) : Tˣ) : T)
            mapAlgebraMap := halg
            mapMem2 := fun c z hz => ?_
            mapInv := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            mapScalar := fun i z => ?_ }, rfl, hScale, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have hWitness : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.span_eq_top2 ▸ trivial
      induction hWitness using AddSubgroup.closure_induction with
      | mem v hWitness =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hWitness
        have hd' := (hΓ.2 d v).1 hd
        rw [hScale d r v hd', hField, hField, hScale _ r _ (scale_baseDeriv_weight hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ hWitness hw => simp only [tmul_add, map_add, smul_add, hWitness, hw]
      | neg v _ hWitness => simp only [tmul_neg, map_neg, smul_neg, hWitness]

end ArithmeticCore.AbelianHeights2.LogChartPatching
