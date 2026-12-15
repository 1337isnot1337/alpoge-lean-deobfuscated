/- Reading edition
Proves compatible form data splits, using the expansion of tensors along a dual basis and
the invertibility of loss weights, given the minor identities.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

private theorem tensor_eq_sum_baseChangeForm {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, baseChangeForm B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [baseChangeForm, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem isUnit_lossWeight {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : ScaledDerivationSetup R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : PolynomialFrameModel F B) (i : Fin g) : IsUnit (π.lossWeight i) := by
  unfold PolynomialFrameModel.lossWeight firstOrScalar
  split_ifs
  exacts [isUnit_one, π.minorUnit]

theorem formsSplitReduction_holds : formsSplitReduction := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hMu hDerivAux hμ
  classical
  obtain ⟨-, -, -, hDerivProp, hDerivNext, -, -⟩ := hDerivAux
  obtain ⟨s, hs⟩ := π.support4
  have hRangeIff : ∀ z, z ∈ 𝒟.poleBoundedSubmodule2 (F.order + 2) ↔
      z ∈ LinearMap.range (gradedToChartBase F B T (F.order + 2)) := fun z => by
    rw [← (hMu.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.chart2 c) ↔ _
    simp only [hDerivNext, hDerivProp]
  have hFormRangeIff : ∀ ω : Fin g → T ⊗[B] ratioAlgebra B F.coord,
      ω ∈ 𝒟.forms2 ↔ ∀ i, ω i ∈ LinearMap.range (gradedToChartBase F B T (F.order + 2)) := fun ω => by
    simp [DifferentialReductionData.forms2, Submodule.mem_pi, hRangeIff]
  have hBase := (hF B K _ _ g F.coord π.polynomial2 π.injective).2.2.1 π.base
  have hChartEq : ∀ (ω : 𝒟.forms2) j l t, gradedToChartBase F B T _ t =
      algebraMap B T (π.lossWeight j) • (ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) j →
      μ.form (π.base, j, l) ω = baseChangeForm B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [PolynomialFrameModel.weightedReplacementMinor]
      · intro i _ hij
        simp [PolynomialFrameModel.weightedReplacementMinor, hBase, hij]
      · simp
  let c : Fin g → T := fun j => ((((isUnit_lossWeight π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.lossWeight j) = 1 := fun j =>
    ((isUnit_lossWeight π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] gradedPiece B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] ratioAlgebra B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ gradedToChartBase F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.forms2 := fun j t => (hFormRangeIff _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.Target5) × Fin g × F.CoordDual → 𝒟.forms2 := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, gradedToChartBase F B T _ t =
      algebraMap B T (π.lossWeight j) • (η : Fin g → T ⊗[B] ratioAlgebra B F.coord) j := fun j =>
    (hFormRangeIff _).1 (𝒟.forms2.smul_mem (algebraMap B T (π.lossWeight j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] ratioAlgebra B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, hChartEq η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← tensor_eq_sum_baseChangeForm _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end ArithmeticCore.AbelianHeights2.LogChartPatching
