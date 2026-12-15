/- Reading edition
Shows that field automorphisms fixing the reference coordinates preserve prescribed linear
logarithmic derivative equations by conjugating derivations and comparing linear kernels.
-/

module
public import P.Consequences.B.BoundedChartArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open ArithmeticCore.V.Vojta

namespace IntegralApproximationReduction

variable {S : ProductCompatibility} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem exists_preimage_algebraMap_apply (σ : Ω ≃ₐ[S.k] Ω) (e : S.E) :
    ∃ e', algebraMap S.E Ω e' = σ (algebraMap S.E Ω e) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hint : IsIntegral S.k e := Algebra.IsIntegral.isIntegral e
  have hMapNeZero : (minpoly S.k e).map (algebraMap S.k S.E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits _) hMapNeZero ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero]

private def conjDerivation (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ.symm (D (σ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    obtain ⟨c', hc'⟩ := exists_preimage_algebraMap_apply σ c
    have h1 : σ.symm (algebraMap S.E Ω c') = algebraMap S.E Ω c := by rw [hc', AlgEquiv.symm_apply_apply]
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply, ← hc']
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, h1]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ.symm (D (σ (x * y))) = x * σ.symm (D (σ y)) + y * σ.symm (D (σ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

private theorem conjugate_derivation_apply (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (x : Ω) :
    conjDerivation σ D x = σ.symm (D (σ x)) := rfl

private theorem logDerivative_map_eq_apply_conjDerivation (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.RationalPoint2 Ω)
    (b : Fin S.ω.g) :
    S.logDerivative D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b = σ (S.logDerivative (conjDerivation σ D) Q b) :=
  S.G.invariant_form_map S.homogeneous (σ : Ω →ₐ[S.k] Ω) b ((conjDerivation σ D).restrictScalars S.k)
    (D.restrictScalars S.k) (fun t => by
      show D (σ t) = σ (σ.symm (D (σ t)))
      rw [AlgEquiv.apply_symm_apply]) Q

private theorem exists_coeffs_of_ker_le_ker {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (coeffs29 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, coeffs29 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, coeffs29 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, coeffs29 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, coeffs29 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v hWitness => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at hWitness
    rw [LinearMap.mem_ker, hK]
    exact h v hWitness
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

theorem log_derivative_constraints_map {S : ProductCompatibility} {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.DifferentialBasisData g θ P o ξ C) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (a : S.G.RationalPoint2 Ω)
    (ha : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.logDerivative D a b = ∑ b, Γ.lam i b • S.logDerivative D P b)
    (D : Derivation S.E Ω Ω) (i : Fin Γ.p) :
    ∑ b, Γ.lam i b • S.logDerivative D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a) b =
      ∑ b, Γ.lam i b • S.logDerivative D P b := by
  classical
  have hP : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    have h := S.G.map_has_coords S.homogeneous (σ : Ω →ₐ[S.k] Ω) Γ.has_transfer
    have e : (fun l => (σ : Ω →ₐ[S.k] Ω) (ξ l)) = ξ := funext fun l => hσ l
    rw [e] at h
    exact h.ext Γ.has_transfer
  choose μ hμ using exists_preimage_algebraMap_apply (S := S) σ.symm
  choose ν hν using exists_preimage_algebraMap_apply (S := S) σ
  have hconj : ∀ Q : S.G.RationalPoint2 Ω, ∑ b, Γ.lam i b • S.logDerivative D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b =
      σ (∑ b, μ (Γ.lam i b) • S.logDerivative (conjDerivation σ D) Q b) := by
    intro Q
    simp only [logDerivative_map_eq_apply_conjDerivation, Algebra.smul_def, map_sum, map_mul, hμ, AlgEquiv.apply_symm_apply]
  have hKernelVanish : ∀ v : Fin S.ω.g → S.E, (∀ j, ∑ b, Γ.lam j b * v b = 0) → ∑ b, μ (Γ.lam i b) * v b = 0 := by
    intro v hWitness
    obtain ⟨D₀, hDerivationSpec⟩ := (Γ.constant v).1 hWitness
    have hConjInvolutive : conjDerivation σ (conjDerivation σ.symm D₀) = D₀ :=
      Derivation.ext fun x => by simp [conjugate_derivation_apply]
    have hv' : ∀ j, ∑ b, Γ.lam j b * ν (v b) = 0 := by
      refine (Γ.constant _).2 ⟨conjDerivation σ.symm D₀, funext fun b => ?_⟩
      rw [← hP, logDerivative_map_eq_apply_conjDerivation, hConjInvolutive, hDerivationSpec, hν]
    apply (algebraMap S.E Ω).injective
    apply σ.injective
    calc σ (algebraMap S.E Ω (∑ b, μ (Γ.lam i b) * v b)) = algebraMap S.E Ω (∑ b, Γ.lam i b * ν (v b)) := by
          simp only [map_sum, map_mul, hμ, hν, AlgEquiv.apply_symm_apply]
      _ = σ (algebraMap S.E Ω 0) := by rw [hv' i]; simp
  obtain ⟨c, hc⟩ := exists_coeffs_of_ker_le_ker Γ.lam (fun b => μ (Γ.lam i b)) hKernelVanish
  have hCombination : ∀ w : Fin S.ω.g → Ω, ∑ b, μ (Γ.lam i b) • w b = ∑ j, c j • ∑ b, Γ.lam j b • w b := by
    intro w
    simp only [hc, Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have hPc := hconj P
  rw [hP] at hPc
  rw [hconj, hPc, hCombination, hCombination]
  simp only [ha]

end IntegralApproximationReduction

end ArithmeticResults.LogCotangent2
