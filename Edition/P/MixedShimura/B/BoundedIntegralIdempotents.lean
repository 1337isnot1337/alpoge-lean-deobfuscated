/- Reading edition
Bounds the trace of an idempotent symplectic-compatible matrix times a bounded commuting
matrix, and shows the commutant idempotent of a bounded Lie algebra has a polynomially
bounded integral multiple.
-/

import P.MixedShimura.R.RealSpansOfRationalLieAlgebras
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem exists_const_mul_pow_le_pow (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem int_matrix_bound_iff {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : Control (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [Control, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : MatrixFamily g ℤ) (x : SymplecticIndex g × SymplecticIndex g → R) (p : SymplecticIndex g × SymplecticIndex g) :
    ∑ k, ((adTensor A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * uniformHeightOrSubspace.G.modular_uniform_below_budget x - uniformHeightOrSubspace.G.modular_uniform_below_budget x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← apply_adTensor, ← show (adTensor A).map (Int.cast : ℤ → R) = adTensor (A.map (Int.cast : ℤ → R)) from adMatrix_map_ringHom (Int.castRingHom R) A]; rfl
theorem sum_transpose_mul_eq_trace {R : Type} [CommRing R] (A : MatrixFamily g ℤ) (x : SymplecticIndex g × SymplecticIndex g → R) :
    ∑ k : SymplecticIndex g × SymplecticIndex g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * uniformHeightOrSubspace.G.modular_uniform_below_budget x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem abs_trace_mul_idempotent_le (l1 : coefficientNorm2) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {ε φ : MatrixFamily g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * hcLe2 τ = hcLe2 τ * ε) (c2 : φ * hcLe2 τ = hcLe2 τ * φ) (hb : Control b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (SymplecticIndex g) + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, trace_J_mul_J, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (trace_form_nonpos_of_comm l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (trace_form_nonpos_of_comm l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (trace_form_nonpos_of_comm l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (abs_trace_le_card_mul_bound (coeff_degree_bound_mul (entryBound_mul_J (entryBound_transpose hb)) (entryBound_mul_J hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem exists_bounded_integral_idempotent (l1 : coefficientNorm2) (exists_uniform_linear_system_bound : IntegerSolutionBoundStatement) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : MatrixFamily g ℚ), Siegel2.IsAdmissibleExtension 𝔥 τ →
    SpannedByBounded 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : MatrixFamily g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      Control ((N + 2) ^ c : ℕ) e ∧ intToRat e = (q : ℚ) • ε := by
  obtain ⟨c₁, exists_uniform_linear_system_bound⟩ := exists_uniform_linear_system_bound (SymplecticIndex g × SymplecticIndex g)
  set n := Fintype.card (SymplecticIndex g)
  obtain ⟨c₂, h2⟩ := exists_const_mul_pow_le_pow (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 hErrFirst hErrSecond => ?_⟩
  let ι := {A : MatrixFamily g ℤ // Control N A ∧ intToRat A ∈ 𝔥} × (SymplecticIndex g × SymplecticIndex g)
  have cm : ∀ X : MatrixFamily g ℚ, (∀ i : ι, (intToRat i.1.1 * X - X * intToRat i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, int_matrix_bound_iff.2 b, a⟩, (i, j))) (sp hA))
  have hCommute : ∀ X : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → cast2 ℝ X * hcLe2 τ = hcLe2 τ * cast2 ℝ X := fun X h =>
    sub_eq_zero.1 (commutator_mem_of_span2 (U := ⊥) (fun A hA => by
      change cast2 ℝ X * cast2 ℝ A - cast2 ℝ A * cast2 ℝ X = 0
      rw [← cast_mul5, ← cast_mul5, h A hA, sub_self]) _ ad.2.2)
  have hCoeffBound : ∀ (i : ι) k, |adTensor i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    int_matrix_bound_iff.1 (by push_cast; exact adMatrix_entryBound_two_mul i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hPLarge : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hTotalBound : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have hPLeSq : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : MatrixFamily g ℤ // Control P φ ∧ ∀ A ∈ 𝔥, A * intToRat φ = intToRat φ * A}
  have hIdempotent : cast2 ℝ ε * cast2 ℝ ε = cast2 ℝ ε := by rw [← cast_mul5, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * cast2 ℝ ε).trace := fun φ =>
    LatticeIndexProof.trace_isInteger_of_idempotent φ.1 (cast2 ℝ ε) (intToRat φ.1 * ε).trace (by
      rw [← toR_castRat_eq_map]; change _ * (cast2 ℝ _ * _) = cast2 ℝ _ * _
      rw [← cast_mul5, ← cast_mul5, ← mul_assoc, ← hErrSecond _ φ.2.2, mul_assoc, e1]) (by rw [← trace_ratCast, cast_mul5, ← toR_castRat_eq_map]; rfl)
  choose y hy using ex
  obtain ⟨q, z, hzNonzero, hzSolves, hzSmall, hzExtra⟩ := (exists_uniform_linear_system_bound (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => adTensor i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (hCoeffBound i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (int_matrix_bound_iff.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := abs_trace_mul_idempotent_le l1 ad.1 hIdempotent (by rw [← cast_J, ← cast_mul5, ← e2, cast_mul5]; rfl) (hCommute ε hErrFirst)
          (toR_castRat_eq_map φ.1 ▸ hCommute _ φ.2.2) (entryBound_intCast_iff.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨flattenMatrix (cast2 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← toR_castRat_eq_map]; change (cast2 ℝ (intToRat i.1.1) * cast2 ℝ ε - cast2 ℝ ε * cast2 ℝ (intToRat i.1.1)) _ _ = _
        rw [← cast_mul5, ← cast_mul5, hErrFirst _ i.1.2.2]; simp
      · exact (sum_transpose_mul_eq_trace φ.1 _).trans (hy φ).symm⟩
  have hKernelSol : ∀ z : SymplecticIndex g × SymplecticIndex g → ℤ, (∀ i : ι, ∑ k, adTensor i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) = intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hTotalBound _
  refine ⟨q, uniformHeightOrSubspace.G.modular_uniform_below_budget z, hzNonzero, hzSolves.trans le, int_matrix_bound_iff.2 fun i j => (hzSmall (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε) = (intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hErrFirst A hA, hKernelSol z (fun i => by simpa using hzExtra (.inl i)) A hA]
  have d2 : ∀ φ : ι', (intToRat φ.1 * (intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have hTraceQ : (intToRat φ.1 * intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z)).trace = q * y φ :=
      (sum_transpose_mul_eq_trace φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast hzExtra (.inr φ))
    have hTraceEps : (intToRat φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_ratCast, cast_mul5, Rat.cast_intCast, hy, ← toR_castRat_eq_map]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, hTraceQ, hTraceEps, smul_eq_mul, sub_self]
  generalize intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε = δ at *
  let f : (SymplecticIndex g × SymplecticIndex g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨uniformHeightOrSubspace.G.modular_uniform_below_budget, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, hwBound, hwSpec, rfl⟩
        exact d2 ⟨uniformHeightOrSubspace.G.modular_uniform_below_budget w, int_matrix_bound_iff.2 fun i j => (hwBound (i, j)).trans (by exact_mod_cast p2), hKernelSol w hwSpec⟩)
    ((exists_uniform_linear_system_bound ι (2 * N) (fun i => adTensor i.1.1 i.2) 0 fun i => ⟨by simp, hCoeffBound i⟩).1 (flattenMatrix (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have hJSq := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold IsInfinitesimallySymplectic at s
      change (intToRat i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * intToRat i.1.1) _ _ = 0
      generalize intToRat i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + hJSq * A * j * δᵀ * j
          + j * Aᵀ * hJSq * δᵀ * j]
      rfl)
  refine cast_injective4 (K := ℝ) (((trace_form_nonpos_of_comm l1 ad.1 (hCommute δ d1)).2 ?_).trans cast_zero7.symm)
  have := trace_ratCast (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, cast_mul5, cast_mul5, cast_mul5, cast_J, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end MixedShimura2.Special2.G
