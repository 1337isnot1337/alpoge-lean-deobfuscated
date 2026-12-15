/- Reading edition
Introduces paired Fourier expansions in exponential trace characters whose coefficients
are related by a field automorphism, closes them under sums, products and polynomials, and
applies this to scaled theta constants.
-/

import P.Siegel.G.GaloisTransportOfThetaFunctions
import P.Siegel.R.RiemannThetaSeriesConvergence
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def exTraceFactor (N : ℕ) (τ : CoordinateFamily g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((hMem8 G * τ).trace / (2 * N ^ 2))
theorem expTrace_add (τ : CoordinateFamily g) (G G' : Matrix (Fin g) (Fin g) ℤ) : exTraceFactor N τ (G + G') = exTraceFactor N τ G * exTraceFactor N τ G' := by
  simp [exTraceFactor, add_mul, add_div, ex_add]
def modulusBound (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : CoordinateFamily g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ siegelProof g,
      HasSum (fun ξ => b ξ * exTraceFactor N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * exTraceFactor N τ (G ξ)) (F' τ)
theorem constant_conjugateExpansion (c : ℂ) : modulusBound (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [exTraceFactor, ex_zero] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem modulusBound.add {F F' H H' : CoordinateFamily g → ℂ} (h : modulusBound N σ F F') (h' : modulusBound N σ H H') :
    modulusBound N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨SecondIndex, G', b', b1, b2, hPolyBound14⟩ := h'
  refine ⟨Ξ ⊕ SecondIndex, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, b1], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (hPolyBound14 τ hτ).1, HasSum.sum (a3 τ hτ).2 (hPolyBound14 τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((b2 C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem hasSum_congr2 {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem hasSum_prod_mul {Ξ SecondIndex : Type} {f : Ξ → ℂ} {f' : SecondIndex → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × SecondIndex => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem modulusBound.mul {F F' H H' : CoordinateFamily g → ℂ} (h : modulusBound N σ F F') (h' : modulusBound N σ H H') :
    modulusBound N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨SecondIndex, G', b', b1, b2, hPolyBound14⟩ := h'
  refine ⟨Ξ × SecondIndex, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (b1 _).2⟩,
    fun C => ((a2 C).prod (b2 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (b1 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (b1 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [expTrace_add, mul_mul_mul_comm (b _)] using hasSum_prod_mul (a3 τ hτ).1 (hPolyBound14 τ hτ).1
  · simpa only [expTrace_add, map_mul, mul_mul_mul_comm (σ (b _))] using hasSum_prod_mul (a3 τ hτ).2 (hPolyBound14 τ hτ).2
theorem polynomial_conjugateExpansion {κ : Type} {f f' : CoordinateFamily g → κ → ℂ} (h : ∀ c, modulusBound N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : modulusBound N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using constant_conjugateExpansion c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem modulusBound.topPath (hN : 0 < N) {F F' : CoordinateFamily g → ℂ} (h : modulusBound N σ F F') (h0 : ∀ τ ∈ siegelProof g, F τ = 0) {τ : CoordinateFamily g}
    (hτ : τ ∈ siegelProof g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := fourier_coeff_hasSum_zero (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : CoordinateFamily g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ siegelProof g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, exTraceFactor, exTraceFactor, ← ex_add]
    congr 2
    have e1 : (hMem8 (G ξ) * S).trace = (hMem8 (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← intToComplex_transpose, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (hMem8 (G ξ) * Sᵀ).trace = matrixCentralizer (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ realPeriodCoords t := by
      simp [trace, mul_apply, dotProduct, intVecToComplex_apply, realPeriodCoords, S, intToComplex_apply, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * exTraceFactor N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * exTraceFactor N τ G₀)).2 ?_
      refine hasSum_congr2 (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show exTraceFactor N τ G₀ ≠ 0 from ex_ne_zero _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * exTraceFactor N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine hasSum_congr2 h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def degree4 (g : ℕ) (k : ℤ) : MatrixFamily g ℤ := fromBlocks (k • 1) 0 0 1
theorem scaleMatrix_mulVec_inl (k : ℤ) (y : SymplecticIndex g → ℤ) : (degree4 g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [degree4, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem scaleMatrix_mulVec_inr (k : ℤ) (y : SymplecticIndex g → ℤ) : (degree4 g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [degree4, fromBlocks_mulVec]
theorem scalarBlock_one : degree4 g 1 = 1 := by simp [degree4]
theorem thetaTerm_scaled_eq (hN : 0 < N) (τ : CoordinateFamily g) (y : SymplecticIndex g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • matrixCentralizer (degree4 g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        exTraceFactor N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • matrixCentralizer (degree4 g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • matrixCentralizer (y ∘ .inl) := by
    rw [← intVecToComplex_zsmul, ← scaleMatrix_mulVec_inl]; rfl
  have e2 : ((N : ℂ)⁻¹ • matrixCentralizer (degree4 g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • matrixCentralizer (y ∘ .inr) := by rw [← scaleMatrix_mulVec_inr k y]; rfl
  have hSubSmulEq : matrixCentralizer n - (N : ℂ)⁻¹ • matrixCentralizer (y ∘ .inr) = (N : ℂ)⁻¹ • matrixCentralizer ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, intVecToComplex_zsmul, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, hSubSmulEq, exTraceFactor, ← ex_add]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have hTraceVecMulVec : (hMem8 (vecMulVec w w) * τ).trace = matrixCentralizer w ⬝ᵥ τ *ᵥ matrixCentralizer w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, intVecToComplex_apply, intToComplex_apply, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [hTraceVecMulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, intCast_dotProduct]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem thetaConstant_galois_conjugateExpansion (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : SymplecticIndex g → ℤ) :
    modulusBound N σ (fun τ => complexEquality τ ((N : ℂ)⁻¹ • matrixCentralizer y)) fun τ => complexEquality τ ((N : ℂ)⁻¹ • matrixCentralizer (degree4 g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (summable_norm_term2 hτ ((N : ℂ)⁻¹ • matrixCentralizer y)).of_norm.hasSum
    refine hasSum_congr2 this fun n => ?_
    have := thetaTerm_scaled_eq hN τ y 1 n
    rwa [scalarBlock_one, one_mulVec, Int.cast_one] at this
  · have := (summable_norm_term2 hτ ((N : ℂ)⁻¹ • matrixCentralizer (degree4 g k *ᵥ y))).of_norm.hasSum
    refine hasSum_congr2 this fun n => ?_
    rw [thetaTerm_scaled_eq hN, galois_exp_zmul hk]

end Siegel2.GaloisActionOnDomainPoints
