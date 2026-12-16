/- Reading edition
Constructs scaled integer-coefficient auxiliary polynomials over bounded exponent boxes,
bounds their degree and values at integral points, and picks a degree by counting,
assembling these into auxiliary determinant bounds.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces
import P.AdditionalResults.A.AuxiliaryPolynomialSiegelConstruction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.AuxiliaryPolynomialConstruction

open Filter Topology

noncomputable section

def dropPrefix {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def zeroPadPrefix {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem padShift_dropShift_eq_truncate {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : zeroPadPrefix s (dropPrefix s u) = bounded_specialization_none s u := by
  funext i
  simp only [zeroPadPrefix, dropPrefix, bounded_specialization_none]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def padShiftLinear {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := zeroPadPrefix s
  map_add' a b := by
    funext i
    simp only [zeroPadPrefix, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [zeroPadPrefix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def pullbackReduced {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (zeroPadPrefix s w.2.2))

theorem analyticAt_pullbackTail {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (pullbackReduced s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ padShiftLinear s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : pullbackReduced s A φ = φ ∘ ⇑L := by
    funext w
    simp [pullbackReduced, L, padShiftLinear]
  rw [h3]
  exact h2.comp h1

def reducedCoords {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, dropPrefix s (A w.2.2))

theorem continuous_tailProjection {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (reducedCoords (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have hWitness : Continuous (fun u : Fin N → ℂ => dropPrefix s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (hWitness.comp (hA.comp continuous_snd.snd)))

theorem tailProjection_zero {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    reducedCoords (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [reducedCoords, dropPrefix]

def constrainedValue {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem analyticAt_monomialProduct {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (constrainedValue (r := r) (p := p) J β) 0 := by
  unfold constrainedValue
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem norm_triple_lt {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def boundedExponentBox (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem card_boxExponents (k D : ℕ) : (boundedExponentBox k D).card = (D + 1) ^ k := by
  simp [boundedExponentBox, Fintype.card_piFinset]

theorem mem_boxExponents_iff {k D : ℕ} {β : Fin k → ℕ} : β ∈ boundedExponentBox k D ↔ ∀ i, β i ≤ D := by
  simp [boundedExponentBox, Fintype.mem_piFinset]

def taylorPoly (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ boundedExponentBox k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem eval_auxPoly (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (taylorPoly k D T ω) =
      ∑ β ∈ boundedExponentBox k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [taylorPoly, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem scaledAuxPoly_ne_zero (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ boundedExponentBox k D, ω β ≠ 0) : taylorPoly k D T ω ≠ 0 := by
  classical
  obtain ⟨hPartA, hPartB, hPowNeZero⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm hPartA)) h0
  rw [MvPolynomial.coeff_zero, taylorPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single hPartA] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω hPartA : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, hPartA i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hPowNeZero) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd hPartB h

theorem totalDegree_scaledAuxPoly_le (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (taylorPoly k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := mem_boxExponents_iff.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem eval_scaledAuxPoly_intCast (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (taylorPoly k D T ω) = ((∑ β ∈ boundedExponentBox k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [eval_auxPoly]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem int_eq_zero_of_norm_lt_one (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem exists_degree_siegel_count (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have hc0GeOne : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ≤ c0 * (D + 1) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2 * k * D + 3) / η by positivity)
    have h2 : (2 * k * D + 3 : ℝ) / η ≤ (2 * k + 3) / η * (D + 1) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h3 : c0 * (D + 1) = (2 * k + 3) / η * (D + 1) + (D + 1) := by rw [hc0]; ring
    linarith
  have hbase : (1:ℝ) ≤ c0 * (D + 1) := by nlinarith
  have key : ((8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b : ℕ) : ℝ) ≤ (((D + 1) ^ k : ℕ) : ℝ) := by
    push_cast
    have hEightNNonneg : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) hEightNNonneg
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) hEightNNonneg
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem norm_weighted_sum_le {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (IsTaylorDominated X IsSpecialPoint e ε0 : ℝ) (boundedVec : Γ → ℂ) (unitCoeffs : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (hAnalytic26 : 0 < IsTaylorDominated) (hX : 0 ≤ X) (hMNonneg23 : 0 ≤ IsSpecialPoint) (he : 0 ≤ e)
    (hTauNonneg : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ IsTaylorDominated) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖boundedVec γ‖ ≤ IsSpecialPoint) (hNormLeOne2 : ∀ α, ‖unitCoeffs α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * unitCoeffs α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / IsTaylorDominated : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * boundedVec γ‖ ≤
      IsTaylorDominated * (Fintype.card Γ * Fintype.card K * (IsSpecialPoint * ε0)) +
        B.card * (X * IsTaylorDominated * (Fintype.card Γ * (e * IsSpecialPoint))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, boundedVec γ * unitCoeffs α *
      ((IsTaylorDominated : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / IsTaylorDominated : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * unitCoeffs α) * boundedVec γ := ⟨_, rfl⟩
  have hTPowNeZero : (IsTaylorDominated : ℂ) ≠ 0 := by exact_mod_cast hAnalytic26.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * unitCoeffs α * boundedVec γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * unitCoeffs α * boundedVec γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * unitCoeffs α * boundedVec γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * boundedVec γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * unitCoeffs α * boundedVec γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * unitCoeffs α) * boundedVec γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ IsTaylorDominated * (Fintype.card Γ * Fintype.card K * (IsSpecialPoint * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, boundedVec γ * unitCoeffs α *
          ((IsTaylorDominated : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / IsTaylorDominated : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ gammaIdx : Γ, ∑ _α : K, IsSpecialPoint * (IsTaylorDominated * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAnalytic26]
          have h1 : ‖boundedVec γ‖ * ‖unitCoeffs α‖ ≤ IsSpecialPoint := by
            calc ‖boundedVec γ‖ * ‖unitCoeffs α‖ ≤ IsSpecialPoint * 1 := mul_le_mul (hM γ) (hNormLeOne2 α) (norm_nonneg _) hMNonneg23
              _ = IsSpecialPoint := mul_one _
          have h2 : IsTaylorDominated * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / IsTaylorDominated : ℝ) : ℂ) * ch β γ α)‖ ≤ IsTaylorDominated * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) hAnalytic26.le
          exact mul_le_mul h1 h2 (by positivity) hMNonneg23
      _ = IsTaylorDominated * (Fintype.card Γ * Fintype.card K * (IsSpecialPoint * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * IsTaylorDominated * (Fintype.card Γ * (e * IsSpecialPoint))) := by
    rw [hR]
    have hTermBound : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * unitCoeffs α) * boundedVec γ‖ ≤ X * IsTaylorDominated * (Fintype.card Γ * (e * IsSpecialPoint)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hTauNonneg β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * unitCoeffs α) * boundedVec γ‖ ≤ Fintype.card Γ * (e * IsSpecialPoint) := by
        calc _ ≤ ∑ gammaIdx : Γ, e * IsSpecialPoint := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * IsSpecialPoint) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * IsTaylorDominated := mul_le_mul (hω β hβ) (hτ β hβ) (hTauNonneg β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX hAnalytic26.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * unitCoeffs α) * boundedVec γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * IsTaylorDominated * (Fintype.card Γ * (e * IsSpecialPoint)) := Finset.sum_le_sum hTermBound
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem auxiliary_bounds_of_finiteness (hF : triangularDivision) : GramDeterminantBounds := by
  intro hSetup N ℓ s k T hT S π A P hBase hTower hk hsk J hJSpec9 hInt
  obtain ⟨-, -, hSetup4, -⟩ := hSetup
  obtain ⟨η, hη, hBaseSpec⟩ := hBase
  obtain ⟨hsN, hTowerSpec, hTChar⟩ := hTower
  have hGerm : isTriangularSystem A P := ⟨hsN, fun j => ⟨(hTChar j).1, (hTChar j).2.1, (hTChar j).2.2.1⟩⟩
  obtain ⟨n, M, hM, hFSpec⟩ := hF π.r π.p N s A P hGerm
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := exists_degree_siegel_count k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have hnPrimePos : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have hEtaMulLower : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH hPhiSpec22 using fun β : Fin k → ℕ =>
    hFSpec (constrainedValue (r := π.r) (p := π.p) J β) (analyticAt_monomialProduct J β)
  choose C c hMemA hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    hSetup4 (Fin π.r) (Fin π.p) (Fin (N - s)) (pullbackReduced s A (φ β γ)) (analyticAt_pullbackTail s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ boundedExponentBox k D,
      constrainedValue J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => hPhiSpec22 β
  have hEventuallyNear : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ boundedExponentBox k D, ∀ γ,
      φ β γ w = pullbackReduced s A (φ β γ) (reducedCoords s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [pullbackReduced, reducedCoords, padShift_dropShift_eq_truncate]
  have hEventuallyAll := (Filter.eventually_all_finset (boundedExponentBox k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((continuous_tailProjection (r := π.r) (p := π.p) s A).tendsto' 0 0 (tailProjection_zero s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, hBallSpec⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (hEventuallyNear.and hEventuallyAll)))
  obtain ⟨coeffBound, hBoundEq2⟩ : ∃ coeffBound : ℝ, coeffBound = ∑ β ∈ boundedExponentBox k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have hCoeffBoundNonneg : 0 ≤ coeffBound := by rw [hBoundEq2]; positivity
  have hCoeffBound : ∀ β ∈ boundedExponentBox k D, ∀ γ, |C β γ| ≤ coeffBound := by
    intro β hβ γ
    rw [hBoundEq2]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ boundedExponentBox k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨matrixBound, hMatrixBoundEq⟩ : ∃ matrixBound : ℝ, matrixBound = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have hMatrixBoundNonneg : 0 ≤ matrixBound := by rw [hMatrixBoundEq]; positivity
  have hMatrixTermLe : ∀ γ, ‖M γ 0‖ + 1 ≤ matrixBound := fun γ => by
    rw [hMatrixBoundEq]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have hALipschitz : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨monomialCount, hMonomialCount⟩ : ∃ monomialCount : ℕ, monomialCount = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * matrixBound + 2 * monomialCount * coeffBound + 7 := ⟨_, rfl⟩
  have hc1Nonneg : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = monomialCount * (c1 * (n * (matrixBound * (coeffBound * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have hK0Nonneg : 0 ≤ K0 := by rw [hK0]; positivity
  have hTNegPowTendsto : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) PointCountHypotheses (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have hEtaNPos : 0 < η * n' := mul_pos hη (by exact_mod_cast hnPrimePos)
  have hTLarge : ∀ᶠ m in PointCountHypotheses, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have hLamSmall : ∀ᶠ m in PointCountHypotheses, ‖π.lam m‖ < ε := by
    have := π.tendsto2.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have hTNegPowSmall : ∀ᶠ m in PointCountHypotheses, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (hTNegPowTendsto η hη)).2 _ (lt_min hε (by positivity))
  have hEventuallySmall : ∀ᶠ m in PointCountHypotheses, T m ^ (-(η * n')) < ε := (tendsto_order.1 (hTNegPowTendsto _ hEtaNPos)).2 ε hε
  have hEventuallyNorm : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := hBaseSpec
  have hEventuallyNu : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ‖π.nu2 m x.2‖ ≤ T m ^ (-(η * n')) := hTowerSpec (η * n')
  have hEventuallyIntegral : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, isScaledIntegral T J m x := hInt
  have hEventuallyVanish : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (hTChar j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [hTLarge, hLamSmall, hTNegPowSmall, hEventuallySmall, hEventuallyNorm, hEventuallyNu, hEventuallyIntegral, hEventuallyVanish] with m h1 h2 h3 h4 h5 h6 h7 hKey20
  have hTGeOne : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have hTPos : 0 < T m := by linarith
  obtain ⟨IsTaylorDominated, hAnalytic26⟩ : ∃ IsTaylorDominated : ℝ, IsTaylorDominated = T m ^ (k * D) := ⟨_, rfl⟩
  have hOneLePower : 1 ≤ IsTaylorDominated := by rw [hAnalytic26]; exact one_le_pow₀ hTGeOne
  have hτ : ∀ β ∈ boundedExponentBox k D, T m ^ (∑ i, β i) ≤ IsTaylorDominated := by
    intro β hβ
    rw [hAnalytic26]
    apply pow_le_pow_right₀ hTGeOne
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => mem_boxExponents_iff.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact norm_triple_lt _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ boundedExponentBox k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ coeffBound := fun β hβ γ α =>
    (((hBallSpec hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (hCoeffBound β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, hTauDef⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, hCoeffFormula2⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / IsTaylorDominated : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have hChBound : ∀ β ∈ boundedExponentBox k D, ∀ γ α, ‖ch β γ α‖ ≤ coeffBound := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using hCoeffBoundNonneg
  have hTauNonneg3 : ∀ β ∈ boundedExponentBox k D, 0 ≤ τ β := fun β _ => by rw [hTauDef]; exact pow_nonneg hTPos.le _
  have hτ' : ∀ β ∈ boundedExponentBox k D, τ β ≤ IsTaylorDominated := fun β hβ => by rw [hTauDef]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ boundedExponentBox k D, ‖cf q β‖ ≤ coeffBound := by
    intro q β hβ
    rw [hCoeffFormula2]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hTauRatioLe : |τ β / IsTaylorDominated| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hTauNonneg3 β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul hTauRatioLe (hChBound β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hMatrixProductNonneg : 0 ≤ 4 * IsTaylorDominated * Q * matrixBound :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) hMatrixBoundNonneg
  have hCoeffProductNonneg : 0 ≤ 2 * (monomialCount : ℝ) * coeffBound := mul_nonneg (by positivity) hCoeffBoundNonneg
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * IsTaylorDominated * Q * matrixBound + 2 * monomialCount * coeffBound + 6⌉₊ := ⟨_, rfl⟩
  have hXLower : 4 * IsTaylorDominated * Q * matrixBound + 2 * monomialCount * coeffBound + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have hXUpper : (X : ℝ) < 4 * IsTaylorDominated * Q * matrixBound + 2 * monomialCount * coeffBound + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have hXGeSix : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hCardEq : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (boundedExponentBox k D).card = monomialCount := by rw [hMonomialCount]; exact card_boxExponents k D
  have hcard := ModularUnlikelyIntersections.H.AuxiliaryPolynomialProof.siegel_pigeonhole_count_lt X (boundedExponentBox k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) coeffBound hCoeffBoundNonneg hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, hCardEq, hMonomialCount, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, hMonomialCount]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, hOmegaNeZero, hOmegaBound, hOmegaSolves⟩ := ModularUnlikelyIntersections.H.AuxiliaryPolynomialProof.exists_small_integer_linear_combination (boundedExponentBox k D) cf coeffBound hcf X hX1 hcard
  refine ⟨taylorPoly k D (T m) ω, scaledAuxPoly_ne_zero k D (T m) ω hTPos.ne' hOmegaNeZero, totalDegree_scaledAuxPoly_le k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := eval_scaledAuxPoly_intCast k D (T m) ω (fun i => x.1 (J i)) z hz
  have hArgNear : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact norm_triple_lt _ _ _ _ h2 ((h6 x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, hMData, hDeg, hMTail⟩ := hBallSpec hArgNear
  have hWitness : ‖dropPrefix s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have hProjNormLe : ‖dropPrefix s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact hProjNormLe.trans ((hALipschitz x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖dropPrefix s (A x.1)‖ ≤ 1 := by
    have hTNegPowLt : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg hTPos.le _
    rw [lt_div_iff₀ (by linarith)] at hTNegPowLt
    have hExpand : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact hWitness.trans this
  have hEvalEq : MvPolynomial.eval (fun i => x.1 (J i)) (taylorPoly k D (T m) ω) =
      ∑ β ∈ boundedExponentBox k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [eval_auxPoly]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := hMData β hβ
    have hSumZero : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hKey20 x hx j, mul_zero]
    rw [hSumZero, add_zero] at hs
    rw [← hs]
    simp only [constrainedValue, PointFamilyParameters.arg]
    push_cast
    ring
  obtain ⟨unitCoeffs, hParamPointEq⟩ : ∃ unitCoeffs : (Fin (N - s) → Fin n') → ℂ,
      unitCoeffs = fun α => ∏ i, dropPrefix s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨boundedVec, hMatrixValueEq⟩ : ∃ boundedVec : Fin n → ℂ, boundedVec = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, hPhiValueEq⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have hNormLeOne2 : ∀ α, ‖unitCoeffs α‖ ≤ 1 := by
    intro α
    rw [hParamPointEq]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have hEntryBound : ∀ γ, ‖boundedVec γ‖ ≤ matrixBound := fun γ => by
    rw [hMatrixValueEq]; exact (hMb γ).trans (hMatrixTermLe γ)
  have he0 : 0 ≤ coeffBound * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg hCoeffBoundNonneg (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg hTPos.le _)) _)
      (Real.rpow_nonneg hTPos.le _))
  have hApproxErr : ∀ β ∈ boundedExponentBox k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * unitCoeffs α‖ ≤
      coeffBound * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (hMTail β hβ γ).2
    beta_reduce at hT'
    rw [← hDeg β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * unitCoeffs α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (reducedCoords s A (π.arg m x)).1 *
          ∏ i, (reducedCoords s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, hParamPointEq]
      beta_reduce
      split_ifs <;> simp [reducedCoords, PointFamilyParameters.arg]
    rw [hsum, hPhiValueEq]
    beta_reduce
    refine hT'.trans ?_
    have hFirstCompSmall : ‖(reducedCoords s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := h6 x hx
    have hSecondCompPow : ‖(reducedCoords s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) hWitness n'
    have hpos : 0 ≤ ‖(reducedCoords s A (π.arg m x)).2.2‖ ^ n' + ‖(reducedCoords s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(reducedCoords s A (π.arg m x)).2.2‖ ^ n' + ‖(reducedCoords s A (π.arg m x)).2.1‖)
        ≤ coeffBound * (‖(reducedCoords s A (π.arg m x)).2.2‖ ^ n' + ‖(reducedCoords s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hCoeffBound β hβ γ)) hpos
      _ ≤ coeffBound * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add hSecondCompPow hFirstCompSmall) hCoeffBoundNonneg
  have hOmegaAbsLe : ∀ β ∈ boundedExponentBox k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast hOmegaBound β
  have hL : ∀ γ α, ‖∑ β ∈ boundedExponentBox k D, (ω β : ℂ) * (((τ β / IsTaylorDominated : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := hOmegaSolves (γ, α)
    rw [hCoeffFormula2] at h
    exact h
  have hMainEstimate := norm_weighted_sum_le (boundedExponentBox k D) ω τ IsTaylorDominated X matrixBound
    (coeffBound * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) boundedVec unitCoeffs ch φv
    (by linarith) (Nat.cast_nonneg _) hMatrixBoundNonneg he0 hTauNonneg3 hτ' hOmegaAbsLe hEntryBound hNormLeOne2 hApproxErr hL
  have hEvalEq2 : MvPolynomial.eval (fun i => x.1 (J i)) (taylorPoly k D (T m) ω) =
      ∑ β ∈ boundedExponentBox k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * boundedVec γ := by
    rw [hEvalEq, hTauDef, hPhiValueEq, hMatrixValueEq]
  rw [← hEvalEq2] at hMainEstimate
  have hCardFun : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, hCardFun, hBc] at hMainEstimate
  have hXPos : (0 : ℝ) < X := by linarith
  have hQEq : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have hHalfBound : IsTaylorDominated * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (matrixBound * (2 / X))) ≤ 1 / 2 := by
    rw [show IsTaylorDominated * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (matrixBound * (2 / X))) = 2 * (IsTaylorDominated * Q * matrixBound) / X by
      rw [hQEq]; field_simp]
    rw [div_le_iff₀ hXPos]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hTPos.le _
  have hPowExpand : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul hTPos.le]
    congr 2
    ring
  have huTPowLe : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le hTGeOne
      push_cast
      linarith
    rw [Real.rpow_neg hTPos.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos hTPos _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have hXLeC1 : (X : ℝ) ≤ c1 * IsTaylorDominated := by
    have h7 : 2 * (monomialCount : ℝ) * coeffBound + 7 ≤ (2 * monomialCount * coeffBound + 7) * IsTaylorDominated :=
      le_mul_of_one_le_right (by linarith) hOneLePower
    have hKey20 : c1 * IsTaylorDominated = 4 * IsTaylorDominated * Q * matrixBound + (2 * monomialCount * coeffBound + 7) * IsTaylorDominated := by rw [hc1]; ring
    linarith
  have hErrorBound : (monomialCount : ℝ) * (X * IsTaylorDominated * (n * (coeffBound * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * matrixBound)))
      < 1 / 2 := by
    rw [hPowExpand, ← hu]
    have hy0 : 0 ≤ IsTaylorDominated ^ 2 * u := by positivity
    have hyT : IsTaylorDominated ^ 2 * u * T m ≤ 1 := by
      have hTLeCube : T m ≤ T m ^ 3 := le_self_pow₀ hTGeOne (by norm_num)
      calc IsTaylorDominated ^ 2 * u * T m ≤ IsTaylorDominated ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left hTLeCube hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [hAnalytic26]; ring
        _ ≤ 1 := huTPowLe
    have hErrorLeK0 : (monomialCount : ℝ) * (X * IsTaylorDominated * (n * (coeffBound * (a ^ n' * u + u) * matrixBound))) ≤ K0 * (IsTaylorDominated ^ 2 * u) := by
      rw [hK0]
      have hErrNonneg : 0 ≤ (monomialCount : ℝ) * (IsTaylorDominated * (n * (coeffBound * (a ^ n' * u + u) * matrixBound))) := by positivity
      calc (monomialCount : ℝ) * (X * IsTaylorDominated * (n * (coeffBound * (a ^ n' * u + u) * matrixBound)))
          = (X : ℝ) * ((monomialCount : ℝ) * (IsTaylorDominated * (n * (coeffBound * (a ^ n' * u + u) * matrixBound)))) := by ring
        _ ≤ (c1 * IsTaylorDominated) * ((monomialCount : ℝ) * (IsTaylorDominated * (n * (coeffBound * (a ^ n' * u + u) * matrixBound)))) :=
          mul_le_mul_of_nonneg_right hXLeC1 hErrNonneg
        _ = _ := by ring
    refine hErrorLeK0.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (IsTaylorDominated ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right hK0Nonneg hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (taylorPoly k D (T m) ω)‖ < 1 := by
    push_cast at hMainEstimate
    refine hMainEstimate.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [int_eq_zero_of_norm_lt_one _ hlt, Int.cast_zero]

end

end ModularFiniteness.F.AuxiliaryPolynomialConstruction
