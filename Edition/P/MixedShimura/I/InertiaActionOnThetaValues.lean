/- Reading edition
Shows inertia automorphisms fix roots of unity of unit order and certain theta constants,
proves divisibility constraints from valuations, and assembles Galois descent statements
for theta values and Cartan congruences.
-/

import P.MixedShimura.C.CongruenceSymplecticActionOnTheta
import P.Siegel.S.SymplecticCongruenceIterates

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit Scheme2 intToComplex HasExactLevel placeDividesInt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma inertia_fixes_unit_roots {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {ω : ℂ} {n : ℕ} (hValNat2 : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := FrobeniusInputs.aut_fixes_root_of_unity_of_unit h hValNat2 e
lemma seq_pow_eight_mul_sq_eq_one {M : ℕ} (M0 : M ≠ 0) : Special2.seq2 M ^ (8 * M ^ 2) = 1 := by
  have := (isPrimitiveRoot_ex_inv (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, Special2.seq2]; push_cast; rfl
lemma level2 {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨hValM, hValPow7⟩ := valuation_eq_one_of_mul_eq_one4 O.valuation (valuation_natCast_le_one18 _ M) (valuation_natCast_le_one18 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at hValM, hk, (valuation_eq_one_of_mul_eq_one4 O.valuation (by simpa using valuation_natCast_le_one18 O.valuation 2)
    (valuation_natCast_le_one18 _ (2 * k)) (by rw [← hValM, hk]; congr 1; push_cast; ring)).1, hValM, hValPow7⟩
lemma inertia_fixes_theta_constants {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (hValPow7 : O.valuation (L : ℂ) = 1) : σ (Special2.seq2 L) = Special2.seq2 L ∧ σ (intToComplex (2 * L) 1) = intToComplex (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (Special2.seq2 L) = Special2.seq2 L := fun L hValPow7 =>
    inertia_fixes_unit_roots h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, hValPow7]; simp)
      (seq_pow_eight_mul_sq_eq_one (by rintro rfl; simp at hValPow7))
  refine ⟨k L hValPow7, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, hValPow7, one_mul])
  simpa only [Special2.seq2, intToComplex, Int.cast_one] using this
lemma cartan_congr_of_near {G L : ℕ} {𝔥 hPrime7 : Lie G} {u u' : MatrixFamily G ℤ} (c : CongruentMod L u u') (h : eligible L 𝔥 hPrime7 u) : eligible L 𝔥 hPrime7 u' := by
  simp only [eligible, congruent_iff_zmod_map, map_mul] at *
  rwa [← c]
lemma cartan_pow {G L : ℕ} {𝔥 : Lie G} {u : MatrixFamily G ℤ} (h : eligible L 𝔥 𝔥 u) (n : ℕ) : eligible L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [congruent_iff_zmod_map]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [congruent_iff_zmod_map, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma valuation_condition_of_product_eq_one {M : ℕ} {c₀ : LayeredIndex g M} {T : CoordinateFamily (g + r)} {O : ValuationSubring ℂ} {U : Finset (PreservesUpper g r M)} (hU : isCoveringSet U)
    {x : PreservesUpper g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = thetaCoord c₀ T c) : TaggedIndex c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (valuation_eq_one_of_mul_eq_one4 O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem galois_theta_assembly (sys : ThetaTorsionAxiomsStatement) (theta_values_galois_transform : GaloisThetaActionStatement) (act : ModularThetaTransformStatement) (isActiveSlot : GaloisTransportOfNormalizer) : LocalPlaceRelationStatement := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, zCoord, rat⟩ ⟨hFirstLift, evalLift, hBallMem, -⟩ alg hyPolar hL v1 hS uniform_period_consequence2 hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, hKField, hk, v2, hValM, hValPow7⟩ := level2 lw.1 v1
  have hPos43 := hL.pos
  have G := valuation_condition_of_product_eq_one hFirstLift evalLift (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := valuation_condition_of_product_eq_one hFirstLift hBallMem (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := theta_values_galois_transform g r M lw σ c₀ T hT T' hT' n0 (inertia_fixes_theta_constants uniform_period_consequence2 v2 hValM).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have hPos42 : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ hPos42 dvd_rfl
  have pairSupportIndicator : O.valuation (Special2.seq2 M) = 1 := valuation_eq_one_of_root_of_unity _ (by rw [hk]; positivity) (seq_pow_eight_mul_sq_eq_one (by omega))
  have z0 : Special2.seq2 M ≠ 0 := fun c => by simp [c] at pairSupportIndicator
  have := (valuation_bound_of_theta sys g r M L c₀ lw.1 hL T' hT' (Special2.seq2 M ^ e / Special2.seq2 M ^ k') O γ.1 _ v1 (by simp [pairSupportIndicator]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (inertia_fixes_theta_constants uniform_period_consequence2 v2 hValPow7).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := uniform_period_consequence2 _ (isAlgebraic_truncated sys hT n0 hk hKField (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) hPos43.ne' x)
        ((O.valuation_le_one_iff _).1 (valuationSubring_le_one_and_attained sys hT hk hKField v2 G hPos43.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, zCoord, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show Special2.seq2 M ^ e / Special2.seq2 M ^ k' * hom_isSaturated_mono L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        hom_isSaturated_mono L c₀ T' (γ.1 *ᵥ x) = (Special2.seq2 M ^ e * hom_isSaturated_mono L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          Special2.seq2 M ^ k' * hom_isSaturated_mono L c₀ T' (γ.1 *ᵥ x)) / Special2.seq2 M ^ k' by field_simp, map_div₀, map_pow, pairSupportIndicator, one_pow, div_one]).1
  exact cartan_congr_of_near (congruent_iff_zmod_map.2 ((congruent_iff_zmod_map.1 (mk.action_entry_compatible L _ hPos42 ⟨32 * L, by ring⟩)).trans (congruent_iff_zmod_map.1 this).symm))
    ((isActiveSlot g r σ T T' u 𝔲 mk hyPolar).2 L hPos43)

lemma kummer_valuation_divisibility {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {l : ℕ} (lp : l.Prime)
    (hValUnit2 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (CayleyParametrization : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (D_one_pos : 0 < D) (hWitness : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd D_one_pos.ne' l lp.ne_one
  have hLPowPos : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hLPowPos
  have hRhoNe : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow hLPowPos.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ hRhoNe).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have hMuPow : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have hOmegaPow : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have hMuNe : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at hMuPow
  have hValPow : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, hValUnit2, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ hRhoNe)),
      ← pow_left_inj₀ zero_le' zero_le' hLPowPos.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, hWitness, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (CayleyParametrization.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow hLPowPos)) c))
  have hValAux := (FrobeniusInputs.iterate_algebraic_close h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU hValAux
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, FrobeniusInputs.iterate_eigen_pow (inertia_fixes_unit_roots h hValPow hMuPow) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at hValAux
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have alpha_add_three_le_two_pow_I_two := root_of_unity_eq_one_of_valuation_sub_lt O.valuation hValPow (by
    rw [div_pow, pow_right_comm, zp _ _ q hOmegaPow, zp _ _ c (by rw [pow_right_comm, hMuPow, one_pow]), one_pow, div_one]) hValAux
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ hMuNe))] at alpha_add_three_le_two_pow_I_two
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) hMuPow ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ hMuNe, div_eq_one_iff_eq (zpow_ne_zero _ hMuNe)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← alpha_add_three_le_two_pow_I_two]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma near_pow_lift {G l m : ℕ} {h : MatrixFamily G ℤ} (c : CongruentMod l (h ^ (m * l)) 1) (n : ℕ) : CongruentMod (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have hBinomExp : ∀ (q : ℤ) (X : MatrixFamily G ℤ) (k : ℕ), ∃ Y : MatrixFamily G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := matrix_congr_iff_exists_smul.1 ih
    obtain ⟨Y, hY⟩ := hBinomExp ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine matrix_congr_iff_exists_smul.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma power_preserves_weight_congruence {L : ℕ} {a : MatrixFamily (g + r) ℤ} (h : adjointProjector L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : AuxVar2 (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [wt_mulVec_of_adjoint h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (sixteen_dvd_pp_sub h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := exists_eq_zsmul_of_dvd_entries (dvd_mulVec_low_sub h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma int_matrix_to_rat_zsmul {G : ℕ} (k : ℤ) (A : MatrixFamily G ℤ) : intToRat (k • A) = (k : ℚ) • intToRat A := by
  ext i j; simp only [intToRat, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma int_matrix_to_rat_add {G : ℕ} (A B : MatrixFamily G ℤ) : intToRat (A + B) = intToRat A + intToRat B := by
  ext i j; simp only [intToRat, map_apply, Matrix.add_apply, Int.cast_add]
lemma level_condition_zsmul_of_eligible_sq {G L : ℕ} (hPos43 : L ≠ 0) {𝔥 : Lie G} {N : MatrixFamily G ℤ} (h : eligible (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    BoundedCoefficients L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, hDataZ⟩ := matrix_congr_iff_exists_smul.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at hDataZ
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • hDataZ
  have hMemH : intToRat C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, int_matrix_to_rat_add, int_matrix_to_rat_zsmul, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hPos43)] at this
  refine ⟨k • C, int_matrix_to_rat_zsmul k C ▸ 𝔥.smul_mem _ hMemH, matrix_congr_iff_exists_smul.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem galois_descent_assembly (sys : ThetaTorsionAxiomsStatement) (theta_values_galois_transform : GaloisThetaActionStatement) (isActiveSlot : GaloisTransportOfNormalizer) (aut : F.domainAutomorphismProperties) : TameRamificationLevelStatement := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, hFixed, hy⟩ n0 hyPolar lp lt v1 hPiZeroIff hPiNeZero hValPi hEntrywise pairSupportIndicator la
  obtain ⟨κ, hKappaMem, hκ, v2, hValM, hValUnit2⟩ := level2 lw.1 v1
  have hLPos := lp.pos
  have rk : ∀ c, thetaCoord c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have hValPow7 : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, hValUnit2, one_pow]
  have hCoprime : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos hLPos _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact hPiNeZero (zero_pow p1.ne')
  have ta := (isAlgebraic_of_mem_base k hPiZeroIff).of_pow p1
  obtain ⟨q, q0, hqSpec⟩ := exists_nat_valuation_lt_one2 O (isAlgebraic_of_mem_base k hPiZeroIff) hPiNeZero hValPi
  obtain ⟨σ, fx, uniform_period_consequence2, ne⟩ := exists_poly_derivation_extends k (isAut_of aut) O q0 hqSpec (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at hValPi hEntrywise
    have hValLtOne := (pow_lt_one_iff_of_nonneg zero_le' hLPos.ne').1 hValPi
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) hValLtOne
      lp.one_lt).not_ge (e.symm.le.trans (hEntrywise b hb (e.trans_lt hValLtOne)))
  have pr := isPrimitiveRoot_ex_inv p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ hPiZeroIff, div_self hPiNeZero])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hLPos.ne'
    rw [← ex_intCast]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := theta_values_galois_transform g r M lw σ c₀ T hT T hT n0 (fx _ hFixed) fun c => fx _ (rk c)
  have hExistsM : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ CongruentMod (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N hNPos d => by
    obtain ⟨h', alpha_add_three_le_two_pow_I_two⟩ := exists_inverse_mod3 (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N hNPos d).1 (inertia_fixes_theta_constants uniform_period_consequence2 v2 hValUnit2).2).2.1 i j)
    rw [congruent_iff_zmod_map, map_mul, map_one] at alpha_add_three_le_two_pow_I_two
    obtain ⟨m, lm, hm⟩ := FrobeniusInputs.exists_pow_eq_one_mod_prime lp (by simp; omega) (IsUnit.of_mul_eq_one _ alpha_add_three_le_two_pow_I_two)
    exact ⟨m, lm, near_pow_lift (by rw [congruent_iff_zmod_map, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => isAlgebraic_truncated sys hT n0 hκ hKappaMem (fun c => isAlgebraic_of_mem_base k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) CayleyParametrization => kummer_valuation_divisibility (U := U) (n := ν) (D := D) (q := q) (c := c) uniform_period_consequence2 lp hValUnit2 t0 ta CayleyParametrization
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at pairSupportIndicator
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo hValPow7 hCoprime om hExistsM ha tm pairSupportIndicator ⊢
  have hPos43 := lo.pos
  have hLCastNeZero : (L : ℤ) ≠ 0 := by omega
  have hPos42 : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := hExistsM _ hPos42 ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ hPos42 (Dvd.intro _ rfl)
  replace pm := pm (inertia_fixes_theta_constants uniform_period_consequence2 v2 hValPow7).2
  have cr := cartan_pow (cartan_congr_of_near (mk.action_entry_compatible (L ^ 2) _ hPos42 ⟨32 * l ^ 2, by ring⟩)
    ((isActiveSlot g r σ T T u 𝔲 mk hyPolar).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := matrix_congr_iff_exists_smul.1 hm
  obtain ⟨hWidthBound, hTwoMulDist, hTernaryWeights⟩ := power_preserves_weight_congruence pm (m * L)
  obtain ⟨Z, hDataZ⟩ := matrix_congr_iff_exists_smul.1 (FrobeniusInputs.symplectic_pow pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (hom_isSaturated_mono L c₀ T x ^ (8 * M ^ 2)) = hom_isSaturated_mono L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, seq_pow_eight_mul_sq_eq_one (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at hWidthBound hTwoMulDist hTernaryWeights
  rw [hN] at cr hDataZ
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), hCoprime _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    level_condition_zsmul_of_eligible_sq hPos43.ne' cr _, fun a η D j ⟨D_one_pos, hWitness⟩ => ?_⟩
  · have hLNotDvdM : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have hLNotDvdEight : ¬ l ∣ 8 := fun e => hLNotDvdM (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul hLNotDvdEight fun e => hLNotDvdM (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at hDataZ
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ hLCastNeZero (by beta_reduce; linear_combination (norm := module) hDataZ)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := hTernaryWeights j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ hLCastNeZero (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η := ⟨_, rfl⟩
    rw [← hx] at hWitness
    have S := (truncated_block_and_nonvanishing sys hPos43.ne' hT n0).1
    have hCoprimeSixteen : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := exists_eq_zsmul_of_dvd_entries fun i => hCoprimeSixteen.dvd_of_dvd_mul_left (by
      have := hTwoMulDist x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (hom_isSaturated_mono L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * toFamily2 (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.change_support_weight_bound x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using hWidthBound x),
          mul_pow, _root_.zpow_mul, ← om, ← intToComplex_eq_ex_pow hPos43.ne', ← char_natMul_eq_pow S.pure, pairing_smul_left4]
        congr 2; rw [hκ]; push_cast; ring) D_one_pos (by
        rw [map_pow, pow_right_comm, hWitness, pairSupportIndicator, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * toFamily2 (N *ᵥ a) (toGeometricPoint3 η) + 8 * toFamily2 (N *ᵥ toGeometricPoint3 η) a + 4 * L * toFamily2 (N *ᵥ toGeometricPoint3 η) (toGeometricPoint3 η))), s,
      hCoprime s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, pairing_add_left4, pairing_add_right2, pairing_smul_left4, pairing_smul_right4] at e ⊢
    push_cast at e ⊢
    linear_combination e

end MixedShimura2.ValuationGaloisDescent
