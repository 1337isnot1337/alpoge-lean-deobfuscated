/- Reading edition
Rewrites products of auxiliary functions over invariant families as weighted Hecke
products of j-differences and derives an upper bound on vanishing using compatible
matrices.
-/

module
public import P.AdditionalResults.A.AuxiliaryFunctionVanishingLowerBound
public import P.AdditionalResults.M.MatrixOrthogonalityAndOrbitCounts
import all P.Consequences.H.HeckeProductFromTriangularCoefficientsPart2
import all P.Consequences.N.NonvanishingNearCuspEstimatesPart2
import all P.Consequences.H.HeckeProductFactorizationPart2
import all P.Consequences.C.CompatibleMatrixSumsAndNonvanishing

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p} {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p} {R : LevelSubspace p → ℍ → ℍ → ℂ}

variable {ι : Type} [Fintype ι] {V : ι → LevelSubspace p}

def IsInvariantFamily (V : ι → LevelSubspace p) (t : ℕ × ℕ) : Prop :=
  (∀ z, (V z).IsAdmissible13 t) ∧ ∀ g h : SL(2, ZMod p), ∃ e : ι ≃ ι, ∀ z, V (e z) = g.1 * V z * h.1
def triangularWeight2 (V : ι → LevelSubspace p) (c : CoeffFamily p) (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ := ∑ ψ, 24 * (triangularCoeff c (V ψ) a b d).toNat
noncomputable def summedAdjugateCoeff (c : CoeffFamily p) (V : ι → LevelSubspace p) (Y : EntrywiseBound) : ℤ := ∑ ψ, latticeCoeff c (V ψ) Y.adjugate
noncomputable def secondFrameUnit (c : CoeffFamily p) (N₀ : ℕ) (ψ : LevelSubspace p) (τ : ℍ) : ℂ := (p : ℂ) ^ (12 * cuspOrder 0 c ψ none) * scaledDiscriminantProduct 1 c ψ N₀ τ
def AuxModularInvariant (t : ℕ × ℕ) (c : CoeffFamily p) (N₀ : ℕ) : Prop := ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ (g : SL(2, ℤ)) τ,
  secondFrameUnit c N₀ (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = secondFrameUnit c N₀ ψ τ

theorem prod_second_frame_unit_eq_limits (O : IsInvariantFamily V t) {L₁ : ι → ℂ} (hu₁ : ∀ ψ, NonvanishingNearCusp p (secondFrameUnit c N₀ (V ψ)) (L₁ ψ)) (hU : AuxModularInvariant t c N₀) {σ : ℍ}
    (hσ : 1 / 3 < σ.im) : ∏ ψ, secondFrameUnit c N₀ (V ψ) σ = ∏ ψ, L₁ ψ := by
  refine (NonvanishingNearCusp.prod6 fun ψ _ => hu₁ ψ).eq_limit_of_invariant_ratio (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ
  obtain ⟨e, he⟩ := O.2 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
  refine (Fintype.prod_equiv e _ _ fun ψ => ?_).symm
  rw [he, Matrix.SpecialLinearGroup.coe_one, LevelSubspace.mul_one2]
  exact (hU _ (O.1 ψ) g τ).symm

theorem lattice_coeff_bounds (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) {X : EntrywiseBound} (hX : 0 < X.det) :
    0 ≤ latticeCoeff c ψ X ∧ latticeCoeff c ψ X ≤ 2 * N₀ * wt t.1 t.2 ψ (reduceMod p X) X.det := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have := H.negative_coeff_bounds hψ (k := k) (by omega) (reduceMod p X)
  rw [latticeCoeff, hk]
  split_ifs
  exacts [⟨le_rfl, (Int.cast_le.2 this.1).trans this.2⟩, this]

private theorem averagedCoeff_eq_sum (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (triangularWeight2 V c a b d : ℤ) = 24 *
      ∑ ψ, triangularCoeff c (V ψ) a b d := by
  rw [triangularWeight2, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (triangular_coeff_nonneg_and_support H (O.1 ψ) ha hd b).1,
    Nat.cast_ofNat]

private theorem averagedCoeff_properties (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ triangularWeight2 V c a b d ∧ (m₀ < a * d → triangularWeight2 V c a b d = 0) ∧
      (¬ p ∣ a → triangularWeight2 V c a b d = triangularWeight2 V c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [averagedCoeff_eq_sum H O ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 _ (O.1 ψ)).2.2.1 _ _).mul_left _
  · rw [triangularCoeff, (H.2.2 _ (O.1 ψ)).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    obtain ⟨e, he⟩ := O.2 1 u
    have hu : upperTriangular (p := p) a 0 d * u.1 = upperTriangular a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, upperTriangular, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Fintype.sum_equiv e _ _ fun ψ => ?_).symm
    rw [triangularCoeff, triangularCoeff, he,
      ← (H.2.2 _ (O.1 ψ)).2.2.2.2.2.2.2.1 1 u _ (upperTriangular a 0 d), ← hu]
    simp

private theorem toNat_averagedLattice_eq (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * summedAdjugateCoeff c V !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else triangularWeight2 V c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have hdEq : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have hbEq : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have haEq : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at hdEq; omega
      have hgLowerZero : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have hDiagProd : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, hgLowerZero, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [hdEq]; linear_combination -hbEq + (p * k * g 0 1) * hDiagProd⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [hdEq]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hDiagProd with h | h <;> simp only [h] at hdEq haEq <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [summedAdjugateCoeff, latticeCoeff, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (triangularWeight2 _ _ _ _ _), averagedCoeff_eq_sum H O hd ha]
    congr 4
    funext ψ
    rw [triangularCoeff]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [upperTriangular]

theorem sum_j_exponent_eq_diagonal_weight (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) :
    ∑ ψ, jExponent c (V ψ) m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then triangularWeight2 V c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, triangularWeight2 V c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then triangularWeight2 V c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((averagedCoeff_properties H O hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [jExponent, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : upperTriangular (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriangular]
  simp only [averagedCoeff_eq_sum H O hk' hk', Finset.mul_sum, triangularCoeff, h0, sq]

theorem triangular_product_eq_hecke_product (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) (T σ : ℂ) :
    ∏ ψ,
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ triangularCoeff c (V ψ) a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then triangularWeight2 V c a 0 a else 0 := by
  rw [prod_hecke_representatives_eq_box, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then triangularWeight2 V c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ triangularWeight2 V c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hdPos : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((weighted_qparam_product_identity ha0 d (triangularWeight2 V c a · d)
      (fun b => (averagedCoeff_properties H O ha0 hdPos b).1)
      (fun h b => (averagedCoeff_properties H O ha0 hdPos b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [triangularWeight2, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (triangular_coeff_nonneg_and_support H (O.1 ψ) ha0 hdPos b).1
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [toNat_averagedLattice_eq H O hdPos (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [toNat_averagedLattice_eq H O ha hb, (averagedCoeff_properties H O (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

private theorem exists_coeff_exp_sqrt_bound (H : IsAdmissibleData t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ (m : ℤ) (X : ModMatrix p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.coeff_abs_le_exp_sqrt
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

theorem exp_logTail_nonvanishing (H : IsAdmissibleData t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t →
      NonvanishingNearCusp p (fun τ => Complex.exp (logTail c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := exists_coeff_exp_sqrt_bound H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := exists_radius_qParam_lt_one (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, hYPos, hY⟩ := exists_im_bound_qParam_half (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖seriesTerm x z σ‖ ≤ 1 / 2 ∧ ‖weightedLogTerm (fun _ => c ψ) 0 x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine norm_term_bounds hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := summable_geometric_majorant (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have hDiffOn : DifferentiableOn ℂ (fun z => ∑' x, weightedLogTerm (fun _ => c ψ) 0 x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (differentiableAt_weightedLogTerm x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, weightedLogTerm (fun _ => c ψ) 0 x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - seriesTerm x τ σ) atImInfty (𝓝 1) := by
      simpa [seriesTerm] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [weightedLogTerm] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (hDiffOn.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [show ∀ τ, logTail c ψ τ σ = _ from fun τ => logTail_eq_tsum (c := fun _ => c ψ) (ψ := 0) τ σ] using hlim.cexp

theorem mdiff_auxiliary_both (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (hψ : ψ.IsAdmissible13 t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem prod_hecke_j_difference_eq (hIndexJ : jSurjectiveOrbits) (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) {L₀ L₁ : ι → ℂ} (hLatticePoints : ∀ ψ, NonvanishingNearCusp p (scaledDiscriminantProduct 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, NonvanishingNearCusp p (secondFrameUnit c N₀ (V ψ)) (L₁ ψ)) (hU : AuxModularInvariant t c N₀)
    (h : AuxiliaryData c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ, R (V ψ) τ σ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
          (modularJ τ - modularJ (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨Y₁, hYOne⟩ := exp_logTail_nonvanishing H
  obtain ⟨Y₂, hYTwo⟩ := exists_factor_qParam_sub_j (p := p) hIndexJ
  choose! u hu using hYTwo
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have hThirdLt : 1 / 3 < σ.im := by linarith
  have hYLtIm : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then triangularWeight2 V c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ heckeRepresentatives k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [heckeRepresentatives, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(ofComplex_affine_spec _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(ofComplex_affine_spec _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (NonvanishingNearCusp.prod6 (s := Finset.univ) fun ψ hψ =>
    (((((nonvanishingNearCusp_qParam_zpow (-exponentSum2 0 c (V ψ) m₀)).mul (NonvanishingNearCusp.const (zpow_ne_zero
      (-exponentSum2 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)))).mul (hYOne σ
      (by linarith [le_abs_self Y₁]) _ (O.1 ψ))).pow 24).mul
      (hLatticePoints ψ)).mul (NonvanishingNearCusp.const ((hu₁ ψ).ne_zero σ hThirdLt))).mul
    ((NonvanishingNearCusp.prod6 (s := Finset.Icc 1 m₀) fun k hk => NonvanishingNearCusp.prod6 (s := heckeRepresentatives k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ hYLtIm).1.pow E))
  obtain ⟨g, hgEq, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ NonvanishingNearCusp p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
    (modularJ τ - modularJ (ρ x)) ^ e x with hM
  have hMDiff : MDiff M := mdiff_finset_prod fun _ _ => mdiff_finset_prod fun _ _ =>
    (mdiff_j.sub mdifferentiable_const).pow _
  have hMDiffProd2 : MDiff fun τ => ∏ ψ, R (V ψ) τ σ :=
    mdiff_finset_prod fun ψ hψ => (mdiff_auxiliary_both h (O.1 ψ) σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → modularJ τ ≠ modularJ σ → ∏ ψ, R (V ψ) τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ, finiteProduct c (V ψ) m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ heckeRepresentatives k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (modularJ τ - modularJ σ)) ^ E := by
      rw [← (hu σ hYLtIm).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (triangular_product_eq_hecke_product H O _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ, (modularJ τ - modularJ σ) ^ jExponent c (V ψ) m₀ = (modularJ τ - modularJ σ) ^ E := by
      rw [prod_zpow_eq_zpow_sum _ _ hj', sum_j_exponent_eq_diagonal_weight H O, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [hgEq]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC _ (O.1 ψ) τ σ
      ((hB ⟨_, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, modularRatio, normalizedProduct,
      secondFrameUnit]
    ring
  have hEventuallyNe : ∀ᶠ τ in atImInfty, M τ * (modularJ τ - modularJ σ) ≠ 0 := by
    filter_upwards [j_eventually_ne (modularJ σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (heckeRepresentatives k)).2 fun x _ =>
        j_eventually_ne (modularJ (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have hDerivMul := fun τ => hg.eq_limit_of_invariant_ratio (τ := τ)
    (N := fun τ => (∏ ψ, R (V ψ) τ σ) * (modularJ τ - modularJ σ)) (M := fun τ => M τ * (modularJ τ - modularJ σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, modular_j_smul_eq])
    (hMDiff.mul (mdiff_j.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using hEventuallyNe.exists) fun τ hτ => ?_
  · refine eq_of_eventually_eq_atImInfty hMDiffProd2 (mdifferentiable_const.mul hMDiff) ?_
    filter_upwards [j_eventually_ne (modularJ σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, hDerivMul τ h₂, ← prod_second_frame_unit_eq_limits O hu₁ hU hThirdLt, ← Finset.prod_mul_distrib (f := L₀)]
    congr 1
    have h1 := triangular_product_eq_hecke_product H O 0 σ
    have h2 : ∀ ψ : ι, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ triangularCoeff c (V ψ) a b d =
          qParam p σ ^ exponentSum2 1 c (V ψ) m₀ := fun ψ => by
      simp only [exponentSum2, ← prod_zpow_eq_zpow_sum _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (exponentSum2 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · obtain ⟨e, he⟩ := O.2 1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
    rw [modular_j_smul_eq, Fintype.prod_equiv e _ _ fun ψ => ?_]
    rw [he, Matrix.SpecialLinearGroup.coe_one, LevelSubspace.one_mul2]
    exact (h.hEquivariant _ γ 1 τ σ (O.1 ψ)).2
  · by_cases hj : modularJ τ = modularJ σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem AuxiliaryData.prod_eq (hIndexJ : jSurjectiveOrbits) (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) {L₀ L₁ : ι → ℂ} (hLatticePoints : ∀ ψ, NonvanishingNearCusp p (scaledDiscriminantProduct 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, NonvanishingNearCusp p (secondFrameUnit c N₀ (V ψ)) (L₁ ψ)) (hU : AuxModularInvariant t c N₀)
    (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ, R (V ψ) τ₁ τ₂ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
          (modularJ τ₁ - modularJ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine eq_of_eventually_eq_atImInfty (mdiff_finset_prod fun ψ hψ =>
    (mdiff_auxiliary_both h (O.1 ψ) τ₁).2) (mdifferentiable_const.mul
      (mdiff_finset_prod fun k hk => mdiff_finset_prod fun x hx => ?_))
    ((prod_hecke_j_difference_eq hIndexJ H O hLatticePoints hu₁ hU h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [heckeRepresentatives, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (mdiff_j.comp (mdiff_ofComplex_affine _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

private theorem latticeCoeff_mul_right_SL2Z (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    latticeCoeff c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = latticeCoeff c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, LevelSubspace.one_mul2] at h1
  have hMapMul : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold latticeCoeff
  rw [Matrix.det_mul, g.2, mul_one, hMapMul]
  exact if_congr hiff rfl h1

private theorem sum_latticeCoeff_triangular_eq (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ, latticeCoeff c (V ψ) (triangularAdjugate x * g.1) =
      summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      triangularAdjugate x := by
    simp [triangularAdjugate, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold summedAdjugateCoeff
  rw [hadj]
  symm
  obtain ⟨e, he⟩ := O.2 1 u
  refine Fintype.sum_equiv e _ _ fun ψ => ?_
  rw [he, Matrix.SpecialLinearGroup.coe_one, LevelSubspace.one_mul2]
  exact (latticeCoeff_mul_right_SL2Z H (O.1 ψ) _ g).symm

private theorem exists_ramified_sum_eq (hIndexJ : jSurjectiveOrbits) (hS : stabilizerCard) (H : IsAdmissibleData t N₀ m₀ c F) (O : IsInvariantFamily V t)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, IsMobiusTransform X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ heckeRepresentatives k,
        (24 * summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if modularJ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modularJ τ₁ then jRamificationIndex τ₁ else 0) =
      ∑ ψ,
        (24 * ∑ X ∈ s, latticeCoeff c (V ψ) X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    exists_orbit_representatives_mod_sign hIndexJ hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (heckeRepresentatives k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => triangularAdjugate i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, heckeRepresentatives, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have hFamilyOnI : ∀ i ∈ I, IsMobiusTransform (f i) τ₁ τ₂ := fun i hi =>
    affineCompatible_triangular_mul (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := triangular_mul_unique ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨hFamilyOnI _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : triangularAdjugate x' * g'.1 = triangularAdjugate x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := triangular_mul_unique ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : ι, (V ψ).IsAdmissible13 t → ∀ i ∈ I, 0 ≤ latticeCoeff c (V ψ) (f i) := fun ψ hψ i hi =>
    (lattice_coeff_bounds H hψ (hFamilyOnI i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ,
      ((24 * ∑ X ∈ I.image f, latticeCoeff c (V ψ) X).toNat : ℤ) =
        ∑ i ∈ I, 24 * latticeCoeff c (V ψ) (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (O.1 ψ)))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hSumWeight : ∀ g ∈ G x, ∑ ψ,
      24 * latticeCoeff c (V ψ) (f ⟨k, x, g⟩) =
        ((24 * summedAdjugateCoeff c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← sum_latticeCoeff_triangular_eq H O x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (O.1 ψ) _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl hSumWeight, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem exists_bounded_second_unit_limit (H : IsAdmissibleData t N₀ m₀ c F) (hy : t.2 ≤ p ^ (4 - t.1)) (hψ : ψ.IsAdmissible13 t) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (2 * N₀) + 12 * (10 ^ 6 * N₀)) ∧ NonvanishingNearCusp p (secondFrameUnit c N₀ ψ) L := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L, a, e⟩ := exists_bounded_scaled_product_limit 1 c N₀ ψ
  refine ⟨_, ?_, (NonvanishingNearCusp.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul e⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  gcongr
  · exact Nat.one_le_cast.2 hp
  have := (H.2.2 ψ hψ).2.2.2.2.2.1 (cuspRankOne 0 none ![1, 0]) (rank_one_kernel_determines_chart (by simp) _).1.2 (rank_one_kernel_determines_chart (by simp) _).1.1
  have y : (t.2 : ℝ) / p ^ (4 - t.1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  rw [cuspOrder, Int.toNat_le, ← Int.cast_le (R := ℝ), this]
  unfold wt
  push_cast
  rw [mul_comm (2 : ℝ) N₀]
  gcongr
  split_ifs <;> simp <;> linarith

def doubleCosetAction (ψ : LevelSubspace p) (z : SL(2, ZMod p) × SL(2, ZMod p)) : LevelSubspace p := (z.1⁻¹).1 * ψ * z.2.1

theorem orbit_is_invariant_family (hψ : ψ.IsAdmissible13 t) : IsInvariantFamily (doubleCosetAction ψ) t :=
  ⟨fun z => (hψ.left (by rw [(z.1⁻¹).2]; simp)).right (by rw [z.2.2]; simp), fun g h =>
    ⟨(Equiv.mulRight g⁻¹).prodCongr (Equiv.mulRight h), fun z => by
      rw [LevelSubspace.mul_mul_eq_action g.1, doubleCosetAction, doubleCosetAction, LevelSubspace.mul_mul_eq_action, LevelSubspace.mul_mul_eq_action]; exact (congrArg₂ (conjugateSubspace · · ψ) (by simp) rfl).trans (LevelSubspace.modular_action_comp2 _ _ _ _ _).symm⟩⟩

theorem AuxiliaryData.vanishing_le_lattice_coeff_sum (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (H : IsAdmissibleData t N₀ m₀ c F)
    (hy : t.2 ≤ p ^ (4 - t.1)) (hU : AuxModularInvariant t c N₀) (hψ : ψ.IsAdmissible13 t) (τ₁ τ₂ : ℍ) : ∃ s : Finset EntrywiseBound,
      (∀ X ∈ s, IsMobiusTransform X τ₁ τ₂) ∧ upperHalfOrder (R ψ τ₁) τ₂ ≤ (24 * ∑ X ∈ s, latticeCoeff c ψ X).toNat := by
  have O := orbit_is_invariant_family hψ
  obtain ⟨s, hs, hsum⟩ := exists_ramified_sum_eq j_invariant_core_facts.1 j_invariant_core_facts.2.2.2.2.2 H O τ₁ τ₂
  choose L₀ _ hLatticePoints using fun z => exists_bounded_scaled_product_limit 0 c N₀ (doubleCosetAction ψ z)
  choose L₁ _ hu₁ using fun z => exists_bounded_second_unit_limit H hy (O.1 z)
  have hSumPoly := analytic_order_finset_prod Finset.univ (fun z (w : ℂ) => R (doubleCosetAction ψ z) τ₁ (ofComplex w)) τ₂
    fun z _ => h.analyticOn_ratio (O.1 z) τ₁ _ τ₂.im_pos
  simp only [h.prod_eq j_invariant_core_facts.1 H O hLatticePoints hu₁ hU τ₁] at hSumPoly
  rw [analytic_order_hecke_product j_invariant_core_facts.2.1 τ₁ τ₂ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z _ => (hLatticePoints z).neZero2)
    (Finset.prod_ne_zero_iff.2 fun z _ => (hu₁ z).neZero2)), hsum] at hSumPoly
  have := term_le_of_sum_le_and_lower_bounds _ _ (fun z => (24 * ∑ X ∈ s, latticeCoeff c (doubleCosetAction ψ z) X).toNat) (Finset.mem_univ 1)
    (fun z _ => h.analyticOrder_ge_lattice_sum matrix_fourier_identities H (O.1 z) τ₁ τ₂ s hs) hSumPoly.ge
  exact ⟨s, fun X a => (hs X a).1, by simpa [doubleCosetAction, upperHalfOrder] using this⟩

end LargeGaloisImages.E
