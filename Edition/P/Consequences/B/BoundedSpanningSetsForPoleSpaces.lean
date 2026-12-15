/- Reading edition
Uses integral generators and polynomial representations at infinity to obtain bounded
spanning sets for spaces of functions with prescribed pole bounds.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
import P.Consequences.N.NormalizedHeightsAndPrimeSupport
import P.Consequences.H.HeightBoundsPolynomialDivision
import P.Consequences.I.IntegralityAtInfinityByCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds
open ArithmeticResults.Curves2.IntegralityAtInfinity

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem exists_bounded_spanning_set {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : importedIsModel P t y) (hMonic92 : P.Monic) (hDegLe97 : DegreeLe2 P g)
    (hCoeffHeight12 : height2 P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ DegreeCompatible F t y g H (f i))
    (hIntegralRepr : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ riemannRochSpace F t d ∧
        DegreeCompatible F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ riemannRochSpace F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set LiftingStatement := g * g + (g + 1) ^ 2 with hDN
  set levelBound := g * (d + LiftingStatement + 1) + g with hNDef9
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with hC0Nonneg3
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ht_nonneg _) hCoeffHeight12
  set n := P.natDegree with hn
  have hnPos : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := hDegLe97.1
  have hRoot : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have hOneLePow : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have hPowLe2 : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have hCZeroNonneg4 : 0 ≤ C0 := by positivity
  choose A B hB0 hAMonic2 hBDegree hACoeffHeight hHeightBound32 hAB using fun i => (hf i).2
  choose Q R hPolyDecomp hRStep2 hDegR hPointwiseBound3 using fun i => exists_div_mod_monic_height_bound hMonic92 hDegLe97 hCoeffHeight12 (hAMonic2 i) (hACoeffHeight i) hH hH
  set denomProd : F[X] := ∏ i, B i with hBc
  have hDenomNe : denomProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨hProdDegree, hProdHeight⟩ := nat_degree_and_coeff_ht_prod_le Finset.univ B hH hBDegree hHeightBound32
  have hReductionDegree : denomProd.natDegree ≤ g * g := hProdDegree.trans (Nat.mul_le_mul_right _ hι)
  have hReductionHeight : ∀ m, ht (denomProd.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (hProdHeight m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans hPowLe2) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [hC0Nonneg3]; ring
  set cofactor : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with hOpenAux
  have hsplit : ∀ i, denomProd = B i * cofactor i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set scaledCoeffs2 : ι → Fin n → F[X] := fun i j => cofactor i * (R i).coeff j with hScaledCoeffsDef
  have hBf : ∀ i, aeval t denomProd * f i = ∑ j : Fin n, aeval t (scaledCoeffs2 i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [hPolyDecomp i, eval₂_add, eval₂_mul, hRoot, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum hnPos (hRStep2 i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hScaledCoeffsDef, map_mul]
    ring
  have hDegLe : ∀ i j, (scaledCoeffs2 i j).natDegree ≤ LiftingStatement := by
    intro i j
    obtain ⟨hd, -⟩ := nat_degree_and_coeff_ht_prod_le (Finset.univ.erase i) B hH hBDegree hHeightBound32
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (cofactor i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (hDegR i j)
  have hScaledCoeffsHeight : ∀ i j m, ht ((scaledCoeffs2 i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := nat_degree_and_coeff_ht_prod_le (Finset.univ.erase i) B hH hBDegree hHeightBound32
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have hFactorHeight : ∀ k, ht ((cofactor i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans hPowLe2) (by linarith)
        _ = _ := by ring
    have h1 := ht_coeff_mul_le (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) hFactorHeight
      (fun k => hPointwiseBound3 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [hC0Nonneg3]; ring
  set degBound := d + LiftingStatement with hEvalNe
  let E : ((Fin n × Fin (degBound + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let coeffMap : (((Fin n × Fin (degBound + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (degBound + 1),
      if p.1 = j then C (v (Sum.inl p)) * (denomProd * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * scaledCoeffs2 i j
  let entry : Fin n → ℕ → ((Fin n × Fin (degBound + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (denomProd * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (scaledCoeffs2 i j).coeff m)
  have hcoeff : ∀ v j m, (coeffMap v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [coeffMap, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have hDenomMul : ∀ i, aeval t denomProd * f i = ∑ j : Fin n, aeval t (scaledCoeffs2 i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (degBound + 1)) ⊕ ι) → F, aeval t denomProd * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (coeffMap v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (degBound + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (denomProd * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (degBound + 1), aeval t denomProd * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * scaledCoeffs2 i j) * y ^ (j : ℕ) =
        ∑ i, aeval t denomProd * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, hDenomMul i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeffMap, map_add, add_mul, map_sum, Finset.sum_mul]
  set totalDeg := degBound + g * g + LiftingStatement + 1 with hMaximal4
  have hPolyDegreeBound : ∀ v j, (coeffMap v j).natDegree ≤ degBound + g * g + LiftingStatement := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((hDegLe i j).trans ?_)
      linarith
  have hEntryHt : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact hReductionHeight _
        · rw [ht_zero]; positivity
      · rw [ht_zero]; positivity
    | inr i => exact hScaledCoeffsHeight i j m
  have hCoeffForm : ∀ v : ((Fin n × Fin (degBound + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin totalDeg //
        d + denomProd.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + denomProd.natDegree < m + e * (j : ℕ) → (coeffMap v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < totalDeg
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPolyDegreeBound v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, hwKernel, hWeightBound21⟩ := exists_kernel_span_height_bound
    (fun (r : {r : Fin n × Fin totalDeg // d + denomProd.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => hEntryHt _ _ _)
  have htIntegral : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hAux := is_integral_of_monic_model hM hMonic92
  have hCoeffForm2 : ∀ v : ((Fin n × Fin (degBound + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (htIntegral.pow _).mul (hAux.pow _)
    | inr i => exact (hf i).1
  have hDenomSum : ∀ v : ((Fin n × Fin (degBound + 1)) ⊕ ι) → F, aeval t denomProd * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then coeffMap v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then coeffMap v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (degBound + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + denomProd.natDegree < m + e * (j : ℕ) → (coeffMap v j).coeff m = 0) →
      ∑ c, v c • E c ∈ riemannRochSpace F t d := by
    intro v hv
    refine ⟨hCoeffForm2 v, (integral_at_infinity_iff_coeff_eq_zero hM e d hw hinf denomProd hDenomNe _ _ (hCoeffForm2 v) (hDenomSum v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact hv ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (degBound + 1)) ⊕ ι) ≤ levelBound := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hNDef9]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have hPolyCoeffHeight : ∀ k j m, ht ((coeffMap (w k) j).coeff m) ≤
      (levelBound : ℝ) * (C0 + levelBound.factorial * (levelBound * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (ht_sum_le_sum_ht_add_card _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (degBound + 1)) ⊕ ι)
    have hProdHt : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (ht_mul_le _ _).trans (add_le_add (hEntryHt j m c) (hWeightBound21 k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (degBound + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (degBound + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => hProdHt c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := factorial_level_bound_le hcard hCZeroNonneg4 hH
  have hLevelPos : 1 ≤ levelBound := by rw [hNDef9]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (hCoeffForm (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have hCoeffCases : ∀ i, (∑ j : Fin n, C (coeffMap (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (coeffMap (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = coeffMap (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have hCBound : C0 * (1 + H) ≤ (levelBound : ℝ) * (C0 + levelBound.factorial * (levelBound * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ levelBound := by exact_mod_cast hLevelPos
      have h2 : C0 ≤ (levelBound : ℝ) * (C0 + levelBound.factorial * (levelBound * C0 + 1) + 1) := by
        have : C0 ≤ C0 + levelBound.factorial * (levelBound * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ levelBound.factorial * (levelBound * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (coeffMap (w k) j) * (X : F[X][X]) ^ (j : ℕ), denomProd, hDenomNe, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (hReductionHeight m).trans hCBound, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases hCoeffCases i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (hPolyDegreeBound _ _).trans ?_; linarith
    · linarith
    · rcases hCoeffCases i with h | ⟨j, h⟩
      · rw [h, coeff_zero, ht_zero]; positivity
      · rw [h]; exact hPolyCoeffHeight k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨polyRep, c, hx0⟩ := hIntegralRepr x hx.1
    set remPoly := polyRep %ₘ P with hSizePos2
    have hHighCoeffZero : ∀ j, n ≤ j → remPoly.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc remPoly.degree < P.degree := degree_modByMonic_lt _ hMonic92
        _ = n := degree_eq_natDegree hMonic92.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have hEvalEq : polyRep.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        remPoly.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div polyRep P]
      rw [eval₂_add, eval₂_mul, hRoot, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => denomProd * remPoly.coeff j + ∑ i, C (c i) * scaledCoeffs2 i j
    have hDenomX : aeval t denomProd * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t denomProd * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * scaledCoeffs2 i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, hDenomMul i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, hEvalEq, eval₂_eq_sum hnPos hHighCoeffZero, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have hDenomXRange : aeval t denomProd * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [hDenomX, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have hDegCond := (integral_at_infinity_iff_coeff_eq_zero hM e d hw hinf denomProd hDenomNe _ x hx.1 hDenomXRange).mp hx.2
    have hCoeffZero : ∀ j : Fin n, ∀ m, d + denomProd.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := hDegCond j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have hCoeffDegreeLt : ∀ j : Fin n, (remPoly.coeff j).natDegree < degBound + 1 := by
      intro j
      have hMPrimeDegree : (M' j).natDegree ≤ d + denomProd.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => hCoeffZero j m (by
          have : d + denomProd.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * scaledCoeffs2 i j).natDegree ≤ LiftingStatement :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hDegLe i j)
      by_cases h0 : remPoly.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : denomProd * remPoly.coeff j = M' j - ∑ i, C (c i) * scaledCoeffs2 i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (denomProd * remPoly.coeff j).natDegree = denomProd.natDegree + (remPoly.coeff j).natDegree :=
        natDegree_mul hDenomNe h0
      have h2 : (denomProd * remPoly.coeff j).natDegree ≤ d + denomProd.natDegree + LiftingStatement := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact hMPrimeDegree.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, hEvalNe]
    obtain ⟨v, hvSpec⟩ : ∃ v : ((Fin n × Fin (degBound + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (remPoly.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < degBound + 1 →
        ∑ k : Fin (degBound + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (degBound + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have hFormEq : ∀ j, coeffMap v j = M' j := by
      intro j
      simp only [coeffMap, M', hvSpec, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (remPoly.coeff j) (hCoeffDegreeLt j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hConstraints := (hCoeffForm v).mpr fun j m hm => by rw [hFormEq]; exact hCoeffZero j m hm
    have hvAux := hwKernel v hConstraints
    have hSumEq : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, hEvalEq, eval₂_eq_sum hnPos hHighCoeffZero]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (hCoeffDegreeLt j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (remPoly.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hvSpec, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hvSpec, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (degBound + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L hvAux
    rw [← hSumEq]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem bounded_pole_space_spanning_sets : LiftedPoleSpaceSpanningBounds := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM hMonic92 hDegLe97 hCoeffHeight12 _ hι hw hinf hf hIntegralRepr d
  obtain ⟨s, hs, hsProp, hsBound⟩ := exists_bounded_spanning_set hM hMonic92 hDegLe97 hCoeffHeight12 hι hw hinf hf hIntegralRepr d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ht_nonneg _) hCoeffHeight12
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le hDegLe97.1
  obtain ⟨h1, h2, h3⟩ := degree_and_factorial_bounds_le_iterate2 hGG'.1 (d := d) hg
  have hIterLe : G^[6] (g + d) ≤ G' (g + d) :=
    (iterate_le_iterate_of_le_of_le3 hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans hIterLe), fun b hb => ⟨(hsProp b hb).1, degree_compatible_mono (hsProp b hb).2
    (h2.trans hIterLe) ?_⟩, hsBound⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have hBound := h3.trans hIterLe
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hBound
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end ArithmeticResults.Curves2
