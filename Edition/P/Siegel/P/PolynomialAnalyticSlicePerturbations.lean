/- Reading edition
Studies a cubic tensor defect along linear perturbations of a base point, establishing
holomorphy of determinants and inverses, polynomial expressions for entries, the explicit
expansion in the scalar, and its first derivative.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma differentiableOn_det {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma differentiableOn_inv_entry {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((differentiableOn_det h).inv hd).mul (differentiableOn_det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma det_sub_conj_ne_zero2 (hAdmissible45 : SiegelCoordinateChart) {τ₀ τ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) (h : τ ∈ siegelProof g) :
    (τ - conjugateTauMatrix τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := hAdmissible45 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - conjugateTauMatrix τ₀)⁻¹ + co τ₀ τ = (τ - conjugateTauMatrix τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def linearCombo6 {m : ℕ} (b : Fin m → CoordinateFamily g) (c : Fin m → ℂ) : CoordinateFamily g := ∑ k, c k • b k

private def tensorDefectMatrix (τ₀ : CoordinateFamily g) (W : TensorMatrix g ℂ) (s : CoordinateFamily g) : CoordinateFamily g :=
  periodGraphQuotient τ₀ * (1 - residue_partition_sum_mem τ₀ s) * map_mem2 W (segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ s) * (1 + residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀

private lemma tensor_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : TensorMatrix g R) (Y : MatrixFamily g R) :
    (map_mem2 v Y).map f = map_mem2 (v.map f) (Y.map f) := by
  ext i j
  simp [map_mem2, map_sum, map_mul]

private lemma exists_poly_tensorDefect {m : ℕ} (τ₀ : CoordinateFamily g) (b : Fin m → CoordinateFamily g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ,
      ∀ (W : TensorMatrix g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = tensorDefectMatrix τ₀ W (linearCombo6 b c) p.1 p.2 := by
  classical
  let constMap : ℂ →+* MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ := C
  let linearCombination := ∑ k, (X (Sum.inr k) : MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ) • (b k).map constMap
  let signedMaximalMinor2 := (periodGraphInclusion (conjugateTauMatrix τ₀)).map constMap * linearCombination * (periodGraphQuotient (conjugateTauMatrix τ₀)).map constMap
  let WP : TensorMatrix g (MvPolynomial (((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let matrixProduct := (periodGraphQuotient τ₀).map constMap * (1 - signedMaximalMinor2) * map_mem2 WP ((segmentProfile τ₀).map constMap + constMap 2 • signedMaximalMinor2) * (1 + signedMaximalMinor2) * (periodGraphInclusion τ₀).map constMap
  refine ⟨fun p => matrixProduct p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map constMap).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [constMap]
  have hs : linearCombination.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = linearCombo6 b c := by
    ext i j
    simp [linearCombination, linearCombo6, constMap, Matrix.sum_apply]
  have hxi : signedMaximalMinor2.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = residue_partition_sum_mem τ₀ (linearCombo6 b c) := by
    simp only [signedMaximalMinor2, Matrix.map_mul, hC, hs, residue_partition_sum_mem]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : matrixProduct.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = tensorDefectMatrix τ₀ W (linearCombo6 b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (signedMaximalMinor2 i j) = residue_partition_sum_mem τ₀ (linearCombo6 b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - signedMaximalMinor2).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - residue_partition_sum_mem τ₀ (linearCombo6 b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + signedMaximalMinor2).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + residue_partition_sum_mem τ₀ (linearCombo6 b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((segmentProfile τ₀).map constMap + constMap 2 • signedMaximalMinor2).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ (linearCombo6 b c) := by
      ext i j; simp [constMap, hx]
    simp only [matrixProduct, tensorDefectMatrix, Matrix.map_mul, hC, tensor_map, hW, h1, h2, h3]
  show eval _ (matrixProduct p.1 p.2) = _
  rw [← key]; rfl

private lemma tensorApply_add (W : TensorMatrix g ℂ) (Y Z : MatrixFamily g ℂ) : map_mem2 W (Y + Z) = map_mem2 W Y + map_mem2 W Z := by
  ext i j
  simp [map_mem2, mul_add, Finset.sum_add_distrib]

private lemma tensorApply_smul (W : TensorMatrix g ℂ) (e : ℂ) (Y : MatrixFamily g ℂ) : map_mem2 W (e • Y) = e • map_mem2 W Y := by
  ext i j
  simp [map_mem2, Finset.mul_sum, mul_left_comm]

private lemma residue_smul2 (τ₀ s : CoordinateFamily g) (e : ℂ) : residue_partition_sum_mem τ₀ (e • s) = e • residue_partition_sum_mem τ₀ s := by
  simp [residue_partition_sum_mem, Matrix.mul_smul, Matrix.smul_mul]

private lemma tensorDefect_smul_expansion (τ₀ : CoordinateFamily g) (W : TensorMatrix g ℂ) (s : CoordinateFamily g) (e : ℂ) :
    tensorDefectMatrix τ₀ W (e • s) = periodGraphQuotient τ₀ * map_mem2 W (segmentProfile τ₀) * periodGraphInclusion τ₀ +
      e • (periodGraphQuotient τ₀ * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) + map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀)) *
        periodGraphInclusion τ₀) +
      e ^ 2 • (periodGraphQuotient τ₀ * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s)) -
        residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀) +
      e ^ 3 • (periodGraphQuotient τ₀ * (-(residue_partition_sum_mem τ₀ s * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s)) * residue_partition_sum_mem τ₀ s)) * periodGraphInclusion τ₀) := by
  simp only [tensorDefectMatrix, residue_smul2, tensorApply_add, tensorApply_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma hasDerivAt_tensorDefect (τ₀ : CoordinateFamily g) (W : TensorMatrix g ℂ) (s : CoordinateFamily g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => tensorDefectMatrix τ₀ W (e • s) i j)
      ((periodGraphQuotient τ₀ * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) + map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀)) *
        periodGraphInclusion τ₀) i j) 0 := by
  simp_rw [tensorDefect_smul_expansion]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (periodGraphQuotient τ₀ * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) + map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀)) *
    periodGraphInclusion τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((periodGraphQuotient τ₀ * map_mem2 W (segmentProfile τ₀) * periodGraphInclusion τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((periodGraphQuotient τ₀ * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s)) -
        residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((periodGraphQuotient τ₀ * (-(residue_partition_sum_mem τ₀ s * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s)) * residue_partition_sum_mem τ₀ s)) * periodGraphInclusion τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma eval_linear_poly_matrix {m : ℕ} (A₀ : CoordinateFamily g) (b : Fin m → CoordinateFamily g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + linearCombo6 b c := by
  ext i j
  simp [linearCombo6, Matrix.sum_apply, map_sum]

private lemma exists_poly_annihilating_inverse_entry {m : ℕ} (A₀ B : CoordinateFamily g) (b : Fin m → CoordinateFamily g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + linearCombo6 b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + linearCombo6 b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have hEvalAP : AP.map (eval c) = A₀ + linearCombo6 b c := eval_linear_poly_matrix A₀ b c
  have hEvalDet : eval c AP.det = (A₀ + linearCombo6 b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hEvalAP]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + linearCombo6 b c).adjugate p.1 p.2 := by
    rw [← hEvalAP, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, hEvalDet] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, hEvalDet, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end Siegel2

open Matrix Complex MvPolynomial Siegel2 in
theorem Siegel2.AnalyticInputs2.modular_relation_of_countable_zeros : Siegel2.SiegelCoordinateChart → Siegel2.TangentSymplecticCorrespondence → Siegel2.MemSubvarietyIffCoordInSlice → Siegel2.TranscendenceBoundFromTangentKernel → Siegel2.HolomorphicTranscendenceDegreeRules → Siegel2.SliceAndProjectionIdentities → Siegel2.HeightSizeComparisons := by
  intro hAdmissible45 hAuxBound hLarge hRank hPowerAux hOneLePow g 𝔥 𝔩 N v τ w hτ hw hrk hw0 hv hadm hIdealProp hAlong
  classical
  set τ₀ := τ 0 with hTauZero4
  have h₀ : τ₀ ∈ siegelProof g := hadm.1
  obtain ⟨hTauBase, hTauBound, hTauRelation, -⟩ := hAdmissible45 g τ₀ h₀
  obtain ⟨hPowerBase, hPowerBound, hPowerRelation⟩ := hOneLePow g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((hAuxBound g τ₀ h₀).2.2.2 𝔩 hIdealProp).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → CoordinateFamily g := fun k => (b k : CoordinateFamily g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegelProof g := fun t ht => (hAlong t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (hLarge g 𝔩 τ₀ hIdealProp (τ t) (hsg t ht)).1 (hAlong t ht).1
  have hSliceReconstruction : ∀ x ∈ slice 𝔩 τ₀, linearCombo6 bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, linearCombo6 bv (c t) = co τ₀ (τ t) :=
    fun t ht => hSliceReconstruction _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← hTauZero4, hTauRelation]
  have hc : IsHolomorphicAtIdentity c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine differentiableOn_inv_entry (A := fun t => τ t - conjugateTauMatrix τ₀) (fun a b' => ?_)
      (fun t ht => det_sub_conj_ne_zero2 hAdmissible45 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := exists_poly_tensorDefect τ₀ bv
  have hEvalZeroOnBall : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (partitionEntropy w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := hTauBase (τ t) (hsg t ht)
    have hk : PreservesPeriodFlag (w t) (sliceToPoint τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (hAlong t ht).2
    have h0 := hPowerBound _ hd.1 (w t) hk
    rw [show partitionEntropy w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [tensorDefectMatrix, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] CoordinateFamily g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = linearCombo6 bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have hDerivKernel : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (partitionEntropy w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := linearCombo6 bv y with hs
    have hSMemSlice : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : TensorMatrix g ℂ := v.map (Int.cast : ℤ → ℂ)
    have hEvalCurveEq : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (partitionEntropy w 0) (c 0 + e • y)) (E p)) =
        fun e => tensorDefectMatrix τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show partitionEntropy w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [linearCombo6, hs, Finset.smul_sum, smul_smul]
    have hD : periodGraphQuotient τ₀ * ((2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) + map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀)) *
        periodGraphInclusion τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [hEvalCurveEq, (hasDerivAt_tensorDefect τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (hPowerRelation 𝔥 N v hadm hv).1
    have hinner : (2 : ℂ) • map_mem2 W (residue_partition_sum_mem τ₀ s) + map_mem2 W (segmentProfile τ₀) * residue_partition_sum_mem τ₀ s - residue_partition_sum_mem τ₀ s * map_mem2 W (segmentProfile τ₀) =
        (2 : ℂ) • (map_mem2 W (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (hPowerBase s).1, (hPowerBase s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : periodGraphQuotient τ₀ * (map_mem2 W (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (hPowerRelation 𝔥 N v hadm hv).2 s (hsym s hSMemSlice) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hRankBound4 : HasTranscendenceDegreeAtMost (1 + Module.finrank ℂ U) c := hRank _ (Fin g × Fin g) m 1 (partitionEntropy w) c E U hw hc hrk hEvalZeroOnBall hDerivKernel
  rw [← hU]
  refine (hPowerAux (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (partitionEntropy τ) hc hτ hRankBound4).2 fun p => ?_
  obtain ⟨P, hP⟩ := exists_poly_annihilating_inverse_entry ((τ₀ - conjugateTauMatrix τ₀)⁻¹) (conjugateTauMatrix τ₀) bv p
  have hDetAndEval : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + linearCombo6 bv (c t)).det ≠ 0 ∧
      partitionEntropy τ t p = (conjugateTauMatrix τ₀ + ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + linearCombo6 bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := hTauBase (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(hTauBound _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show partitionEntropy τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (hDetAndEval 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(hDetAndEval t ht).2]
  exact (hP _ (hDetAndEval t ht).1).2
