/- Reading edition
Defines transitivity of period points up to exponential translation, characterizes Lie
homomorphisms through a structure-constant matrix, and proves finiteness of conjugated
structure matrices under bounded reduction data.
-/

import P.PureShimura.I.IntegralReductionOfQuadraticForms
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.E.ExponentialAdjointAutomorphisms
set_option autoImplicit false

noncomputable section
namespace PureShimura2.R
open Matrix PureShimura2.L
open Siegel2 (intMatrixToReal2 LaurentPoly)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice2 n} {y z : Vec2 n ℝ}

def orbitTransitivityUpToScale : Prop := ∀ n (L : LieLattice2 n), ∀ y ∈ periodPoints2 L, ∀ y' ∈ periodPoints2 L,
  ∃ Y, ∃ z ∈ periodPoints2 L, twistMatrix L z = twistMatrix L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem finite_fiber2 (h : y ∈ periodPoints2 L) : {z ∈ periodPoints2 L | twistMatrix L z = twistMatrix L y}.Finite := by
  have sq : ∀ z, twistMatrix L z = twistMatrix L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, twistMatrix L y *ᵥ v = v → v ⬝ᵥ (-(killingMatrix2 L ℝ * twistMatrix L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, killing_eq_trace_ad_mul]
  refine finite_of_separated_on_quadric (Q := -(killingMatrix2 L ℝ * twistMatrix L y)) h.2 (fun z p => (q z (p.2 ▸ involution_mulVec_self)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have hDiffQuadPos := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show twistMatrix L y *ᵥ z = z from p.2 ▸ involution_mulVec_self, ← r.2, involution_mulVec_self])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := ad_bracket_eq_commutator (L := L) z w
  rw [c0, ad_zero, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have hLeftSpec := p.1.1
  have hRightSpec := r.1.1
  rw [ad_sub] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have hAABEqNegB : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← hRightSpec, pow_three']
  obtain ⟨k, -, hk⟩ := trace_idempotent_eq_nat_le_card (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have hMulCommOnRight : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at hLeftSpec
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, hMulCommOnRight, c2, ← c1, hLeftSpec, hAABEqNegB, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have hkPos : (0 : ℝ) < k := by have := hDiffQuadPos.trans_eq e; linarith
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hkPos
  linarith
theorem mulVec_mem_domain_of_translate {g g' : SquareMatrix n ℝ} (a : harm L g) (e : g * g' = 1) (h : y ∈ periodPoints2 L) (p : g *ᵥ y ∈ hermitianDomain2 L z) {x} (hx : x ∈ hermitianDomain2 L y) :
    g *ᵥ x ∈ hermitianDomain2 L z := by
  rw [hermitianDomain2, connectedComponentIn_eq p]
  have s : g.mulVec '' periodPoints2 L ⊆ periodPoints2 L := by rintro _ ⟨v, m, rfl⟩; exact a.periodPoints2 e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem inv_mulVec_mem_domain {g g' : SquareMatrix n ℝ} (a : harm L g) (e : g * g' = 1) (h : y ∈ periodPoints2 L) (p : g *ᵥ y ∈ hermitianDomain2 L z) {x}
    (hx : x ∈ hermitianDomain2 L z) : g' *ᵥ x ∈ hermitianDomain2 L y :=
  mulVec_mem_domain_of_translate (a.inv2 e) (mul_eq_one_comm.1 e) (a.periodPoints2 e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [hermitianDomain2, ← connectedComponentIn_eq p])
variable (L) in
def mulSpec (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem isHom_iff_structureMatrix {R : Type} [CommRing R] {g : SquareMatrix n R} : harm L g ↔ g * mulSpec L R = mulSpec L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * mulSpec L R) k (i, j) := fun i k j => by
    simp [ad, mulSpec, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (mulSpec L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, mulSpec, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem isHom_intMatrixToReal {g : SquareMatrix n ℤ} (h : harm L g) : harm L (intMatrixToReal2 g) := isHom_iff_structureMatrix.2 (by
  ext k p; simpa [mul_apply, mulSpec, intMatrixToReal2] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (isHom_iff_structureMatrix.1 h) k) p))
theorem twist_transpose_killing (h : y ∈ periodPoints2 L) : (twistMatrix L y)ᵀ * killingMatrix2 L ℝ = killingMatrix2 L ℝ * twistMatrix L y := by
  rw [← mul_one (_ * killingMatrix2 L ℝ), ← involution_mul_self h.1, ← mul_assoc, (isAut_involution h.1).killingMatrix2 (involution_mul_self h.1)]
theorem finite_conjugated_structure_matrices (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (D : Datum2) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.IntegralChangeOfBasis P c y ∧ β = P⁻¹.1 * mulSpec D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have hCastKillingMatrix : intMatrixToReal2 (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℝ := by ext; simp [intMatrixToReal2, killingMatrix2]
  have hMapTensorSelf : ∀ A : SquareMatrix D.n ℤ, intMatrixToReal2 (A ⊗ₖ A) = intMatrixToReal2 A ⊗ₖ intMatrixToReal2 A := fun A => by ext; simp [intMatrixToReal2]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (killingMatrix2 D.L ℝ ⊗ₖ killingMatrix2 D.L ℝ) * intMatrixToReal2 K' = (d : ℝ) • 1 :=
    ⟨(killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det, adjugate (killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ), by
      have : (killingMatrix2 D.L ℤ).det ≠ 0 := fun e => killing_det_ne_zero (R := ℝ) D.mem (by rw [← hCastKillingMatrix, intMatrixToReal2, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← hCastKillingMatrix, ← hMapTensorSelf, ← intCastMatrix_mul, mul_adjugate]
      generalize (killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det = e
      ext a b; simp only [intMatrixToReal2, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (mulSpec D.L ℤ)ᵀ * killingMatrix2 D.L ℤ)) (d • mulSpec D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := haStep hFrame7 ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(intMatrixToReal2 A * intMatrixToReal2 A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := PrimeFiltrationFamily.mem_period_points_of_mem_domain hy
  have hChiSquared := ((mulVec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ w).1
  have hChiIterate := ((mulVec_eq_zero_of_det_ne_zero _ _ _ _ _ m0 ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ (pow_pos hc 2) hChiSquared).1 _ m0 (min_le_right _ _))).2 _ χ
    ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.twistedKillingForm y = -((twistMatrix D.L y)ᵀ * killingMatrix2 D.L ℝ) := by rw [twist_transpose_killing p]; rfl
  have hTwistedKillingSymm : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef hy).1
  have a1 : ((d : ℝ) • mulSpec D.L ℝ)ᵀ * D.twistedKillingForm y = (D.twistedKillingForm y ⊗ₖ D.twistedKillingForm y) * -(intMatrixToReal2 K' * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ) := by
    rw [q, show ∀ X : SquareMatrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (intMatrixToReal2 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (mulSpec D.L ℝ), ← isHom_iff_structureMatrix.1 (isAut_involution p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.twistedKillingForm y ⊗ₖ D.twistedKillingForm y) 0 0 (D.twistedKillingForm y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show intMatrixToReal2 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (intMatrixToReal2 P.1 ⊗ₖ intMatrixToReal2 P.1) 0 0 (intMatrixToReal2 P.1) by
        ext (a | a) (b | b) <;> simp [intMatrixToReal2]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, intMatrixToReal2] using hChiIterate) (by
      have := (PrimeFiltrationFamily.twisted_killing_posDef hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, hTwistedKillingSymm, transpose_transpose] at a2
      rw [show intMatrixToReal2 A = fromBlocks 0 (-(intMatrixToReal2 K' * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ)) ((d : ℝ) • mulSpec D.L ℝ) 0 by
        rw [hA, ← hCastKillingMatrix]; ext (a | a) (b | b) <;> simp [intMatrixToReal2, mulSpec, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end PureShimura2.R
