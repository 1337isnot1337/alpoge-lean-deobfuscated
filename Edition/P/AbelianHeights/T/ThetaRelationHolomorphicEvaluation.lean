/- Reading edition
Collects determinant row-update identities and pointwise evaluation formulas for theta
constants, frame determinants and relation coefficients as holomorphic functions, relating
the cone map to these values.
-/

module
public import P.AbelianHeights.P.PartnerCompatibilityViaDualNumbers
public import P.AbelianHeights.S.SiegelChartThetaJacobians

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
open MvPolynomial Matrix ArithmeticCore.HeightUnderFieldExtension

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem det_mul_eq_sum_updateRow (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem det_updateRow_matrix (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem aeval_weighted_scale3 {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem aeval_comp_ringHom3 {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem holomorphic_ext {F G : SiegelChartAlgebra g} (h : ∀ p : siegelChartOpen g, holomorphicAlgebra.value2 p F = holomorphicAlgebra.value2 p G) :
    F = G :=
  Subtype.ext (funext h)

theorem value_thetaConstant (c : ThetaCharacteristic g M) (p : siegelChartOpen g) :
    holomorphicAlgebra.value2 p (thetaGenerator M c) = p.1 none * thetaConstant M (symmetricMatrixOfCoordinates p.1) c :=
  scaledThetaConstant_apply M c p

theorem value_frame_det (E : Fin g → ThetaCharacteristic g M) (p : siegelChartOpen g) :
    holomorphicAlgebra.value2 p (scaledGradientDet M E) = p.1 none ^ (g + 2) * gradientThetaDet M (symmetricMatrixOfCoordinates p.1) E :=
  scaledGradientDet_apply M E p

variable (T : ThetaConeRealization g M)

theorem rho_eq_aeval (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M → ThetaCharacteristic g M →
  MvPolynomial (Option (ThetaCharacteristic g M)) ℤ}

def relationCoeffHolomorphic (R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M → ThetaCharacteristic g M →
    MvPolynomial (Option (ThetaCharacteristic g M)) ℤ) (a : ThetaCharacteristic g M) (e e' : EvenChar g M)
    (c : ThetaCharacteristic g M) : SiegelChartAlgebra g :=
  aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) (thetaGenerator M))
    (R a e e' c)

theorem rho_relation_coeff (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (thetaConeData T R U).E)
    (c : T.cone.θ) : T.ρ ((thetaConeData T R U).R a e e' c) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (relationCoeffHolomorphic R (T.thetaEquiv a) e e' (T.thetaEquiv c)) := by
  change T.ρ (aeval _ (R (T.thetaEquiv a) e e' (T.thetaEquiv c))) = _
  unfold relationCoeffHolomorphic
  rw [← aeval_comp_ringHom3, ← aeval_comp_ringHom3]
  congr 2
  funext o
  cases o with
  | none => simp [T.hRhoRoot, IsScalarTower.algebraMap_apply ℂ (SiegelChartAlgebra g) (FunctionField3 g)]
  | some b => simp [T.hRhoX2]

theorem value_relation_coeff {s : ℕ} (hR : IsGradientRelationFamily s R) (p : siegelChartOpen g) (a e e' c) :
    holomorphicAlgebra.value2 p (relationCoeffHolomorphic R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) (thetaConstant M (symmetricMatrixOfCoordinates p.1)))
        (R a e e' c) := by
  show (holomorphicAlgebra.value2 p : SiegelChartAlgebra g →+* ℂ) (aeval _ _) = _
  rw [← aeval_comp_ringHom3, ← aeval_weighted_scale3 ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show holomorphicAlgebra.value2 p (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) = p.1 none ^ 0 * thetaRootOfUnity M
    simp
  | some b =>
    show holomorphicAlgebra.value2 p (thetaGenerator M b) = p.1 none ^ 1 * thetaConstant M (symmetricMatrixOfCoordinates p.1) b
    rw [value_thetaConstant, pow_one]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
