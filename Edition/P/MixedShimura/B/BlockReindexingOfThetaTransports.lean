/- Reading edition
Reindexes matrices into symplectic block form, computes index equations and the standard
form, and proves theta transports are equivalent to torsion matching conditions on the
reindexed blocks.
-/

import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs
import P.Siegel.T.TensorPowersOfThetaData
import P.Siegel.N.NormalizedConjugateThetaExistence
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.G
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints (complexEquality L tripleNormLimit AffineThetaData integralSymplecticBlock hInitialBound3 ValuationFieldModels extendedForm BlockMatrix matrixCentralizer realPeriodCoords hMem8 intToComplex3 integerLattice4 congr_iff_limMatrix_eq congruent_iff_map_eq theta_datum compatibleLift_iff_transport IsAsymptoticallyDivisible HasBoundedDenominator4 topRightBlock bottomRightBlock standard_J_symplecticForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u : ℕ → MatrixFamily (g + r) ℤ}

def reindexedSubmatrix {R : Type} (A : MatrixFamily (g + r) R) : BlockMatrix (SymplecticIndex g) (Fin r) R := A.submatrix (e3 g r) (e3 g r)
theorem blockRestrict_reindex {R : Type} (A : BlockMatrix (SymplecticIndex g) (Fin r) R) : reindexedSubmatrix (reindex (e3 g r) (e3 g r) A) = A := by ext; simp [reindexedSubmatrix]
theorem blockRestrict_mul {R : Type} [CommRing R] (A B : MatrixFamily (g + r) R) : reindexedSubmatrix (A * B) = reindexedSubmatrix A * reindexedSubmatrix B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem upperBlock_eq_toBlocks11 {R : Type} (A : MatrixFamily (g + r) R) : castBlock A = (reindexedSubmatrix A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem embed_inl_inl (i : Fin g) : e3 g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem embed_inl_inr (i : Fin g) : e3 g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem index_inr_inl (i : Fin r) : e3 g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem index_inr_inr (i : Fin r) : e3 g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem blockRestrict_J : reindexedSubmatrix (J (Fin (g + r)) ℤ) = extendedForm (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [reindexedSubmatrix, J, extendedForm, embed_inl_inl, embed_inl_inr, index_inr_inl, index_inr_inr, one_apply, Fin.ext_iff] <;> omega
theorem rel_blockRestrict_iff {N : ℕ} {A B : MatrixFamily (g + r) ℤ} : GaloisActionOnDomainPoints.sameValueAt N (reindexedSubmatrix A) (reindexedSubmatrix B) ↔ CongruentMod N A B :=
  ⟨fun h i j => by simpa [reindexedSubmatrix] using h ((e3 g r).symm i) ((e3 g r).symm j), fun h _ _ => h _ _⟩
theorem unipotent_blockRestrict_iff {A : MatrixFamily (g + r) ℤ} :
    GaloisActionOnDomainPoints.IsFixedLastRows (reindexedSubmatrix A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (e3 g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (e3 g r).surjective a
    exact (congrFun h a).trans (by simp [← index_inr_inr, Pi.single_apply])
  · simp [← index_inr_inr, Pi.single_apply]
theorem theta_eq_complex_theta_of_real (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : realOrder τ y = complexEquality τ (realPeriodCoords y) := by
  unfold realOrder complexEquality GaloisActionOnDomainPoints.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, GaloisActionOnDomainPoints.intVecToComplex_apply, sub_eq_add_neg, neg_div, realPeriodCoords]
theorem pairing_eq_L (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : lowerTail τ x y = L (J (Fin g) ℤ) (realPeriodCoords x) (complexEquality τ) (realPeriodCoords y) := by
  rw [lowerTail, GaloisActionOnDomainPoints.translate_apply, theta_eq_complex_theta_of_real, GaloisActionOnDomainPoints.logDeriv2, ← GaloisActionOnDomainPoints.ofReal_realMatrix, GaloisActionOnDomainPoints.realToComplex_mulVec_cast, GaloisActionOnDomainPoints.realCast_J]
  congr 2
  · simp [dotProduct, realPeriodCoords]
  · ext; simp [realPeriodCoords, add_comm]
abbrev thetaCoordAt (T : CoordinateFamily (g + r)) := tripleNormLimit (J (Fin g) ℤ) (complexEquality (tau2 T)) (local_rules (lowerUnit T)) (hSignSq T)
abbrev CompatibilityData (σ : ℂ ≃+* ℂ) (T T' : CoordinateFamily (g + r)) (U : ℕ → BlockMatrix (SymplecticIndex g) (Fin r) ℤ) : Prop :=
  AffineThetaData (J (Fin g) ℤ) σ (complexEquality (tau2 T)) (complexEquality (tau2 T')) (local_rules (lowerUnit T)) (local_rules (lowerUnit T')) (hSignSq T) (hSignSq T') U
theorem rankStructure_eq_thetaCoord (b1 : hBOne) (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℚ) : rankStructure T y = thetaCoordAt T fun a => (y (e3 g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : SymplecticIndex g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (e3 g r).symm :=
    ⟨fun i => y (e3 g r (.inl i)), fun i => y (e3 g r (.inr (.inl i))), fun i => -y (e3 g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (e3 g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (e3 g r).symm) (e3 g r a) : ℚ) : ℂ)) =
      GaloisActionOnDomainPoints.sumElimTriple (realPeriodCoords fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [realPeriodCoords]
  rw [((b1 g r).1 T hT).1, e, thetaCoordAt, GaloisActionOnDomainPoints.extendedTheta_triple, pairing_eq_L, show realPeriodCoords (lowerUnit T *ᵥ fun j => (m j : ℝ)) = local_rules (lowerUnit T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [realPeriodCoords, local_rules, mulVec, dotProduct]]
theorem rankStructure_div_eq (b1 : hBOne) (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℤ) (N : ℕ) :
    (rankStructure T fun i => (y i : ℚ) / N) = thetaCoordAt T ((N : ℂ)⁻¹ • matrixCentralizer (y ∘ e3 g r)) := by
  rw [rankStructure_eq_thetaCoord b1 hT]; congr 1; ext a; simp [GaloisActionOnDomainPoints.intVecToComplex_apply, div_eq_inv_mul]
theorem mulVec_comp_index (A : MatrixFamily (g + r) ℤ) (y : SymplecticIndex (g + r) → ℤ) : (A *ᵥ y) ∘ e3 g r = reindexedSubmatrix A *ᵥ (y ∘ e3 g r) := by
  rw [reindexedSubmatrix, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem galois_value_iff_block (b1 : hBOne) (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : MatrixFamily (g + r) ℤ} : (∀ y : SymplecticIndex (g + r) → ℤ, σ (rankStructure T fun i => (y i : ℚ) / N) = κ * rankStructure T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ integerLattice4 _ → σ (thetaCoordAt T y) = κ * thetaCoordAt T' (hMem8 (reindexedSubmatrix A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [rankStructure_div_eq b1 hT, rankStructure_div_eq b1 hT', mulVec_comp_index, ← GaloisActionOnDomainPoints.intToComplex_mulVec_cast, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact GaloisActionOnDomainPoints.cast_mem_lattice _)⟩
  have := h (m ∘ (e3 g r).symm)
  rwa [show (m ∘ (e3 g r).symm) ∘ e3 g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem symplectic_rel_iff_block {N : ℕ} {A : MatrixFamily (g + r) ℤ} {k : ℤ} : CongruentMod N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    GaloisActionOnDomainPoints.sameValueAt N ((reindexedSubmatrix A)ᵀ * extendedForm (Fin r) (J (Fin g) ℤ) * reindexedSubmatrix A) (k • extendedForm (Fin r) (J (Fin g) ℤ)) := by
  rw [← rel_blockRestrict_iff, blockRestrict_mul, blockRestrict_mul, ← blockRestrict_J]; rfl
theorem matches_on_torsion_of_theta_transform (b1 : hBOne) (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      CongruentMod N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : SymplecticIndex (g + r) → ℤ,
      σ (rankStructure T fun i => (y i : ℚ) / N) = κ * rankStructure T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : CompatibilityData σ T T' fun N => reindexedSubmatrix (u N) :=
  ⟨⟨fun N N' a b => rel_blockRestrict_iff.2 (action_entry_compatible N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, symplectic_rel_iff_block.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (galois_value_iff_block b1 hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => unipotent_blockRestrict_iff.2 (row N)⟩
theorem matches_on_torsion_of_matrix_compatibility (b1 : hBOne) (m : GaloisThetaTransport2 σ T T' u) : CompatibilityData σ T T' fun N => reindexedSubmatrix (u N) := matches_on_torsion_of_theta_transform b1 m.src m.tgt m.action_entry_compatible m.row m.mul m.val
theorem transport_of_matchesOnTorsion (l1 : coefficientNorm2) (b1 : hBOne) (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) (m : CompatibilityData σ T T' fun N => reindexedSubmatrix (u N)) :
    GaloisThetaTransport2 σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', compatibleLift_iff_transport.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => rel_blockRestrict_iff.1 (m.am.action_entry_compatible N N' a b), fun N => unipotent_blockRestrict_iff.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, symplectic_rel_iff_block.2 a.2⟩, κ, V.1,
    fun N N' a b => (galois_value_iff_block b1 hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [upperBlock_eq_toBlocks11]; exact (m.integralMatrixAction (theta_datum l1 hT'.2) V).2.1
theorem transport_of_reindexed (l1 : coefficientNorm2) (b1 : hBOne) (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) {U : ℕ → BlockMatrix (SymplecticIndex g) (Fin r) ℤ}
    (m : CompatibilityData σ T T' U) : GaloisThetaTransport2 σ T T' fun N => reindex (e3 g r) (e3 g r) (U N) :=
  transport_of_matchesOnTorsion l1 b1 hT hT' (by simpa only [blockRestrict_reindex] using m)
theorem theta_family_eq_symplectic_theta_family (M : ℕ) (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : eval2 M τ y = GaloisActionOnDomainPoints.levelThetaValue (J (Fin g) ℤ) (complexEquality τ) M (realPeriodCoords y) := by
  ext c
  rw [eval2, pairing_eq_L, GaloisActionOnDomainPoints.levelThetaValue, show (realPeriodCoords fun i => ((c i : ℕ) : ℝ) / M) = GaloisActionOnDomainPoints.level2 M c by
    ext; simp [realPeriodCoords, GaloisActionOnDomainPoints.level2, GaloisActionOnDomainPoints.intVecToComplex_apply, div_eq_inv_mul]]
theorem theta_property_of_scaled_basis_bound (h : RelativeScaledBasisBound) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : GaloisActionOnDomainPoints.ProjectiveThetaEmbedding (J (Fin g) ℤ) (complexEquality τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← theta_family_eq_symplectic_theta_family]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← theta_family_eq_symplectic_theta_family, ← theta_family_eq_symplectic_theta_family] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, GaloisActionOnDomainPoints.cast_mem_lattice l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [realPeriodCoords, GaloisActionOnDomainPoints.intVecToComplex_apply, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← theta_family_eq_symplectic_theta_family]; exact b _
    exact ⟨_, GaloisActionOnDomainPoints.isReal_realCoords y, theta_family_eq_symplectic_theta_family _ τ y ▸ p⟩
theorem realCast_im_zero {a b : Type} (X : Matrix a b ℝ) : GaloisActionOnDomainPoints.IsRealMatrix (local_rules X) := fun _ _ => ofReal_im _

theorem extendedGroupLaw (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : ThetaTransformationLaw := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := GaloisActionOnDomainPoints.exists_character_twist_vector (theta_datum l1 h0) hs
  refine ⟨e, fun h => h1 (GaloisActionOnDomainPoints.ratIndicator_invariant_of_level_two l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := GaloisActionOnDomainPoints.theta_pullback_eq_smul_translate (theta_datum l1 hτ) (theta_datum l1 (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ hτ).1) hs (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [theta_eq_complex_theta_of_real, GaloisActionOnDomainPoints.toR_intCast_eq_real, ← GaloisActionOnDomainPoints.realToComplex_mulVec_cast, GaloisActionOnDomainPoints.ofReal_realMatrix, h, pairing_eq_L, show (realPeriodCoords fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • matrixCentralizer e by
    ext; simp [realPeriodCoords, GaloisActionOnDomainPoints.intVecToComplex_apply, div_eq_inv_mul]]
theorem galois_transport_existence_of_inputs (l1 : coefficientNorm2) (hHeightBound41 : MixedCoordinateStatement) (hF : RelativeScaledBasisBound) (b1 : hBOne) : GaloisTransportExistence := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (compatibleLift_iff_transport.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, hSrc, hTgt, hLift, a7⟩ := GaloisActionOnDomainPoints.GaloisThetaSystem3.lift ⟨⟨_, _, theta_datum l1 m.src⟩, ⟨_, _, theta_datum l1 m.tgt⟩, h, V,
    theta_property_of_scaled_basis_bound hF m.src, theta_property_of_scaled_basis_bound hF m.tgt⟩ (realCast_im_zero (lowerUnit T)) (hSignSq T) hL
  obtain ⟨k, M⟩ := GaloisActionOnDomainPoints.exists_extended_transport h (theta_datum l1 m.tgt) V.1 hTgt (fun N hN => congruent_iff_map_eq.2 (by rw [hLift N hN])) a7
  obtain ⟨c1, c2, hCBound, hCLe, -⟩ := (hHeightBound41 g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : local_rules (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [local_rules, a1 i j]
  refine ⟨_, _, transport_of_reindexed l1 b1 hT c1 (by rw [CompatibilityData, c2, hCBound, hCLe, e]; exact M), c2, fun N => by rw [upperBlock_eq_toBlocks11, blockRestrict_reindex]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (e3 g r).surjective a <;> simp [← index_inr_inr, integralSymplecticBlock, hInitialBound3, a3, hSrc, Pi.single_apply, one_apply]
theorem galois_action_of_theta_compatibility (l1 : coefficientNorm2) (b1 : hBOne) (h : GaloisTransportExistence) : GaloisTransportExists := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := matches_on_torsion_of_matrix_compatibility b1 m'
  obtain ⟨k', hk', n, -⟩ := X.block_form_decomposition standard_J_symplecticForm h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := congruent_iff_map_eq.1 (GaloisActionOnDomainPoints.congruent_degree_of_zmod_eq (g := g) (GaloisActionOnDomainPoints.intCast_eq_of_exp_div_eq h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := GaloisActionOnDomainPoints.intCast_eq_of_exp_div_eq h2 (hk'.symm.trans z)
  have e3 : topRightBlock (reindexedSubmatrix (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← index_inr_inr, Pi.single_apply, topRightBlock, reindexedSubmatrix] using congrFun (q j) (e3 g r (.inl i))
  have hZero : bottomRightBlock (reindexedSubmatrix (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← index_inr_inr, Pi.single_apply, bottomRightBlock, reindexedSubmatrix] using congrFun (q j) (MixedShimura2.e3 g r (.inr (.inl i)))
  have hOne : integralSymplecticBlock (J (Fin g) ℤ) (GaloisActionOnDomainPoints.degree4 g 1) (0 : IsPowerProductForm g r ℤ) 1 0 = 1 := by simp [integralSymplecticBlock, hInitialBound3, GaloisActionOnDomainPoints.scalarBlock_one]
  have c : GaloisActionOnDomainPoints.sameValueAt (2 * M ^ 2) (reindexedSubmatrix (u (2 * M ^ 2))) 1 := congr_iff_limMatrix_eq.2 ((congr_iff_limMatrix_eq.1 n).trans (by
    rw [← hOne, e3, hZero, ← upperBlock_eq_toBlocks11, p, e, ← GaloisActionOnDomainPoints.degree4]
    simp only [integralSymplecticBlock, GaloisActionOnDomainPoints.zmodCast_eq, GaloisActionOnDomainPoints.blockMatrix_map, GaloisActionOnDomainPoints.map_neg_transpose_mul, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : SymplecticIndex (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (rankStructure T y) = κ * rankStructure T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (MixedShimura2.e3 g r a) : ℂ)) ∈ integerLattice4 _ :=
      ⟨n ∘ MixedShimura2.e3 g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [rankStructure_eq_thetaCoord b1 hT, rankStructure_eq_thetaCoord b1 m'.tgt, V M _ h2 dvd_rfl _ hz, GaloisActionOnDomainPoints.extendedTheta_eq_of_congruent (theta_datum l1 m'.pure.tgt) (X.row _)
      (hOne ▸ GaloisActionOnDomainPoints.blockMatrix_lastRowsFixed _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end MixedShimura2.G
