/- Reading edition
Proves that Galois matrix families on a data point and its scalar extension stay
compatible modulo every level with the embedding and commuting with the extension
operator.
-/

import P.PureShimura.P.PadicLevelBoundsAndTaggedLimits

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup

theorem galois_transfer_along_extension (lv : F.CanonicalHeights2) (fn : GaloisTransportOfHomomorphisms) (hAuxGen2 : CorrespondenceCommutesWithCentralizer) : galoisTransferAlongExtension := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, hAuxGen2 _ _ _ _ _ _ m' Ω b.lieCenter N q⟩
  obtain ⟨β, hBetaFirst, hBetaMiddle, hBetaLast⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, hwProp, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [ratCongr_iff_limMatrix_intertwines c c'] at hBetaMiddle
  obtain ⟨B, rfl⟩ := exists_int_of_limMatrix_eq_rat ((IsCoherentSeq.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, hBetaMiddle, Matrix.mul_assoc, ← limMatrix_mul, limMatrix_eq_of_congr fun N p => congr_one_mul_comm (j N p), limMatrix_const_one, Matrix.mul_one])
  rw [← preservesLie_complexify, ← preservesLie_complexify, ← limMatrix_mul, ← limMatrix_mul, ← congr_iff_limMatrix_eq (IsCoherentSeq.mul c' (.const ι)) ((IsCoherentSeq.const B).mul c)] at hBetaMiddle
  suffices B = ι from this ▸ hBetaMiddle N q
  let Ψ := fun X : weights5 D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => Vec2 D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : SquareMatrix D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.lieCenter x) r).eq]
  have h0 : ∀ {X : weights5 D₁.n D.n ℤ}, D.Hom D₁ (queryKey X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, ad_map2, ringHom_comp_mulVec2]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.ad_mul_vec_antisymm, o, L.ad_mul_vec_antisymm (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.harm D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.ad_eq_ad_linear, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.ad_eq_ad_linear, h0 b.hom, h0 hBetaFirst, g1]
  have hgBound : sameValueAt 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : sameValueAt 3 B ι := by
      have := sameValueAt_trans (sameValueAt_symm (sameValueAt_mul2 congr_refl2 hwProp)) (sameValueAt_trans (sameValueAt_symm (hBetaMiddle 3 three_pos)) (sameValueAt_mul2 v3 congr_refl2))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact dvd_mulVec_sub (sameValueAt_mul2 congr_refl2 t) _ i
  have hMulIota : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have hFixIotaVec : realMatrix (queryKey g) *ᵥ realMatrix (queryKey ι) *ᵥ y = realMatrix (queryKey ι) *ᵥ y := by
    rw [mulVec_mulVec, ← ratMatrixToReal_mul, ← intCastMatrix_mul4, hMulIota]
    exact hBetaLast.symm
  obtain ⟨γ, t, rfl⟩ := (neat_level_three_action lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (congr_iff_reduce_eq2.1 hgBound)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), hasHomogeneousRepresentation_map2 (Int.castRingHom ℚ) g2⟩ _ w' (hFixIotaVec.symm ▸ w')
  rw [← hMulIota, (neat_level_three_action lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨isAut_unipotent_real lv t, hgBound⟩) _ w' (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ ▸ hFixIotaVec), Units.val_one, Matrix.one_mul]

end PureShimura2.baseMultiplicity
