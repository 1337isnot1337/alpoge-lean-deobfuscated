/- Reading edition
Builds the tensor product Lie structure with an étale algebra, computes its adjoint action
and Killing form, and uses this to verify the scalar extension and filtration transfer
interfaces.
-/

import P.PureShimura.R.ReductionInterfacesForLieGaloisBounds
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.T.TotallyRealPrimitiveGenerators
import P.PureShimura.K.KroneckerTensorMatrixIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity.ThetaNormalization2
open Matrix PureShimura2.L
theorem thetaNormalization_holds : SplittingStatement := fun ℓ _ j h => exists_totally_real_generator_complex ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : LieLattice2 n) {μ : Fin d → SquareMatrix d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def lowerTail : LieLattice2 (n * d) where
  c p := tensor2 (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := tensor_struct_commutator L.jac s1 s2 _ _ _ _
theorem ad_tensorLie_embed {u : Vec2 d ℤ} (mulVec_eq_zero_of_det_ne_zero : ∑ k, u k • μ k = 1) (x : Vec2 n R) :
    ad (lowerTail L s1 s2) R (tensorColumn 1 (fun k => (u k : R)) *ᵥ x) = tensor2 (ad L R x) 1 := sum_valClosure_smul_tensor mulVec_eq_zero_of_det_ne_zero x
theorem killing_tensorLie : killingMatrix2 (lowerTail L s1 s2) R = tensor2 (killingMatrix2 L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((tensor2 (L.c (eq n d p).1) (μ (eq n d p).2) * tensor2 (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [tensor_mul_tensor, trace_tensor, Int.cast_mul]
  rfl
end
theorem totallyRealReduction_holds : TotallyRealReductionStatement := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, mulVec_eq_zero_of_det_ne_zero, hFrame, scale, hScaleSpec, hSpec⟩ := exists_orderStructureConstants m r
  have pt : ∀ y ∈ periodPoints2 D.L, tensorColumn 1 (fun k => (u k : ℝ)) *ᵥ y ∈ periodPoints2 (lowerTail D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [ad_tensorLie_embed D.L s1 s2 mulVec_eq_zero_of_det_ne_zero]
    · rw [pow_three, tensor_mul_tensor, tensor_mul_tensor, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (tensorRight2 _) _
    · rw [one_add_two_tensor_sq, killing_tensorLie, tensor_mul_tensor, mul_one]
      exact neg_tensor_posDef h.2 hSpec
  refine ⟨⟨_, lowerTail D.L s1 s2, _, pt _ D.mem⟩, tensorColumn 1 u, tensor2 1 w, ⟨fun x => ?_, fun y h => ?_⟩, tensor_one_commutes_sum hFrame,
    ⟨m, (Polynomial.aeval_algHom_apply (identityTensorAlgHom D.n _) w f).trans (by rw [scale, map_zero])⟩, tensor_power_basis_bijective hScaleSpec⟩
  · show (tensorColumn 1 u).map Int.cast * _ = ad (lowerTail D.L s1 s2) ℚ ((tensorColumn 1 u).map Int.cast *ᵥ x) * (tensorColumn 1 u).map Int.cast
    rw [valClosure_map, ad_tensorLie_embed D.L s1 s2 mulVec_eq_zero_of_det_ne_zero, valClosure_mul, tensor_mul_valClosure, one_mulVec, one_mul, mul_one]
  · have e : ((tensorColumn (1 : SquareMatrix D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = tensorColumn 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (valClosure_map u)
    refine (congrArg (fun M => M *ᵥ y ∈ hermitianDomain2 (lowerTail D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : Vec2 D.n ℝ => tensorColumn 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := periodPoints2 (lowerTail D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {R S : Type} [CommRing R] [CommRing S]
theorem ad_map3 (f : R →+* S) (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem map_lieHom_intertwines (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine ratio_scalar_descends (mulLeftLinearMap _ S (α.map f) ∘ₗ adLinear L S) (mulRightLinearMap _ S (α.map f) ∘ₗ adLinear L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, ad_map3] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), map_comp_single] at this
theorem map_commutes_ad (f : R →+* S) {Ω : SquareMatrix n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine ratio_scalar_descends (LinearMap.mulRight S (Ω.map f) ∘ₗ adLinear L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ adLinear L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, ad_map3, map_comp_single] at this
  exact this
theorem ad_center_mul {T : SquareMatrix n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : Vec2 n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [ad_mul_vec_antisymm, mulVec_mulVec, b, ← mulVec_mulVec, ad_mul_vec_antisymm z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem uniformDimensionWitnessBound_holds : uniformDimensionWitnessBound := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, hBasis⟩ := exists_dual_basis_matrices B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, hPredsDef, hScalarsFormula, hEvalAd, hFourCoord, hJacobian⟩ := exists_intertwining_matrix_of_irreducible_root (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((eval_map_intCast2 f θ).trans z)
    (B.rel.1.natDegree_map _) (aeval_map_eq_zero2 B.rel.2) u1 hBasis
  have hm := map_lieHom_intertwines (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := map_commutes_ad (Int.castRingHom ℚ_[ℓ]) B.lieCenter
  have q0 := hPredsDef 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 hPredsDef hScalarsFormula hEvalAd hFourCoord hJacobian
  choose P₁ hP using fun k => hJacobian (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have hAdConj : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [ad_add, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, ad_add, Matrix.add_mul]
    · rw [ad_zero, show j ∘ (0 : Vec2 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, ad_zero, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, hPredsDef, smul_mulVec, one_mulVec, ad_smul, ← mulVec_mulVec, ad_center_mul fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, hScalarsFormula, Matrix.smul_mul, Matrix.smul_mul, hEvalAd _ _ (hm y).symm (ce _), ad_map3]
  have hConjTriple : ∀ {A B C : SquareMatrix D₁.n ℚ_[ℓ]} {A' B' C' : SquareMatrix D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => hFourCoord _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (hFourCoord _ ?_), fun k n => hFourCoord _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => hFourCoord _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.kernel_iff_of_simple_factors k l n, Matrix.zero_mul]),
    fun k l m x n => hConjTriple (hP m) (hAdConj _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.monoElt k l m _ n)⟩,
    fun U h b hB k hW => ?_, fun g g₁ a b h k l n => hConjTriple (hP l) (hEvalAd g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, hB, rfl⟩ k hW)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : Vec2 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end PureShimura2.baseMultiplicity.ThetaNormalization2
