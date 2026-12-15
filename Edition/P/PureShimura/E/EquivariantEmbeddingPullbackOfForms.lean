/- Reading edition
Shows that a rational Lie-equivariant embedding intertwines adjoint, projector and period
constructions, pulls back modular forms with weight multiplied by a determinant exponent,
and decomposes the target into commutant-twisted copies.
-/

import Mathlib
import P.PureShimura.S.SimpleStabilizerAndPullback

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix
open W (reindexRat AdmissibleExtension isIrreducibleDatum)
open Transfer4 (queryKey)

section
variable {R : Type} [CommRing R]

theorem ad_map_ringHom5 {m : ℕ} (L : LieLattice2 m) {S : Type} [CommRing S] (φ : R →+* S) (x : Vec2 m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem ad_eq_sum_basis {m : ℕ} (L : LieLattice2 m) (v : Vec2 m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem map_intertwines_ad {D D₁ : Datum2} {ι : SymplecticGrowth D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : Vec2 D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ringHom5] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : Vec2 D.n ℚ) j)) = (Pi.single i 1 : Vec2 D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : Vec2 D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : Vec2 D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [ad_eq_sum_basis D.L z, Matrix.mul_sum]
  rw [ad_eq_sum_basis D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [ad_eq_sum_basis D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem ad_self_mulVec2 {m : ℕ} (L : LieLattice2 m) (x : Vec2 m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem pm_mulVec_complexify_eq_zero (D : Datum2) (y : Vec2 D.n ℝ) : D.pm y *ᵥ permutationTags y = 0 := by
  have a : D.complexAdjoint y *ᵥ permutationTags y = 0 := ad_self_mulVec2 D.L (permutationTags y)
  unfold Datum2.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem co_self_eq_zero2 (D : Datum2) (y : Vec2 D.n ℝ) : D.co y y = 0 := by
  unfold Datum2.co; rw [pm_mulVec_complexify_eq_zero, Matrix.mulVec_zero, smul_zero]

theorem sq_intertwine {m n : ℕ} {A₁ : SquareMatrix m ℂ} {A : SquareMatrix n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev ratMatrixToComplex4 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : Datum2} {ι : SymplecticGrowth D D₁}

theorem complexify_embed (y : Vec2 D.n ℝ) : permutationTags (reindexRat ι y) = ratMatrixToComplex4 ι *ᵥ permutationTags y := by
  ext i
  simp [permutationTags, reindexRat, ratMatrixToComplex4, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem adjoint_intertwine2 (y : Vec2 D.n ℝ) : D₁.complexAdjoint (reindexRat ι y) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * D.complexAdjoint y := by
  unfold Datum2.complexAdjoint; rw [complexify_embed]; exact (map_intertwines_ad h (Rat.castHom ℂ) (permutationTags y)).symm

theorem pm_intertwine (y : Vec2 D.n ℝ) : D₁.pm (reindexRat ι y) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * D.pm y := by
  have a := adjoint_intertwine2 h y
  have a2 := sq_intertwine a
  unfold Datum2.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem combo_intertwine (y : Vec2 D.n ℝ) : D₁.bracket2 (reindexRat ι y) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * D.bracket2 y := by
  have a := adjoint_intertwine2 h y
  have a2 := sq_intertwine a
  unfold Datum2.bracket2
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem e2_intertwine (Z : Vec2 D.n ℂ) : D₁.e2 (ratMatrixToComplex4 ι *ᵥ Z) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * D.e2 Z := by
  have a := (map_intertwines_ad h (Rat.castHom ℂ) Z).symm
  have a2 := sq_intertwine a
  unfold Datum2.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev projectorPairMatrix (D : Datum2) (y₁ y : Vec2 D.n ℝ) : SquareMatrix D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem projectorPair_intertwine (y₁ y : Vec2 D.n ℝ) : projectorPairMatrix D₁ (reindexRat ι y₁) (reindexRat ι y) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * projectorPairMatrix D y₁ y := by
  have p := pm_intertwine h y
  have p₁ := pm_intertwine h y₁
  have q : (1 - D₁.pm (reindexRat ι y)) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (reindexRat ι y₁)) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [projectorPairMatrix]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (reindexRat ι y)) (ratMatrixToComplex4 ι), q]
  simp only [Matrix.mul_assoc]

theorem co_embed_eq (inj : Function.Injective (ratMatrixToComplex4 ι).mulVec) (y₁ y : Vec2 D.n ℝ)
    (hM : IsUnit (projectorPairMatrix D₁ (reindexRat ι y₁) (reindexRat ι y)).det) :
    D₁.co (reindexRat ι y₁) (reindexRat ι y) = ratMatrixToComplex4 ι *ᵥ D.co y₁ y := by
  have hPointPair := projectorPair_intertwine h y₁ y
  set M₁ := projectorPairMatrix D₁ (reindexRat ι y₁) (reindexRat ι y)
  set M := projectorPairMatrix D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPointPair, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have hDetMUnit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (ratMatrixToComplex4 ι *ᵥ w) = ratMatrixToComplex4 ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, hPointPair,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDetMUnit, Matrix.mul_one]
  have hw : D₁.pm (reindexRat ι y) *ᵥ permutationTags (reindexRat ι y₁) = ratMatrixToComplex4 ι *ᵥ (D.pm y *ᵥ permutationTags y₁) := by
    rw [complexify_embed, Matrix.mulVec_mulVec, pm_intertwine h y, ← Matrix.mulVec_mulVec]
  unfold Datum2.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : Datum2} {ι : SymplecticGrowth D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem conjugated_block_intertwine (β₁ : SquareMatrix D₁.n ℂ) (g : SquareMatrix D.n ℂ) (hβ : β₁ * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * g) (y₀ : Vec2 D.n ℝ)
    (Z : Vec2 D.n ℂ) :
    (D₁.bracket2 (reindexRat ι y₀) * β₁ * D₁.e2 (ratMatrixToComplex4 ι *ᵥ Z) * D₁.bracket2 (reindexRat ι y₀) + (1 - D₁.bracket2 (reindexRat ι y₀))) * ratMatrixToComplex4 ι =
      ratMatrixToComplex4 ι * (D.bracket2 y₀ * g * D.e2 Z * D.bracket2 y₀ + (1 - D.bracket2 y₀)) := by
  have p := combo_intertwine h y₀
  have e := e2_intertwine h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.bracket2 _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem embed_injective3 {D D₁ : Datum2} {ι : SymplecticGrowth D D₁} (inj : Function.Injective (ratMatrixToComplex4 ι).mulVec) :
    Function.Injective (reindexRat ι : Vec2 D.n ℝ → Vec2 D₁.n ℝ) := by
  intro u v e
  have e' : ratMatrixToComplex4 ι *ᵥ permutationTags u = ratMatrixToComplex4 ι *ᵥ permutationTags v := by rw [← complexify_embed, ← complexify_embed, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : Datum2} {ι : SymplecticGrowth D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (ratMatrixToComplex4 ι).mulVec)
  (hX : ∀ y ∈ D.X, reindexRat ι y ∈ D₁.X) (hy : D₁.y₀ = reindexRat ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem co_basepoint_embed {y : Vec2 D.n ℝ} (hyMem10 : y ∈ D.X) : D₁.co D₁.y₀ (reindexRat ι y) = ratMatrixToComplex4 ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (periodPoints2 D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (projectorPairMatrix D₁ (reindexRat ι D.y₀) (reindexRat ι y)).det
  · rw [hy]; exact co_embed_eq h inj _ _ hM
  · have z : D₁.co D₁.y₀ (reindexRat ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [co_self_eq_zero2, hy]; unfold Datum2.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y hyMem10) m0 z
    rw [hy] at e
    have := embed_injective3 inj e
    subst this
    rw [hy, co_self_eq_zero2, co_self_eq_zero2, Matrix.mulVec_zero]

theorem polyGrowth_pullback {f : Vec2 D₁.n ℝ → ℂ} (hf : f ∈ D₁.polynomialGrowthFunctions) : (fun y => f (reindexRat ι y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (ratMatrixToComplex4 ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : Vec2 D.n ℂ => ratMatrixToComplex4 ι *ᵥ z) := by
      have : (fun z : Vec2 D.n ℂ => ratMatrixToComplex4 ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ratMatrixToComplex4 ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, hyMem10, rfl⟩
    exact ⟨reindexRat ι y, hX y hyMem10, co_basepoint_embed h inj hX hy hinj hyMem10⟩
  · intro y hyMem10
    show f (reindexRat ι y) = φ (ratMatrixToComplex4 ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y hyMem10), co_basepoint_embed h inj hX hy hinj hyMem10]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, reindexRat ι y = L y := by intro y; simp [L, reindexRat]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y hyMem10 => ?_⟩
    have b : 1 + ‖reindexRat ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (reindexRat ι y)‖ ≤ C * (1 + ‖reindexRat ι y‖) ^ k := hC _ (hX y hyMem10)
      _ ≤ max C 0 * (1 + ‖reindexRat ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem complexify_mulVec_injective_of_rank {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (ratMatrixToComplex4 ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have hGramMulVecInjective : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hGramMulVecInjective)
  have Gc : IsUnit ((ratMatrixToComplex4 ι)ᵀ * ratMatrixToComplex4 ι).det := by
    have : (ratMatrixToComplex4 ι)ᵀ * ratMatrixToComplex4 ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have hMulVecInjective3 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply hMulVecInjective3
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem basepoint_mem_domain2 (D : Datum2) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (periodPoints2 D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem co_basepoint_injOn (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) (D : Datum2) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, hCoeSpec⟩ := coe D D.y₀ (basepoint_mem_domain2 D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', hPreimageMem, rfl⟩ := hb.surjOn hy'
  rw [(hCoeSpec b hb1).1, (hCoeSpec b' hPreimageMem).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.residue_partition_sum_mem, permutationTags] using this
  rw [this]

def rebase (D : Datum2) (y₁ : Vec2 D.n ℝ) (m : y₁ ∈ D.X) : Datum2 := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem rebase_domain (D : Datum2) (y₁ : Vec2 D.n ℝ) (m : y₁ ∈ D.X) : (rebase D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem rebase_congruenceSubgroup (D : Datum2) (y₁ : Vec2 D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (rebase D y₁ m).level2 M = D.level2 M := by
  have e : hermitianDomain2 (rebase D y₁ m).L (rebase D y₁ m).y₀ = hermitianDomain2 D.L D.y₀ := rebase_domain D y₁ m
  simp only [Datum2.level2, IsAut2]
  rw [e]
  rfl

def RebaseAutomorphyFactor : Prop := ∀ (D : Datum2) (y₁ : Vec2 D.n ℝ) (m : y₁ ∈ D.X), ∃ j : Vec2 D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (IntGL D.n), Γ ≤ D.level2 3 → ∀ k, ∀ f ∈ modularFormSet D Γ k, (fun y => j y ^ k * f y) ∈ modularFormSet (rebase D y₁ m) Γ k

def EmbeddingFactorExponent : Prop := ∀ D D₁ (ι : SymplecticGrowth D D₁) N X, isIrreducibleDatum D → isIrreducibleDatum D₁ → AdmissibleExtension D D₁ ι N X → D₁.y₀ = reindexRat ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : IntGL D₁.n) (γ : IntGL D.n), β ∈ D₁.level2 3 → γ ∈ D.level2 3 → ι * queryKey γ.1 = queryKey β.1 * ι →
    ∀ y ∈ D.X, D₁.idx5 (β.1.map (Int.cast : ℤ → ℂ)) (reindexRat ι y) = D.idx5 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem embed_action_comm {D D₁ : Datum2} {ι : SymplecticGrowth D D₁} {γ : IntGL D.n} {β : IntGL D₁.n} (e : ι * queryKey γ.1 = queryKey β.1 * ι)
    (y : Vec2 D.n ℝ) : reindexRat ι (act2 γ y) = act2 β (reindexRat ι y) := by
  have e' : (ι * queryKey γ.1).map (Rat.castHom ℝ) = (queryKey β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have hOneLeZ2 : (queryKey γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [Transfer4.queryKey]
  have hCastEq15 : (queryKey β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [Transfer4.queryKey]
  rw [hOneLeZ2, hCastEq15, Rat.coe_castHom] at e'
  simp only [reindexRat, act2, Matrix.mulVec_mulVec, e']

theorem pullback_mem_modularForms (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) {D D₁ : Datum2} {ι : SymplecticGrowth D D₁} {N X : ℕ} (hB : AdmissibleExtension D D₁ ι N X)
    (hy : D₁.y₀ = reindexRat ι D.y₀) {e : ℕ}
    (hd : ∀ (β : IntGL D₁.n) (γ : IntGL D.n), β ∈ D₁.level2 3 → γ ∈ D.level2 3 → ι * queryKey γ.1 = queryKey β.1 * ι →
      ∀ y ∈ D.X, D₁.idx5 (β.1.map (Int.cast : ℤ → ℂ)) (reindexRat ι y) = D.idx5 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (IntGL D.n)) (hΓ : Γ ≤ D.level2 3) (Γ₁ : Subgroup (IntGL D₁.n)) (hFirstStage3 : Γ₁ ≤ D₁.level2 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * queryKey γ.1 = queryKey β.1 * ι) (k : ℕ) (g : Vec2 D₁.n ℝ → ℂ) (hg : g ∈ modularFormSet D₁ Γ₁ k) :
    (fun y => g (reindexRat ι y)) ∈ modularFormSet D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := complexify_mulVec_injective_of_rank ι hr
  refine ⟨polyGrowth_pullback h inj hX hy (co_basepoint_injOn hc coe D₁) hg.1, fun γ hγ y hyMem10 => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (reindexRat ι (act2 γ y)) = _ * g (reindexRat ι y)
  rw [embed_action_comm eβ, hg.2 β hβ _ (hX y hyMem10), hd β γ (hFirstStage3 hβ) (hΓ hγ) eβ y hyMem10, ← pow_mul]

theorem modular_pullback_of_inputs (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) (mv : RebaseAutomorphyFactor) (dt : EmbeddingFactorExponent) : ModularFormPullback := by
  intro D D₁ ι N X hNotZero hDOne2 hB
  have m : reindexRat ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (basepoint_mem_domain2 D)
  obtain ⟨j₁, hjOneMem, hj₁⟩ := mv D₁ _ m
  have hX' := rebase_domain D₁ _ m
  have hB' : AdmissibleExtension D (rebase D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have hModelValid : isIrreducibleDatum (rebase D₁ _ m) := by
    refine ⟨fun h0 => hNotZero.1 (embed_injective3 (complexify_mulVec_injective_of_rank ι hB.2.1) ?_), hDOne2.2⟩
    have : reindexRat ι (0 : Vec2 D.n ℝ) = 0 := by simp [reindexRat]
    rw [this]; exact h0
  obtain ⟨e, e0, en, hESpec⟩ := dt D (rebase D₁ _ m) ι N X hNotZero hModelValid hB' rfl
  refine ⟨e, fun y => j₁ (reindexRat ι y), e0, en, fun y hy => hjOneMem _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ hFirstStage3 hc' k f hf
  have hf' := hj₁ Γ₁ hFirstStage3 k f hf
  have hGammaLeCongruenceThree : Γ₁ ≤ (rebase D₁ _ m).level2 3 := by rw [rebase_congruenceSubgroup]; exact hFirstStage3
  exact pullback_mem_modularForms hc coe hB' rfl hESpec Γ hΓ Γ₁ hGammaLeCongruenceThree hc' k _ hf'

def blockSumMap {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem blockSumMap_apply {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : blockSumMap ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [blockSumMap]

theorem exists_bijective_blockSum {n n₁ : ℕ} (L : LieLattice2 n) (L₁ : LieLattice2 n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (scaleChain : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (blockSumMap ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (blockSumMap ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have hGreatestSpec : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := hGreatestSpec
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (blockSumMap ι ω)
  have hCommutantAux : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have hAdStable3 : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [blockSumMap_apply, blockSumMap_apply, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (hCommutantAux (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := scaleChain K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← hCommutantAux ω' hc' x y]; exact hAdStable3 x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have hSuccSpec : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hSumZero
    rw [blockSumMap_apply, Fin.sum_univ_castSucc] at hSumZero
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hSumZero
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = blockSumMap ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [blockSumMap_apply]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right hSumZero
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at hSumZero
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, blockSumMap_apply]; exact hSumZero)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ hSuccSpec) hSuccSpec

theorem blockMatrix_intertwine {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem blockSum_dim_eq {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (blockSumMap ι ω)) : e * n = n₁ := by
  have hFinrankEq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (blockSumMap ι ω) hb)
  rw [Module.finrank_pi_fintype] at hFinrankEq
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hFinrankEq
  exact hFinrankEq

theorem det_eq_pow_of_blockSum {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (blockSumMap ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let omegaIotaMatrix : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, omegaIotaMatrix *ᵥ w = blockSumMap ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [blockSumMap_apply, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, omegaIotaMatrix, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact blockSum_dim_eq ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := omegaIotaMatrix.submatrix id σ.symm
  have hQMulVecInjective : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = omegaIotaMatrix *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have hDetQUnit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hQMulVecInjective)
  let blockColumns : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let blockDiagA : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * blockColumns = blockColumns * blockDiagA := blockMatrix_intertwine W A₁ A hA
  have hReindexEqCastQ : blockColumns.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [blockColumns, W, Q, omegaIotaMatrix]
  have hReindexedIntertwines : A₁ * blockColumns.submatrix id σ.symm = blockColumns.submatrix id σ.symm * blockDiagA.submatrix σ.symm σ.symm := by
    calc A₁ * blockColumns.submatrix id σ.symm = (A₁ * blockColumns).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ blockColumns id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (blockColumns * blockDiagA).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul blockColumns blockDiagA id σ.symm σ.symm σ.symm.bijective
  have hSubmatrixDetNe : (blockColumns.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [hReindexEqCastQ, ← hd]
    exact (hDetQUnit.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det hReindexedIntertwines
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ hSubmatrixDetNe this

theorem commutant_map_complex {m : ℕ} (L : LieLattice2 m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : Vec2 m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ringHom5] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : Vec2 m ℚ) j)) = (Pi.single i 1 : Vec2 m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [ad_eq_sum_basis L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def CongruenceCommutesCommutant : Prop := ∀ D₁ : Datum2, isIrreducibleDatum D₁ → ∀ β ∈ D₁.level2 3, ∀ ω : SquareMatrix D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → queryKey β.1 * ω = ω * queryKey β.1

theorem embedding_factor_exponent (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) (eigenvalue_rigidity : CongruenceCommutesCommutant) : EmbeddingFactorExponent := by
  intro D D₁ ι N X hNotZero hDOne2 hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := complexify_mulVec_injective_of_rank ι hr
  have hinj := co_basepoint_injOn hc coe D₁
  have pos : ∀ E : Datum2, isIrreducibleDatum E → 0 < E.n := by
    intro E hECond
    by_contra h0
    apply hECond.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := exists_bijective_blockSum D.L D₁.L ι (pos D hNotZero) h hNotZero.2 sp
  have hcard := blockSum_dim_eq ι ω hb
  have n0 := pos D hNotZero
  have n1 := pos D₁ hDOne2
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y hyMem10
  have hBetaGammaIntertwine : β.1.map (Int.cast : ℤ → ℂ) * ratMatrixToComplex4 ι = ratMatrixToComplex4 ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * queryKey γ.1).map (Rat.castHom ℂ) = (queryKey β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have hOneLeZ2 : (queryKey γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [Transfer4.queryKey]
    have hCastEq15 : (queryKey β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [Transfer4.queryKey]
    rw [hOneLeZ2, hCastEq15] at e'
    exact e'.symm
  unfold Datum2.idx5
  rw [co_basepoint_embed h inj hX hy hinj hyMem10, hy]
  apply det_eq_pow_of_blockSum ι ω hb
  intro a
  set A₁ := D₁.bracket2 (reindexRat ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (ratMatrixToComplex4 ι *ᵥ D.co D.y₀ y) * D₁.bracket2 (reindexRat ι D.y₀) +
    (1 - D₁.bracket2 (reindexRat ι D.y₀))
  have hOmegaCommuteAd : ∀ W : Vec2 D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => commutant_map_complex D₁.L (ω a) (hω a) W
  have torsion_bound_of_projection_inputs : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.bracket2 w) := by
    intro w; unfold Datum2.bracket2 Datum2.complexAdjoint
    exact (((hOmegaCommuteAd _).smul_right I).add_right ((hOmegaCommuteAd _).pow_right 2)).smul_right _ |>.neg_right
  have hOmegaCommuteE : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold Datum2.e2
    exact ((Commute.one_right _).add_right (hOmegaCommuteAd W)).add_right (((hOmegaCommuteAd W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (eigenvalue_rigidity D₁ hDOne2 β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have hCastEq15 : (queryKey β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [Transfer4.queryKey]
    rw [hCastEq15] at e1
    exact e1.symm
  have hOmegaCommuteA : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((torsion_bound_of_projection_inputs _).mul_right cβ).mul_right (hOmegaCommuteE _)).mul_right (torsion_bound_of_projection_inputs _)).add_right ((Commute.one_right _).sub_right (torsion_bound_of_projection_inputs _))
  have hj := conjugated_block_intertwine h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) hBetaGammaIntertwine D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← hOmegaCommuteA.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end PureShimura2.GeometricPointStabilizers
