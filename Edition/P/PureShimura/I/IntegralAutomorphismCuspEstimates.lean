/- Reading edition
Proves closure properties of admissible real automorphisms and constructs an integral
lattice matrix and complex frame controlling the point map along cusp directions with norm
identities.
-/

import P.PureShimura.A.AdjointCubeProjectionsAndTensorPairing
import P.PureShimura.E.EntrywiseMatrixBoundsAndCounting
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G
open Matrix Complex Filter Topology Metric
open PureShimura2.L NormedSpace
theorem hasFamilySizeWithAdvice.mul {D : Datum2} {g g' : SquareMatrix D.n ℝ} (h : hasFamilySizeWithAdvice D g) (h' : hasFamilySizeWithAdvice D g') : hasFamilySizeWithAdvice D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, harm.mul h.1.2 h'.1.2⟩, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem hasFamilySizeWithAdvice.c {D : Datum2} {g : SquareMatrix D.n ℝ} (h : hasFamilySizeWithAdvice D g) : N.isAutomorphismMatrix D (g.map ofRealHom) :=
  ⟨(ofRealHom.map_det g) ▸ h.1.1.map ofRealHom, preservesLie_complexify h.1.2⟩
theorem map_ofReal_mul_eq_one {n : ℕ} {g g' : SquareMatrix n ℝ} (e : g * g' = 1) : g.map ofRealHom * g'.map ofRealHom = 1 := by
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
theorem hom_mul_blockProjection_ad {n : ℕ} {L : LieLattice2 n} {G : SquareMatrix n ℂ} (h : harm L G) (s : ℂ) (v : Vec2 n ℂ) :
    G * blockProjectionMatrix s (ad L ℂ v) = blockProjectionMatrix s (ad L ℂ (G *ᵥ v)) * G := by
  simp only [blockProjectionMatrix, sq, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc, h v]
  rw [mul_assoc _ G, h v, mul_assoc]
theorem hasFamilySizeWithAdvice.norm2 (cone : ProjectiveThetaImageInvariance) {D : Datum2} {p : SquareMatrix D.n ℝ} (h : hasFamilySizeWithAdvice D p) : blockMinGram D (p *ᵥ D.y₀) * ‖D.idx5 (p.map ofRealHom) D.y₀‖ ^ 2 =
    blockMinGram D D.y₀ ∧ ∀ g, D.idx5 (g * p.map ofRealHom) D.y₀ = D.idx5 g (p *ᵥ D.y₀) * D.idx5 (p.map ofRealHom) D.y₀ := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨-, h1, h2⟩ := (cone D).1 _ (hasFamilySizeWithAdvice.c h) _ ho _ (((cone D).2.1 p h).2 _ ho)
  rw [show (p.map ofRealHom).map star = p.map ofRealHom from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (hasFamilySizeWithAdvice.c h).1] at h2
  exact ⟨h2, h1⟩

theorem change_support_weight_bound (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) (aut : N.domainAutomorphismProperties) (cone : ProjectiveThetaImageInvariance) (D : Datum2) (b : D.NilpotentConeData) (x h : Vec2 D.n ℝ)
    (hP : CuspDirectionData b x h) : ∃ (g : SquareMatrix D.n ℂ) (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (g₁ : SquareMatrix D.n ℝ), d ≠ 0 ∧
      Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ (∀ z, D.bracket2 D.y₀ * g * D.e2 (b.coordVal z) = D.bracket2 D.y₀ * g) ∧
      (∀ γ γ' : IntGL D.n, W * rho2 (Fin N) γ.1 = W * rho2 (Fin N) γ'.1 → D.idx5 (g * domainActionMatrix D γ) = D.idx5 (g * domainActionMatrix D γ')) ∧
      ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ → ∃ (σ : ℝ) (p k q : SquareMatrix D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ hasFamilySizeWithAdvice D p ∧
        hasFamilySizeWithAdvice D k ∧ hasFamilySizeWithAdvice D q ∧ k *ᵥ D.y₀ = D.y₀ ∧ q *ᵥ D.y₀ = y ∧ R.det ^ 2 = 1 ∧
        (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * rho2 (Fin N) (g₁ * p * q⁻¹)) ∧
        (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℂ) =
          (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * rho2 (Fin N) (g₁ * k * q⁻¹)).map ofRealHom) ∧
        ‖D.idx5 (g * domainActionMatrix D γ) y‖ ^ 2 * blockMinGram D (p *ᵥ D.y₀) = σ ^ 2 * blockMinGram D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : IsSplitGadget D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, involution_mul_ad hx.1, neg_mulVec], hP.degree_blockSum_ge, hP.binaryValuation⟩
  have hX := (coe D x hP.mem.1).1
  have hExpRepr : ∀ x ∈ periodPoints2 D.L, ∀ y ∈ hermitianDomain2 D.L x, ∃ Y, twistMatrix D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, hG0Mem, r1, hG0MulG1, e0⟩ : ∃ g₀ g₁, hasFamilySizeWithAdvice D g₀ ∧ hasFamilySizeWithAdvice D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := hExpRepr x hx _ (hX ▸ ho)
    exact ⟨_, _, exp_ad_preserves_domain D Y, exp_ad_preserves_domain D (-Y), by rw [ad_neg, exp_mul_exp_neg], h1.symm⟩
  have hG1MulG0 := mul_eq_one_comm.1 hG0MulG1
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, hG1MulG0, one_mulVec]
  obtain ⟨η, hEtaMem, n1, hEtaSpec, hEtaEq⟩ := exists_uniform_bound8 aut D t
  have hMulEqOne := e2_neg_mul_self D hEtaMem
  have ee' := mul_eq_one_comm.1 hMulEqOne
  have hp : harm D.L (D.e2 η) := ((aut D).1 η hEtaMem).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ permutationTags x := ⟨_, rfl⟩
  rw [← hT] at hEtaEq
  have hAdCube : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.ad_mulVec_eq_conj hMulEqOne, ← neg_mul, ← mul_neg, ← ad_complex_cube hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.bracket2 D.y₀ * D.bracket2 D.y₀ = D.bracket2 D.y₀ := mul_eq_self_of_eigen I_sq (projection_eigen_mul (ad_complex_cube D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, hRepr⟩ := exists_idempotent_factorization _ hE
  obtain ⟨G, hG⟩ : ∃ G : SquareMatrix D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have hProdEqOne : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), map_ofReal_mul_eq_one hG1MulG0, one_mul, hMulEqOne]
  have hConj : G * blockProjectionMatrix I (ad D.L ℂ T) = D.bracket2 D.y₀ * G := by
    rw [hG, hom_mul_blockProjection_ad ((preservesLie_complexify hG0Mem.1.2).mul (hp.inv2 hMulEqOne)), ← mulVec_mulVec, hT, mulVec_mulVec (permutationTags x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ permutationTags x = _ from (complexify_mulVec2 _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = blockProjectionMatrix I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← hConj, ← mul_assoc, hProdEqOne, one_mul]
  have a2 : A * G * blockProjectionMatrix I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, hConj, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have hEvalFormula : ∀ m y, D.idx5 (G * m) y = (minorDet2 (A * G) ᵥ* rho2 (Fin N) m ᵥ* rho2 (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [minors_vecMul_tensorPow, minors_vecMul_tensorPow, Datum2.idx5, mul_assoc (D.bracket2 _), hRepr]
    simp only [minorDet2, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = countable_algebraicClosure_rat (matrixCentralizer (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = permutationTags (countable_algebraicClosure_rat (matrixCentralizer (b.N j))) ∧ countable_algebraicClosure_rat (matrixCentralizer (b.N j)) ∈ LaurentPoly D.L h 1 := fun j =>
    ⟨funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer], funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer],
      mem_eigenspace_iff3.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← ad_bracket_eq_commutator, hu, ad_smul]
  obtain ⟨d, W, hWNeZero, hWAnnihil, hWs⟩ := exists_integral_left_kernel_basis fun e : Fin b.m × Fin D.n => killingTensorPairing D.L (Fin N) ℤ (b.N e.1) (Pi.single e.2 1)
  have hWMulZero : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * killingTensorPairing D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => kills_all_of_kills_basis fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (hWNeZero (j, i))
      simp only [Matrix.map_mul, map_killingTensorPairing, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (minorDet2 (A * G)) fun e => by
    have h1 := hEtaEq _ (hN e.1).2.2
    rw [map_killingTensorPairing, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ Pi.single e.2 1 = z
    generalize permutationTags _ = u at h1 ⊢
    have h2 := projection_commutator_invariant hAdCube (hU u h1) (scaled_pair_bound_of_family_equation hAdCube z) (scaled_pair_bound_of_coordinate_change hAdCube z)
    rw [← ad_bracket_eq_commutator] at h2
    have h3 := minors_vecMul_derivation (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [killingTensorPairing, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      trace_projection_ad_killing hx h1, zero_smul]
  set wC := W.map (Int.castRingHom ℂ) with hValid3
  set wR := W.map (Int.castRingHom ℝ) with hWr
  have hMapCastComm : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : SquareMatrix D.n ℂ, harm D.L p → p * p' = 1 → (∀ u ∈ LaurentPoly D.L h 1, ∃ s : ℂ, p *ᵥ permutationTags u = s • permutationTags u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, wC * rho2 (Fin N) p = R * wC := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((wC * rho2 (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : wC * rho2 (Fin N) p * (killingTensorPairing D.L (Fin N) ℤ (b.N e.1) (Pi.single e.2 1)).map (Int.castRingHom ℂ) = 0) k
      rw [map_killingTensorPairing, Matrix.mul_assoc, tensor_pairing_equivariant h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, hWMulZero, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have hDetSqOne2 : ∀ (p : SquareMatrix D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → wC * rho2 (Fin N) p = R * wC → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * wC = (1 : Matrix (Fin d) (Fin d) ℂ) * wC := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← tensorPow_mul2, h1, rho_one, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => hWAnnihil (congrFun h3 k), det_one]
  have hScaleExp : ∀ v ∈ traceOrthogonalCenter D.L h, ∃ σ : ℝ, 0 < σ ∧ wR * rho2 (Fin N) (exp (ad D.L ℝ v)) = σ • wR := fun v hvMem => by
    suffices h1 : ∃ c : ℝ, wR * tensorDerivation (Fin N) (ad D.L ℝ v) = c • wR from
      h1.elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => vecMul_tensorPow_exp_of_eigen (congrFun h1 k)⟩
    induction hvMem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      have h1 : wR * killingTensorPairing D.L (Fin N) ℝ u z = 0 := by
        obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
          ((hP.top u).1 ((mem_eigenspace_iff3.1 hu).trans (one_smul _ _)))
        rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, hWMulZero, smul_zero]
      rw [killingTensorPairing, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at h1
      exact ⟨-2⁻¹ * (u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z), by linear_combination (norm := module) (2⁻¹ : ℝ) • h1⟩
    | zero => exact ⟨0, by rw [ad_zero, map_zero, Matrix.mul_zero, zero_smul]⟩
    | add u v _ _ h1 h2 =>
      obtain ⟨⟨c, h1⟩, c', h2⟩ := And.intro h1 h2
      exact ⟨c + c', by rw [ad_add, map_add, Matrix.mul_add, h1, h2, add_smul]⟩
    | smul s u _ h1 =>
      obtain ⟨c, h1⟩ := h1
      exact ⟨s * c, by rw [ad_smul, map_smul, Matrix.mul_smul, h1, smul_smul]⟩
  obtain ⟨repMatrix, hRepSpec⟩ := rep _ _ (isAut_involution hAdCube) (involution_mul_self hAdCube) fun u hu => ⟨-1, by
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hEtaEq u hu, mulVec_smul, hEtaEq u hu]
    linear_combination (norm := module) (2 * I_sq) • permutationTags u⟩
  refine ⟨G, N, d, W, g₁, ?_, hWAnnihil, fun z => ?_, fun γ γ' e => funext fun y => ?_, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (minors_vecMul_tensorPow (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 hProdEqOne, Matrix.one_mul, hAB] at this
    simp [minorDet2, vecMul, dotProduct] at this
  · have h1 := (shift_mul_projection_zero hAdCube (by rw [neg_sq, I_sq]) (hU (b.coordVal z) (by
      rw [Datum2.NilpotentConeData.coordVal, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, hEtaEq _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← hConj, mul_assoc, Datum2.e2, mul_add (blockProjectionMatrix _ _), mul_add (blockProjectionMatrix _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (blockProjectionMatrix _ _), h1]
    simp
  · have := congrArg (·.map (Int.castRingHom ℂ)) e
    simp only [Matrix.map_mul, map_rho2] at this
    rw [hEvalFormula, hEvalFormula, hτ, vecMul_vecMul τ, vecMul_vecMul τ wC]
    exact congrArg (fun M => (τ ᵥ* M ᵥ* _) id) this
  obtain ⟨q, hqMem, hq⟩ : ∃ q, hasFamilySizeWithAdvice D q ∧ q *ᵥ D.y₀ = y := (hExpRepr _ D.mem y hy).elim fun Y h1 => ⟨_, exp_ad_preserves_domain D Y, h1.2.symm⟩
  have hGammaMem : hasFamilySizeWithAdvice D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, hv2Mem, v3, hv3Mem, Y, hYSpec, y2, hy2Spec, hRelation, hFinal28⟩ := t.exists_decomp4 (hExpRepr x hx) (hX ▸ hGammaMem.2 y hy)
  obtain ⟨z, σ, hzMem, hσ, hz, hFinal28⟩ : ∃ z, ∃ σ : ℝ, hasFamilySizeWithAdvice D z ∧ 0 < σ ∧ wR * rho2 (Fin N) z = σ • wR ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, sigmaThree, hSigmaThreePos, h3⟩ := And.intro (hScaleExp _ m1) (And.intro (hScaleExp _ hv2Mem) (hScaleExp _ hv3Mem))
    exact ⟨_, s1 * s2 * sigmaThree, hasFamilySizeWithAdvice.mul (hasFamilySizeWithAdvice.mul (exp_ad_preserves_domain D v1) (exp_ad_preserves_domain D v2)) (exp_ad_preserves_domain D v3), by positivity, by
      simp only [tensorPow_mul2, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], hFinal28⟩
  have re : hasFamilySizeWithAdvice D (exp (ad D.L ℝ Y)) := exp_ad_preserves_domain D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ permutationTags u = permutationTags u := fun u hu =>
    (complexify_mulVec2 _ _).symm.trans (by rw [exp_mulVec_of_sq_nilpotent (by rw [hu, mulVec_zero]), hu, add_zero])
  have hYAux := involution_conj_exp_neg_ad hx hYSpec
  have hExpAdY := exp_mul_exp_neg (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at hYAux hExpAdY
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := preservesLie_complexify re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [hEtaSpec, mulVec_add, mulVec_smul, fx _ hy2Spec, fx _ hRelation]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (preservesLie_complexify re.1.2) (map_ofReal_mul_eq_one hExpAdY) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have hDetSqOne : R.det ^ 2 = 1 := by
    have h1 := hDetSqOne2 (twistMatrix D.L T * e.map ofRealHom) (repMatrix * R) (by
      have h2 : twistMatrix D.L (permutationTags x) = (twistMatrix D.L x).map ofRealHom := by
        rw [twistMatrix, twistMatrix, ad_complexify, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : twistMatrix D.L x * e * (twistMatrix D.L x * e) = 1 := by
        nth_rw 1 [← hYAux]
        simp only [← mul_assoc, involution_mul_self hx.1, one_mul]
        rw [mul_assoc e', involution_mul_self hx.1, mul_one, mul_eq_one_comm.1 hExpAdY]
      rw [hT, hp.twistMatrix hMulEqOne, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), map_ofReal_mul_eq_one h3, one_mul, hMulEqOne])
      (by rw [tensorPow_mul2, ← Matrix.mul_assoc, hRepSpec, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, hDetSqOne2 _ _ (involution_mul_self hAdCube) hRepSpec, one_mul] at h1
  have hProdMem := hasFamilySizeWithAdvice.mul hzMem re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, hasFamilySizeWithAdvice D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, hasFamilySizeWithAdvice.mul hG0Mem (hasFamilySizeWithAdvice.mul ((cone D).2.1 _ hProdMem).1 (hasFamilySizeWithAdvice.mul hGammaMem hqMem)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, hFinal28, mulVec_mulVec x, nonsing_inv_mul _ hProdMem.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, hG1MulG0, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ hProdMem.1.1]⟩
  have hProdMem2 := hasFamilySizeWithAdvice.mul hG0Mem (hasFamilySizeWithAdvice.mul re (hasFamilySizeWithAdvice.mul r1 rk))
  have h1 : (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (wR * rho2 (Fin N) e * rho2 (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, map_rho2, ← mul_nonsing_inv_cancel_right q (γ.1.map _) hqMem.1.1, eγ, mul_assoc, mul_assoc e, tensorPow_mul2,
      tensorPow_mul2, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc wR]
  have hSmulMapComm : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  refine ⟨σ, _, k, q, R, hσ, hProdMem2, rk, hqMem, hk, hq, hDetSqOne, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, hG1MulG0, one_mul, mul_assoc e, tensorPow_mul2 e, Matrix.mul_assoc]
  · rw [← hMapCastComm, h1, hSmulMapComm, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hMapCastComm, map_rho2 _ e, hR, Matrix.mul_assoc R]
  have h2 : D.idx5 (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.idx5 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, map_rho2, hSmulMapComm, hWr, hMapCastComm] at h3
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [Datum2.co, Datum2.pm, Datum2.complexAdjoint, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, smul_zero,
        sub_zero, Datum2.e2, ad_zero, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.bracket2 D.y₀ = D.bracket2 x * (g₁ * k).map ofRealHom := by
      have := hom_mul_blockProjection_ad (preservesLie_complexify (hasFamilySizeWithAdvice.mul r1 rk).1.2) I (permutationTags D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ permutationTags D.y₀ = _ from (complexify_mulVec2 _ _).symm, ← mulVec_mulVec, hk, e1] at this
    rw [hEvalFormula, tensorPow_mul2, ← vecMul_vecMul, hτ, vecMul_vecMul τ, h3, vecMul_smul, smul_vecMul, smul_vecMul, ← hτ,
      Pi.smul_apply, ← hEvalFormula, smul_eq_mul]
    unfold Datum2.idx5
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  obtain ⟨h3, h4⟩ := hasFamilySizeWithAdvice.norm2 cone hqMem
  have h5 := (hasFamilySizeWithAdvice.norm2 cone hProdMem2).1
  have hNormEq := congrArg norm (h4 (G * domainActionMatrix D γ))
  rw [hq] at h3 hNormEq
  rw [mul_assoc, show domainActionMatrix D γ = _ from (hMapCastComm γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, hMapCastComm] at hNormEq
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.idx5 (G * domainActionMatrix D γ) y‖ * _ at hNormEq
  generalize ‖D.idx5 (G * domainActionMatrix D γ) y‖ = j at *
  generalize ‖D.idx5 (q.map ofRealHom) D.y₀‖ = det_ne_zero_of_equivariant at *
  generalize ‖D.idx5 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize blockMinGram D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * blockMinGram D y * h5 - gp * blockMinGram D y * (σ * jp + j * det_ne_zero_of_equivariant) * hNormEq

end PureShimura2.EntrywiseAnalyticAt.G
