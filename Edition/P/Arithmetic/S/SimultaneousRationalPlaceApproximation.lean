/- Reading edition
Combines determinant, residue, box, and Jacobian estimates to obtain a common nonzero
rational multiplier and place-dependent rational corrections satisfying simultaneous local
bounds.
-/

import P.Arithmetic.R.RationalDenominatorPlaceBounds
import P.Arithmetic.L.LogJacobianAlgebraicSizeEstimates

noncomputable section

namespace ArithmeticCore.TangentBounds.LocalRowLiftBound

open StatementData Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor)
open Fintype (card)

theorem exists_rational_scale_and_local_corrections {G G' : ℕ → ℕ} (hS : BlockRowDetFormula) (hP : AbcCriteria.stages2.ProductFormulaProperties) (hL : Lift G G') (hBoxEstimates2 : Size2.BoxEstimates G)
    (hV : PlaceResidueProperties G) (hC : ChartLiftStatement G) (X : GaussianRayAgreement) (A : AbsoluteFrame X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.Admissible4 g (G' g) J) (hΦ : X.RepresentsWithOpposite g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      placeNorm w (t * X.row A.basisOfQDerivations f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : Good G := hL.1
  have hFrame : Sized2 g X.toDerivationFrame X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := hFrame.indep
  have hCard := hFrame.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hCard
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have hSizeFst := hBoxEstimates2.1
  have hSizeSnd := hBoxEstimates2.2.1
  have hSizeAux := hBoxEstimates2.2.2.2.2.2.2.2.1
  have hDEq : X.D = fun a => A.basisOfQDerivations (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, AlgOfSize2 (g + 2) X.y f := fun f hf => HeightBoundAssembly.alg_of_size_mono2 (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, AlgOfSize2 (g + 2) X.y (X.c (X.j i)) := fun i =>
    HeightBoundAssembly.alg_of_size_mono2 (Compatibility.TowerPlaceSumComparison.alg_of_size_parameter X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, AlgOfSize2 (g + 2) X.y (eventual_base_mem X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => AlgOfSize2 (g + 2) X.y (eventual_base_mem X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, updated_append_at_replaced]
        exact hΦs f hf
      · rw [updated_append_at_other h]
        exact hcs i
    · rw [updated_append_at_tail]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have hCardEq : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hgOneLe : g₁ ≤ G^[6] g := by
    rw [hg₁, hCardEq]
    exact jacobian_size_le_sixth_iterate hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.le_growth_iterate 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.growth_le_step hgOneLe
  have hGGLe : G (G g₁) ≤ G^[8] g := hG.growth_le_step h7
  have hgOneLt : g₁ < G g₁ := hG.lowerTail g₁
  have hGLt : G g₁ < G (G g₁) := hG.lowerTail (G g₁)
  have hInterval : X.Admissible4 (G g₁) (G (G g₁)) J :=
    HeightBoundAssembly.GaussianRayAgreement.locally_realizable_mono2 X hR (by omega) (hL.le hGGLe (by norm_num))
  have hVSpec := (hV X (G g₁) J).2 hInterval
  have hmem : ∀ x, AlgOfSize2 (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    hInterval.2.2.2 x (HeightBoundAssembly.alg_of_size_mono2 hx hGLt.le)
  have hAlgMono : ∀ x, AlgOfSize2 (G (G (G (g + 2)))) X.y x → AlgOfSize2 (G g₁) X.y x := fun x hx =>
    HeightBoundAssembly.alg_of_size_mono2 hx (by omega)
  have hGMono : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.lowerTail _).le
  have hDerivMem : ∀ r {x : X.K}, AlgOfSize2 (g + 2) X.y x → A.basisOfQDerivations r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (hAlgMono _ (HeightBoundAssembly.alg_of_size_mono2 (alg_of_size_log_derivative2 A hSizeFst hSizeAux hy hms r hx) hGMono))
  have hDivMem2 : ∀ a {x : X.K}, AlgOfSize2 (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact hDerivMem _ hx
  let B := {p : (Fin X.s → Φ) × Φ // logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => eventual_base_mem X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, AlgOfSize2 g₁ X.y (logJacobianDet (⇑A.basisOfQDerivations) (u p)) := fun p =>
    HeightBoundAssembly.alg_of_size_mono2 (alg_of_size_shift_derivation_determinant A hG hSizeFst hSizeAux hSizeSnd hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, hFew, hSpec, hContract, hz⟩ := hC g₁ X.toDerivationFrame (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (HeightBoundAssembly.GaussianRayAgreement.size_mono24 X hR.1 (by omega)) X.K A.fgTop (RingHom.id X.K) (X.m + X.s) A.basisOfQDerivations X.T rfl B u
    (by omega) (fun p i => HeightBoundAssembly.alg_of_size_mono2 (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, hzSpec⟩ := hz ℚ X.z fun f hf => hmem f (hFew.2 f hf)
  have hValNe : ∀ x, AlgOfSize2 (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (hVSpec x hx).1 h0
  have hcAlg : ∀ i, AlgOfSize2 (G g₁) X.y (X.c (X.j i)) := fun i => hAlgMono _ (HeightBoundAssembly.alg_of_size_mono2 (hcs i) h3g)
  have hcValNe : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => hValNe _ (hcAlg i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(HeightBoundAssembly.val_inv_properties X.z X.isLocal (hmem _ (hcAlg i)) (hcValNe i)).2]
    exact inv_ne_zero (hcValNe i)
  obtain ⟨invProd, hInvProd⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨denomProd, hDenomProd⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have hInvProdNe : invProd ≠ 0 := by
    rw [hInvProd]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have hDenomProdNe : denomProd ≠ 0 := by
    rw [hDenomProd]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, htEq⟩ : ∃ x : ℚ, x = X.z.val ψ * invProd * denomProd := ⟨_, rfl⟩
  have hOneLe : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.lowerTail g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast hOneLe
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have hRatioNonneg11 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have hHtLe : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have hHtSum : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => hHtLe c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hRatioNonneg11
  have hCardLe : S.card ≤ G g₁ := (Finset.card_le_card hContract).trans hFew.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((hVSpec a (hFew.2 a (hContract haS))).2.2 (hSpec a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCardLe)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hRatioNonneg11)))
  have hgLe : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.add_le_iterate 8 g)
  have hSizeLe : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have hUpSeven := hG.up h7 (show 7 ≤ 8 by norm_num)
    have hValProd := hG.val_prod_le_add hUpSeven hGGLe
    have hValProdNext := hG.val_prod_le_add hValProd (hG.up hgLe (show 8 ≤ 8 + 1 by norm_num))
    have hValCombine := hG.val_add_le (hG.up hUpSeven (show 8 ≤ 8 + 1 + 1 by norm_num)) hValProdNext
    have hValProdLast := hG.val_prod_le_add (hG.up hgLe (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) hValCombine
    exact hL.le hValProdLast (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast hSizeLe
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    mul_exp_le_exp_div (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [htEq]; exact mul_ne_zero (mul_ne_zero hψ hInvProdNe) hDenomProdNe, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨PolynomialImageBound, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => placeNorm w (X.z.val (logJacobianDet X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ PolynomialImageBound := ⟨_, rfl⟩
  have hIs : ∀ b, AlgOfSize2 (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (PolynomialImageBound b).2
  have hDetEq : X.z.val (logJacobianDet X.D I) = (verticalLogJacobianMatrix X I).det := val_vertical_logJacobian_eq_det fun a b => hDivMem2 a (hIs b)
  have hDetNe : X.z.val (logJacobianDet X.D X.T) ≠ 0 := by
    refine hValNe _ ?_ (vertical_logJacobian_T_ne_zero fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [hDEq]
    exact hAlgMono _ (alg_of_size_shift_derivation_determinant A hG hSizeFst hSizeAux hSizeSnd hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have hDetINe : X.z.val (logJacobianDet X.D I) ≠ 0 := by
    intro h0
    have h1 : placeNorm w (X.z.val (logJacobianDet X.D X.T)) ≤ placeNorm w (X.z.val (logJacobianDet X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < placeNorm w (X.z.val (logJacobianDet X.D X.T)) := by
      rw [← hP.1]
      exact (stageFactor w).pos hDetNe
    have h3 : placeNorm w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have hUnitDet : IsUnit (verticalLogJacobianMatrix X I).det := isUnit_iff_ne_zero.2 (by rw [← hDetEq]; exact hDetINe)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.basisOfQDerivations (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, hc0Def2⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (verticalLogJacobianMatrix X I)⁻¹) := ⟨_, rfl⟩
  have hVecMul : c₀ ᵥ* verticalLogJacobianMatrix X I = -rk := by
    rw [hc0Def2, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hUnitDet, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.basisOfQDerivations (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun hVecMul b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, verticalLogJacobianMatrix, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨rowCombo, hRowCombo⟩ : ∃ x : ℚ, x = X.row A.basisOfQDerivations f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have hScaledSum : t * X.row A.basisOfQDerivations f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * rowCombo := by
    rw [hRowCombo, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [hScaledSum, ← hP.1]
  have hEventualMem : ∀ i, AlgOfSize2 (g + 2) X.y (eventual_base_mem X k f I i) := by
    rw [hI]
    exact hfr f hf PolynomialImageBound
  have hDetFactor : X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f I)) = invProd * X.z.val (logJacobianDet X.D I) * rowCombo := by
    rw [val_logJacobian_eq_det A fun r i => hDerivMem r (hEventualMem i), det_updated_append_factorization A hS k f I c₀ hc₀, hDetEq, ← hRowCombo, ← hInvProd]
  have hpos : 0 < stageFactor w (X.z.val (logJacobianDet X.D I)) := (stageFactor w).pos hDetINe
  by_cases hB0 : logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f I) = 0
  · have h0 : rowCombo = 0 := by
      rw [hB0, HeightBoundAssembly.val_zero2] at hDetFactor
      rcases mul_eq_zero.1 hDetFactor.symm with h | h
      · exact absurd h (mul_ne_zero hInvProdNe hDetINe)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact bound_nonneg4 _ w
  have hBI : logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(PolynomialImageBound, ⟨f, hf⟩), hBI⟩
  obtain ⟨heightProd, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (placeNorm w (X.z.val a)) := ⟨_, rfl⟩
  have hProdGeOne : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (placeNorm w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ heightProd := by
    rw [hmw]
    exact hProdGeOne S
  have ha : ∀ a ∈ S, stageFactor w (X.z.val a) ≤ heightProd := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (placeNorm w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (hProdGeOne _))
  obtain ⟨e, he0, hinf, hnon⟩ := hzSpec (stageFactor w) heightProd hm1 ha p
  have hDetNeZero : X.z.val (logJacobianDet X.D (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound) ∘ e)) ≠ 0 := he0
  have hValBound : stageFactor w (X.z.val ψ * X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound)))) ≤
      G g₁ * heightProd * stageFactor w (X.z.val (logJacobianDet X.D (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound) ∘ e))) := hinf
  have hNonarchBound : IsNonarchimedean (stageFactor w) →
      stageFactor w (X.z.val ψ * X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound)))) ≤
        heightProd * stageFactor w (X.z.val (logJacobianDet X.D (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound) ∘ e))) := hnon
  rw [← hI] at hDetNeZero hValBound hNonarchBound
  have hcol : ∀ b, ∃ q : Φ, eventual_base_mem X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, eventual_base_mem X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨PolynomialImageBound b', by rw [updated_append_at_tail, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, updated_append_at_replaced k f I⟩
    · refine (hDetNeZero ?_).elim
      rw [vertical_logJacobian_eq_zero_of_base A (eventual_base_mem X k f I ∘ e) b i (by rw [Function.comp_apply, hi, updated_append_at_other hik]),
        HeightBoundAssembly.val_zero2]
  choose I' hI' using hcol
  have hcomp : eventual_base_mem X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : stageFactor w (X.z.val (logJacobianDet X.D (eventual_base_mem X k f I ∘ e))) ≤ stageFactor w (X.z.val (logJacobianDet X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have hScaledEq : t * rowCombo * X.z.val (logJacobianDet X.D I) =
      denomProd * (X.z.val ψ * X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f I))) := by
    rw [hDetFactor, htEq]
    ring
  have hA : stageFactor w (t * rowCombo) * stageFactor w (X.z.val (logJacobianDet X.D I)) =
      stageFactor w denomProd * stageFactor w (X.z.val ψ * X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f I))) := by
    rw [← map_mul, ← map_mul, hScaledEq]
  have hLowerProdBound : stageFactor w denomProd * heightProd ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [hDenomProd, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((stageFactor w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact den_mul_max_placeNorm_le_bound w (X.z.val a)
  have hm0 : 0 ≤ heightProd := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : stageFactor none (t * rowCombo) * stageFactor none (X.z.val (logJacobianDet X.D I)) ≤
        G g₁ * (stageFactor none denomProd * heightProd) * stageFactor none (X.z.val (logJacobianDet X.D I)) := by
      rw [hA]
      calc stageFactor none denomProd * stageFactor none (X.z.val ψ * X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f I)))
          ≤ stageFactor none denomProd * (G g₁ * heightProd * stageFactor none (X.z.val (logJacobianDet X.D I))) :=
            mul_le_mul_of_nonneg_left (hValBound.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((stageFactor none).nonneg _)
        _ = G g₁ * (stageFactor none denomProd * heightProd) * stageFactor none (X.z.val (logJacobianDet X.D I)) := by ring
    calc stageFactor none (t * rowCombo) ≤ G g₁ * (stageFactor none denomProd * heightProd) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left hLowerProdBound (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [prod_bound_eq_bound_sum]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : stageFactor (some q) (t * rowCombo) * stageFactor (some q) (X.z.val (logJacobianDet X.D I)) ≤
        stageFactor (some q) denomProd * heightProd * stageFactor (some q) (X.z.val (logJacobianDet X.D I)) := by
      rw [hA]
      calc stageFactor (some q) denomProd * stageFactor (some q) (X.z.val ψ * X.z.val (logJacobianDet (⇑A.basisOfQDerivations) (eventual_base_mem X k f I)))
          ≤ stageFactor (some q) denomProd * (heightProd * stageFactor (some q) (X.z.val (logJacobianDet X.D I))) :=
            mul_le_mul_of_nonneg_left ((hNonarchBound (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((stageFactor (some q)).nonneg _)
        _ = stageFactor (some q) denomProd * heightProd * stageFactor (some q) (X.z.val (logJacobianDet X.D I)) := by ring
    calc stageFactor (some q) (t * rowCombo) ≤ stageFactor (some q) denomProd * heightProd := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := hLowerProdBound
      _ = bound (J / (g + 1)) (some q) := by rw [prod_bound_eq_bound_sum]; rfl

end ArithmeticCore.TangentBounds.LocalRowLiftBound
