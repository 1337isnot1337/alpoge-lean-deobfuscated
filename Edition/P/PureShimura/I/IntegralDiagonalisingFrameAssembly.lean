/- Reading edition
Finds a positive integer D such that every integer vector becomes balanced against the
weights after scaling by D, then uses it to build an integral diagonalising frame.
-/

import P.PureShimura.N.NormalizerWeightPermutationIntegrality
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.B.BoundedDataInstancesForMatrices
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.V.ValuedFieldConjugationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : SquareMatrix n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
theorem exists_weight_balancing_denominator (σ : Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (D : ℕ) => 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, bM, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, (∀ i j, (M i j).natAbs ≤ n * (n * n)) ∧ ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', PureShimuraBounds2.QuantitativeReduction.weight_inner_sum_le_cube σ, fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  have := PureShimuraBounds2.QuantitativeReduction.matrix_bounded_of_entry_natAbs bM
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (eq_zero_of_sum_sq_heights_zero σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
variable (φ : IsUniformizer2 O v)
include φ
variable (γ : degreeFactor3 H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → approxClosure O v g j (a j))
include γ h c
omit φ γ h c
theorem integral_diagonalising_frame_exists : LatticeModel.IntegralDiagonalisingFrameExists := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.exists_good_ring_bound
  obtain ⟨D, hDPos, hD⟩ := exists_weight_balancing_denominator σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e hPrimeCondition hp F E hTransfer Λ ϱ B tor hTorusCondition => ?_⟩
  subst hPrimeCondition
  obtain ⟨-, -, -, -, hBaseSpec⟩ := hTransfer.base
  have pr := E.basics2.2.2.2.2.1
  have u := wittAdditionPullback E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : degreeFactor3 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have rightData := degreeFactor_extension E γ
  have mappedRightData := rightData.map F.subtype
  have δ := mappedRightData.d.toTaggedIndex
  have φ := isUniformizer_of_dvr E.basics2.2.1
  have hTwistedProductMem : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.EquivariantBasisChanges τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ weylRepresentativeSet e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := SecondAuxIndex.T_le_units a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact weylRepresentativeSet.mul (weylRepresentativeSet.tor b) (weylRepresentativeSet.mul (mappedRightData.d.mem_goodSet_of_mem_N (tor.2.2 τ i)) (weylRepresentativeSet.tor (torus_map_mem (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using exists_ne_zero_of_mul_eq_one (inv_mem_and_mul_inv_eq_one δ tor.1).2.1
  obtain ⟨t, t1, t2, hEntriesAlgebraic⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, torusElement_mem_torus fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [torusElement2, mul_diagonal, hk, unitPow_single]; exact mul_inv_cancel₀ (hr _)
    rw [torusElement2, mul_diagonal]
    exact mul_mem (al i j) (selectCoordinateBlock_mem (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, hProductSpec⟩ := inv_mem_and_mul_inv_eq_one δ (mul_mem tor.1 (SecondAuxIndex.T_le_G t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have hGammaProductMem := fun τ : Γ => hTwistedProductMem t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => exists_weight_perm δ (hGammaProductMem τ).1 (hGammaProductMem τ).2.choose_spec.1
  have hRootCondition := fun i j => hTransfer.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => weight_perm_unique (inv_mem_and_mul_inv_eq_one δ (hGammaProductMem _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (hEntriesAlgebraic i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := mem_torus_iff.1 (mappedRightData.d.tor (A := ⊤) (isHomogeneous_of_mem δ (hGammaProductMem τ).1) (inv_mem_and_mul_inv_eq_one δ (hGammaProductMem τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (mul_mul_cancel_left g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := partitionEntropy f (r (k i)) (k i)
        rwa [map_apply, torusElement2, mul_diagonal, t2, map_one, one_mul, hk, unitPow_single, eq_comm] at this)
      exact partitionEntropy (f.trans (by rw [torusElement_one, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hRootCondition
  obtain ⟨g, hg⟩ : ∃ g : SquareMatrix _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (hRootCondition i j).1⟩, rfl⟩
  have hMappedProductSpec := mem_of_map_mem rightData F.subtype (hg ▸ mul_mem tor.1 (SecondAuxIndex.T_le_G t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have hValuationZpow : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => exists_column_order_dvd φ (j := j) (D := D) (inv_mem_and_mul_inv_eq_one rightData.d.toTaggedIndex hMappedProductSpec).2.1 fun i z => by
    obtain ⟨x, f⟩ := (hRootCondition i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, hValuationZpow, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(hBaseSpec _).2 this.le, (hBaseSpec _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, hBZeroOfWeightZero, hWeightSumZero, hBSpec⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → approxClosure E.O E.v (g * e.H.scale2 x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [WeightedLieData.scale2, mul_diagonal, Units.val_one, mul_one]⟩
  have hProductMem := mul_mem hMappedProductSpec (SecondAuxIndex.T_le_G (torusElt_mem_torus2 x E.v))
  have hMappedFactorProductMem := mul_mem t1 (torus_map_mem F.subtype (fun _ _ => trivial) (torusElt_mem_torus2 (H := e.H) x E.v))
  have hMapProductEq : (g * e.H.scale2 x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.scale2 x E.v = g at hBSpec hProductMem hMapProductEq
  refine ⟨_, hMappedFactorProductMem, g, hProductMem, hMapProductEq, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := hTransfer.ext τ m
    obtain ⟨hFrame, hProductCondition, -⟩ := inv_mem_and_mul_inv_eq_one rightData.d.toTaggedIndex hProductMem
    have := (weylRepresentativeSet.N δ (hTwistedProductMem _ hMappedFactorProductMem τ' i)).2
    rw [← hMapProductEq, inv_eq_right_inv (map_mul_eq_one_of_mul_eq_one F.subtype hProductCondition), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem hFrame (G_map (τ : F →+* F) rightData.d.two (fun _ _ => trivial) hProductMem),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [twisted_normalizer_mem_integral φ (mem_ring E γ) hProductMem hBSpec hWeightSumZero (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (frobenius_map_v E) this,
      twisted_normalizer_mem_integral φ (mem_ring E γ) hProductMem hBSpec hWeightSumZero (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zeta_mem_units E) (hLt2 E) this]
  obtain ⟨y, -, f⟩ := mem_torus_iff.1 hMappedFactorProductMem
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * selectCoordinateBlock y (e.H.wt j) := fun i j => (partitionEntropy (hMapProductEq.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (hBaseSpec _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, selectCoordinateBlock_zero, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hTorusCondition i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.basics2.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have hValuationPos : ∀ w, 0 < e.v.ν (selectCoordinateBlock y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨logValuation, hl⟩ : ∃ logValuation : (Fin e.l → ℤ) →+ ℝ, ∀ w, logValuation w = Real.log (e.v.ν (selectCoordinateBlock y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (selectCoordinateBlock y w).1)) fun a b => by
    beta_reduce
    rw [selectCoordinateBlock_add, Units.val_mul, map_mul, Real.log_mul (hValuationPos a).ne' (hValuationPos b).ne'], fun _ => rfl⟩
  have hFactorPos := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.basics2.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + logValuation (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (hBSpec j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (selectCoordinateBlock y (e.H.wt j)).1 by
      rw [← hValuationZpow (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((hBaseSpec _).1 m)).trans (mul_le_mul_of_nonneg_right (hTorusCondition i j) (hValuationPos _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (hValuationPos _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := hPythag (β := B * ε) hFactorPos (by positivity) logValuation hWeightSumZero (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [hBZeroOfWeightZero i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := of_equiv2 σ i
      have a1 := lo i' (wt_ne_zero_of_add_eq_zero q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast opposite_coeff_add_nonpos φ (mem_ring E γ) hProductMem hBSpec z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 hFactorPos.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((hBSpec j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.basics2.2.2.2.1, mul_comm] at this
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
