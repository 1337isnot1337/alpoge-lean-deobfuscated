/- Reading edition
Defines ring elements given by monomials of bounded total degree in model coordinates,
shows closure under products and powers, and feeds these into a uniform similitude
valuation squaring statement.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria
import P.PureShimura.M.ModelProjectionAndGaloisLift

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart)
variable {Fs : ℕ → ℕ} {depth4 : Scheme2} {T : AuxiliaryBounds} {m : T.termModel} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def IsBoundedMonomial3 (m : T.termModel) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : AlgNumbers))
theorem baseFamily_coord (i : m.κ) : IsBoundedMonomial3 m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem minor_one : IsBoundedMonomial3 m 0 1 := ⟨0, by simp, by simp⟩
theorem IsBoundedMonomial3.mul : IsBoundedMonomial3 m j f → IsBoundedMonomial3 m l f' → IsBoundedMonomial3 m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem IsBoundedMonomial3.pow (h : IsBoundedMonomial3 m j f) (n : ℕ) : IsBoundedMonomial3 m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact minor_one
  | succ n i => rw [pow_succ]; exact i.mul h
theorem baseFamily_segmentProfile {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : IsBoundedMonomial3 m r (segmentProfile e A i) := by
  have : IsBoundedMonomial3 m A.card (∏ l ∈ A, m.z (one2 e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact minor_one
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (baseFamily_coord _)
  have := this.mul ((baseFamily_coord (one2 e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem monomial_small_coeff {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    PureShimuraBounds2.productCoeff R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [PureShimuraBounds2.M.int_of_abs_le_one b u, PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b)]
theorem IsBoundedMonomial3.toFamily2 (h : IsBoundedMonomial3 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : PureShimuraBounds2.M.SubFamily m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, monomial_small_coeff b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem IsBoundedMonomial3.sf (h : IsBoundedMonomial3 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : PureShimuraBounds2.M.IsBoundedIntegral m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.toFamily2 l b (-1) (by simp) (by simp)
  · exact minor_one.toFamily2 R.zero_le b 1 (by simp) (by simp)
  · exact h.toFamily2 l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem similitude_squaring_of_inputs (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound Fs) (pow_bound_le_counting_bound : BoundedPolynomialForIntegrality) (monoElt : ModelProjectionProperties) (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel Fs depth4) (dep : PureShimuraBounds2.ValuationMatrixBounds.PowerGrowthBound Fs depth4) (fin : PureShimuraBounds2.Z.ThetaTorsionAndClosedSubgroupBounds Fs)
    (hEqOn : PureShimuraBounds2.M.DomainModelTransitionAndLift Fs depth4) (exists_bounded_algebraic_lift : PureShimuraBounds2.M.ModelTransitionBounds Fs) (hTransport12 : PureShimuraBounds2.M.BoundedPolynomialForIntegrality Fs) : PureShimuraBounds2.M.SimilitudeValuationSquaring (PureShimuraBounds2.hxPolar Fs) depth4 := by
  intro D C weightedSections hSections s0
  have ch := inducedMap.selectCoordinateBlock s0.1
  obtain ⟨T, o, m, z⟩ := hDim10.slotDegree hSections s0 PureShimuraBounds2.M.logT_three2
  have is := z.is
  have m0 := z.hasBoundedModelData.1
  obtain ⟨hScaledN, hTagCapacity, hFirstIndexCard, hConstructionCost, -⟩ := monoElt T D D o 1 C m (hkBound5 D) is
  obtain ⟨a, e, v, -⟩ := is.hVertical
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (point2 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : PureShimuraBounds2.ValuationMatrixBounds.ThetaNormPowerComparison weightedSections (Fs weightedSections) C := by rw [hSections]; exact dep D weightedSections _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.HasBoundedDenominator D q α ∧
      c * H.thetaMonomialSum D (C.θ 3) (C.𝒯 3) y ≤ H.thetaMonomialSum D (C.θ 3) (C.𝒯 3) (H.modularAction D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs weightedSections := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, hFamily, -, f1, sq, f2⟩ := fin D (Fs weightedSections) _ z.sd le_rfl q ql q0
  choose d hk using fun i => exists_denomIso_of_equivariant (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => hFirstIndexCard _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => exists_linear_bound_by_max_coord m (homogeneous_rho (g := g t.1) (m.hOneLeZ2 t.2))
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ hBaseMemX)
  obtain ⟨A₀, a0, -⟩ := B.model.ratIndicator _ hBaseMemX
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => pow_bound_le_counting_bound T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (segmentProfile e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using degree_mul4 (segmentProfile_homogeneous e t.1 t.2) (extended_degree_pow (m.hOneLeZ2 (one2 e t.2 t.2)) (C.r 3)))
    (fun i => extended_degree_pow (homogeneous_rho (segmentProfile_homogeneous _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (hTagCapacity x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := exists_dominant_index nnnormHom (B.model.ne _ (hTagCapacity x).1)
      obtain ⟨j', n', u'⟩ := exists_dominant_index nnnormHom (B.model.ne _ (hTagCapacity (g i • x)).1)
      obtain ⟨A, k', hMaxImage⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (point2 o 1 (g i • x)) l / C.θ 3 (point2 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [theta_sum_eq_normalized _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (theta_sum_eq_normalized _ ((B.sep _ (hTagCapacity (g i • x)).1 _ (k.1.2.2.2 _ (hTagCapacity x).1)).2
        ⟨δ, dl, (rational_action_mul _ _ _).trans (by rw [hConstructionCost _ _ x (hg i)]; exact mulVec_castInt_eq _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ hMaxImage) 2))
      have hBoundC := (c2 (i, one2 e j j) (g i • x) _ (valuation_bounds (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have hEvBound : ‖T.ev x (segmentProfile e t.1 t.2)‖ ≤ ‖T.ev x (m.z (one2 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (point2 o 1 x) k / C.θ 3 (point2 o 1 x) j‖ := by
        exact_mod_cast (valuation_bounds (v x) n nnnormHom u).2 t.1 t.2
      have hEvLe : ‖_‖ ≤ ‖T.ev x (m.z (one2 e j j))‖ := (valuation_bounds (v x) n nnnormHom u).1 (one2 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.ev_smul_action] at hBoundC
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, ev_rho, inv_inv, weights_eq_of_agree (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (hEvBound.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hBoundC _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (hEvLe.trans hBoundC) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have hGroupMem := fun i => (exists_bounded_algebraic_lift T m (Fs (Fs (Fs weightedSections))) m0.up).1 m (g i) m0.up
    ((hEqOn (Fs (Fs weightedSections)) T D D o 1 3 m z.inner_frame_apply_eq_matrix_sum.up).1 D 1 3 m (g i) _ z.inner_frame_apply_eq_matrix_sum.up (sq i) (hg i).symm)
  have hFProp := f1.1
  have r1 : C.r 3 ≤ Fs weightedSections := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (inducedMap.pow (Fs weightedSections) (a := 2) (c := C.r 3))
  have hMulBound := inducedMap.mul (Fs weightedSections) (a := C.r 3) (c := 2)
  have hMulChain := inducedMap.mul (Fs (Fs (Fs weightedSections))) (a := n + 1) (by omega) (inducedMap.mul (Fs (Fs weightedSections)) r2 (c := C.r 3))
  have hSelf := inducedMap.branchSelector (Fs (Fs (Fs weightedSections))) (a := (Fs (Fs (Fs weightedSections))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => hTransport12 T m (Fs (Fs (Fs (Fs weightedSections)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (segmentProfile e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hMulChain)
    (((baseFamily_segmentProfile e t.1 t.2).mul ((baseFamily_coord (one2 e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (hGroupMem i.1).2.1 _ (((baseFamily_segmentProfile e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs weightedSections))).factorial, by omega, Nat.factorial_pos _, PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (PureShimuraBounds2.M.large_primes_forall_index key) (PureShimuraBounds2.M.large_primes_forall_index fun i => (hGroupMem i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, hOneLeZ2⟩ : ∃ x, point2 o 1 x = y ∧ T.ev x (m.z (one2 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := hScaledN y hy
    exact ⟨(Units.mk0 _ (ev_base_coord_ne_zero (v x) n))⁻¹ • x, pointToModel_units_smul _ _, by simp [ev_smul_z, ev_base_coord_ne_zero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := exists_dominant_index V.valuation.toMonoidWithZeroHom (B.model.ne _ (hTagCapacity (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (point2 o 1 (g i • x)) l / C.θ 3 (point2 o 1 (g i • x)) j', PureShimuraBounds2.M.projHeight_factorial inducedMap (PureShimuraBounds2.M.isBoundedDatum_mono2 s0) (sq i) (hk i), ?_⟩
  rw [← hConstructionCost _ _ x (hg i), ← (hTagCapacity _).2.2.2, ← (hTagCapacity _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.stabilizer_proj_eq_of_cond_indep _ _ _ ▸ t)⟩⟩
  have hValLe := (V.valuation_le_one_iff _).2 (ev_mem (fun i => by rw [ev_coord_eq_base_mul_prod (v x) n, hOneLeZ2, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (one2 e j' j')))).1 (by rw [rho_rho_inv]; exact m.A_top_le_B bot_le (m.z_mem2 V _))))
  rw [ev_rho, inv_inv] at hValLe
  rw [map_mul, map_pow, weights_eq_of_agree (v x) n, hOneLeZ2, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, ev_rho, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((valuation_bounds (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' hValLe _))) 2)
end PureShimura2.isBoundedMeasurable2
