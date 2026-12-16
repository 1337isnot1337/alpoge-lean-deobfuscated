/- Reading edition
Constructs coordinates containing the standard projective frame and combines finite
descent data with a point of diverging height to obtain normalized reduction data.
-/

import P.AdditionalResults.L.LinearConjugacyOfReductionData
set_option autoImplicit false

namespace DerivationHeights.ProjPolynomial
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground
noncomputable section
variable {σ : InfiniteDepthScaling}

theorem variable_not_mem_ideal {D : DenseDynamicalData σ} (c : D.IsLinearlyNormal2) (j) : X j ∉ D.I := fun h => X_ne_zero j (c.1 _ h (isHomogeneous_X _ j))
theorem exists_normalized_point_eval_ne_zero {D : DenseDynamicalData σ} (c : D.IsLinearlyNormal2) (j) {G : FinSuccPolynomial D.M σ.Q} {e : ℕ} (g : G.IsHomogeneous e) (n : G ∉ D.I) :
    ∃ x ∈ D.P, x j = 1 ∧ eval x G ≠ 0 := by
  obtain ⟨x, hx, z⟩ := D.dense _ _ (g.mul (isHomogeneous_X _ j)) fun m => (D.prime.mem_or_mem m).elim n (variable_not_mem_ideal c j)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  exact ⟨_, (normalize_coord_mem_points _ hx z.2).1, (normalize_coord_mem_points _ hx z.2).2, (aeval_smul_of_homogeneous2 g _ x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.2)) z.1)⟩
theorem exists_partial_standard_frame (D : DenseDynamicalData σ) (c : D.IsLinearlyNormal2) (n : ℕ) :
    ∃ D' : DenseDynamicalData σ, D'.IsLinearlyNormal2 ∧ D'.M = D.M ∧ ∀ j : Fin (D'.M + 1), j.1 < n → Pi.single j 1 ∈ D'.P := by
  induction n with
  | zero => exact ⟨D, c, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D', c, m, ih⟩ := ih
    by_cases l : n < D'.M + 1
    swap
    · exact ⟨D', c, m, fun j _ => ih j (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D'.M + 1), j.1 = n := ⟨⟨n, l⟩, rfl⟩
    obtain ⟨p, hp, p1, -⟩ := exists_normalized_point_eval_ne_zero c j (isHomogeneous_X _ j) (variable_not_mem_ideal c j)
    obtain ⟨s, hs⟩ : ∃ s : (Fin (D'.M + 1) → σ.Q) → Fin (D'.M + 1) → FinSuccPolynomial D'.M σ.Q, ∀ v l, s v l = X l + C (v l) * X j := ⟨_, fun _ _ => rfl⟩
    have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ l).add ((isHomogeneous_X _ j).C_mul _)
    have s2 : ∀ v l, v j = 0 → bind₁ (s (-v)) (s v l) = X l := fun v l e => by simp [hs, e]
    have conclusion_of_auxiliary_hypotheses : ∀ (v x : Fin (D'.M + 1) → σ.Q) l, weightedCopies (s v) x l = x l + v l * x j := fun v x l => by simp [weightedCopies, hs]
    obtain ⟨v, hvDef⟩ : ∃ v, v = Function.update p j 0 := ⟨_, rfl⟩
    have v0 : v j = 0 := by simp [hvDef]
    have r : ∀ l, firstRadius (v l) := fun l => by
      rw [hvDef, Function.update_apply]
      split_ifs
      exacts [by simpa using eventually_rational_ratCast 0, hp.2.2.1 l]
    obtain ⟨h, a, -⟩ := ratio_scalar_descends D' (s v) (s (-v)) (s1 _) (s1 _) (fun l => s2 v l v0) (fun l => by simpa using s2 (-v) l (by simp [v0]))
      (fun x k l => conclusion_of_auxiliary_hypotheses v x l ▸ isAlgebraicOverCoords_add (k l) (isAlgebraicOverCoords_mul (r l) (k j))) fun x k l => conclusion_of_auxiliary_hypotheses (-v) x l ▸ isAlgebraicOverCoords_add (k l) (isAlgebraicOverCoords_mul (isAlgebraicOverCoords_neg (r l)) (k j))
    refine ⟨h.chartData2, h.linearlyNormal_preserved c, m, fun (i : Fin (D'.M + 1)) hi => h.mem_hom_iff_intertwines (x := Pi.single i 1) ?_⟩
    rw [a]
    rcases eq_or_ne i j with rfl | e
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) hp
      rcases eq_or_ne l i with rfl | e
      · simp [conclusion_of_auxiliary_hypotheses, v0, p1]
      · simp [conclusion_of_auxiliary_hypotheses, hvDef, e]
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (ih i (by have := Fin.val_ne_of_ne e; omega))
      simp [conclusion_of_auxiliary_hypotheses, e.symm]
def Frame2 (D : DenseDynamicalData σ) : Prop := D.IsLinearlyNormal2 ∧ 1 ∈ D.P ∧ ∀ j, Pi.single j 1 ∈ D.P
theorem exists_frame_first_map_not_mem_ideal (D : DenseDynamicalData σ) (c : D.IsLinearlyNormal2) : ∃ D' : DenseDynamicalData σ, Frame2 D' ∧ D'.F 0 ∉ D'.I := by
  obtain ⟨D, c, m, e⟩ := exists_partial_standard_frame D c (D.M + 1)
  replace e := fun j => e j (m ▸ j.2)
  have := D.prime
  obtain ⟨p, hp, z⟩ := D.dense (∏ j, X j) _ (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X _ j) fun m =>
    let ⟨j, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; variable_not_mem_ideal c j m
  replace z : ∀ j, p j ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using z
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun k => hp.1 (D.nd p hp.2.1 k)
  obtain ⟨t, t0, tt⟩ : ∃ t : Fin (D.M + 1) → Fin (D.M + 1), t 0 = j ∧ ∀ l, t (t l) = l :=
    ⟨Equiv.swap 0 j, Equiv.swap_apply_left _ _, Equiv.swap_apply_self _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin (D.M + 1) → σ.Q) → Fin (D.M + 1) → FinSuccPolynomial D.M σ.Q, ∀ v l, s v l = C (v l) * X (t l) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ _).C_mul _
  have s2 : ∀ v w l, v l * w (t l) = 1 → bind₁ (s w) (s v l) = X l := fun v w l e => by
    rw [hs, map_mul, bind₁_C_right, bind₁_X_right, hs, tt, ← mul_assoc, ← map_mul, e, map_one, one_mul]
  have conclusion_of_auxiliary_hypotheses : ∀ (v x : Fin (D.M + 1) → σ.Q) l, weightedCopies (s v) x l = v l * x (t l) := fun v x l => by simp [weightedCopies, hs]
  obtain ⟨h, a, b⟩ := ratio_scalar_descends D (s p) (s fun l => (p (t l))⁻¹) (s1 _) (s1 _) (fun l => s2 _ _ l (by rw [tt, mul_inv_cancel₀ (z l)]))
    (fun l => s2 _ _ l (inv_mul_cancel₀ (z _))) (fun x k l => conclusion_of_auxiliary_hypotheses _ x l ▸ isAlgebraicOverCoords_mul (hp.2.2.1 l) (k _))
    fun x k l => conclusion_of_auxiliary_hypotheses _ x l ▸ isAlgebraicOverCoords_mul (isAlgebraicOverCoords_inv (hp.2.2.1 _)) (k _)
  refine ⟨h.chartData2, ⟨h.linearlyNormal_preserved c, h.mem_hom_iff_intertwines (x := 1) ?_, fun i : Fin (D.M + 1) => h.mem_hom_iff_intertwines (x := Pi.single i 1) ?_⟩, fun k => ?_⟩
  · rw [a]
    exact (funext fun l => by simp [conclusion_of_auxiliary_hypotheses] : p = weightedCopies (s p) 1) ▸ hp
  · rw [a]
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (smul_mem_points _ (e (t i)) (z (t i)) (hp.2.2.1 _))
    rcases eq_or_ne l (t i) with rfl | n
    · simp [conclusion_of_auxiliary_hypotheses, tt]
    · have : t l ≠ i := fun y => n (by rw [← y, tt])
      simp [conclusion_of_auxiliary_hypotheses, n, this]
  · have := (congrFun (h.conj_map_b hp.2.1) 0).symm.trans (h.forward_maps_to_new_zero_set hp.2.1 _ k)
    rw [b, Pi.smul_apply, conclusion_of_auxiliary_hypotheses, t0] at this
    exact mul_ne_zero h.c0 (mul_ne_zero (inv_ne_zero (z _)) hj) this
def S (D : DenseDynamicalData σ) : Set σ.Q := {u | ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ ∃ j, x j = u}
theorem exists_frame_of_descent (coefficientDescent_holds : CoefficientDescent) (D : DenseDynamicalData σ) (c : D.IsLinearlyNormal2) : ∃ D' : DenseDynamicalData σ, Frame2 D' ∧ sectionDefect (adjoin ℚ (S D')) D'.I D'.F := by
  obtain ⟨D, ⟨c, e⟩, n⟩ := exists_frame_first_map_not_mem_ideal D c
  obtain ⟨a, F, a0, hF, d⟩ := coefficientDescent_holds ℚ σ.Q (adjoin ℚ (S D)) D.M D.δ D.I D.F {x | (x ∈ D.P ∧ x 0 = 1) ∧ map_mem2 D.F x 0 ≠ 0} D.prime D.hom
    (mapFilt _) D.nd (fun G e g m => by
      obtain ⟨x, hx, x0, z⟩ := exists_normalized_point_eval_ne_zero c 0 (g.mul (mapFilt _ 0)) fun k => (D.prime.mem_or_mem k).elim m n
      rw [map_mul, mul_ne_zero_iff] at z
      exact ⟨x, ⟨⟨hx, x0⟩, z.2⟩, z.1⟩) fun x ⟨hx, z⟩ => ⟨hx.1.2.1, fun j => subset_adjoin _ _ ⟨x, hx, j, rfl⟩, by
      obtain ⟨a, ha⟩ := D.diagonal_equalizer_stable x hx.1
      have a0 : a ≠ 0 := fun k => ha.1 (by rw [k, zero_smul])
      have z : (a • map_mem2 D.F x) 0 ≠ 0 := mul_ne_zero a0 z
      exact ⟨_, mul_ne_zero (inv_ne_zero z) a0, fun j => subset_adjoin _ _ ⟨_, normalize_coord_mem_points _ ha z, j, (mul_assoc _ _ _).symm⟩⟩⟩
  have i : ∀ x : Fin (D.M + 1) → σ.Q, weightedCopies (R := σ.Q) X x = x := fun x => funext (aeval_X x)
  let h : LinearCoordinateChange D := ⟨X, X, F, isHomogeneous_X _, isHomogeneous_X _, bind₁_X_right _, bind₁_X_right _, fun x k => (i x).symm ▸ k,
    fun x k => (i x).symm ▸ k, D.I, fun G => by simp, fun j => (hF j).1, a, a0, fun j => by simpa using (hF j).2⟩
  have p : h.pre.P = D.P := Set.ext fun x => ⟨fun k => i x ▸ h.inverse_mem_original_points k, fun k => i x ▸ h.b_mem_pre_points k⟩
  have q : S h.chartData2 = S D := Set.ext fun u => exists_congr fun x => and_congr_left' (and_congr_left' (Set.ext_iff.1 p x))
  exact ⟨h.chartData2, ⟨h.linearlyNormal_preserved c, p.ge e.1, fun j => p.ge (e.2 j)⟩, q ▸ d⟩
theorem exists_finite_coefficient_witness {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] {E : IntermediateField k Q} {I : Ideal (FinSuccPolynomial M Q)}
    {F : Fin (M + 1) → FinSuccPolynomial M Q} (h : sectionDefect E I F) : ∃ T : Finset Q, (∀ a ∈ T, a ∈ E) ∧ ∀ E' : IntermediateField k Q, (∀ a ∈ T, a ∈ E') → sectionDefect E' I F := by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := FinSuccPolynomial M Q) (MvPolynomial.map (algebraMap E Q) ''
    (I.comap (MvPolynomial.map (algebraMap E Q)) : Set (FinSuccPolynomial M E)))).1 (IsNoetherian.noetherian _)
  replace s2 : I = Submodule.span (FinSuccPolynomial M Q) s := h.2.symm.trans s2
  refine ⟨s.biUnion coeffs ∪ Finset.univ.biUnion fun j => (F j).coeffs, fun a ha => ?_, fun E' e => ⟨fun j α => ?_,
    le_antisymm Ideal.map_comap_le (s2.trans_le (Submodule.span_le.2 fun p hp => ?_))⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.1 ha <;>
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    · obtain ⟨q, -, rfl⟩ := s1 hp
      rw [coeff_map]; exact (q.coeff α).2
    · exact h.1 p α
  · by_cases z : (F j).coeff α = 0
    · rw [z]; exact zero_mem _
    · exact e _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_coeffs_iff.2 ⟨α, mem_support_iff.2 z, rfl⟩⟩))
  · obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E' Q) (x := p)).2 fun a ha =>
      ⟨⟨a, e a (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩))⟩, rfl⟩
    exact Ideal.mem_map_of_mem _ (s2.ge (Submodule.subset_span hp))
theorem hundred_le_lam (D : DenseDynamicalData σ) (c : D.IsLinearlyNormal2) : ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ Tendsto (fun i => algebraicTupleLogHeight (repTuple x i)) σ.U atTop := by
  have m : 0 < D.M := by
    have := D.dim.ge.trans ((trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective σ.Q D.I)).trans_eq trdeg_of_isDomain)
    rw [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_le] at this
    have := D.pos
    omega
  obtain ⟨j, hjNe⟩ : ∃ j : Fin (D.M + 1), j ≠ 0 := ⟨Fin.last _, fun e => m.ne' (congrArg Fin.val e)⟩
  obtain ⟨V, hV⟩ := exists_zeroSet_characterization D.I
  have := D.prime
  obtain ⟨z, hz⟩ := σ.diagonal2 (fun n i (z : Fin (D.M + 1) → Qbar) => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : Qbar), m < n ∧ (map_mem2 (D.f i))^[n] z = c • (map_mem2 (D.f i))^[m] z) ∧ (n : ℝ) ≤ algebraicTupleLogHeight z)
    (fun n n' i z l h => ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩) fun n => by
      have l : ∀ a : σ.Q, (X j - C a * X 0 : FinSuccPolynomial D.M σ.Q).IsHomogeneous 1 := fun a =>
        (isHomogeneous_X _ j).sub ((isHomogeneous_X _ 0).C_mul a)
      obtain ⟨x, hx, x0, e⟩ := exists_normalized_point_eval_ne_zero c 0 (IsHomogeneous.prod (finite_rational_bounded_height n).toFinset _ _ fun a _ => l (algebraMap Qbar σ.Q a)) fun k => by
        obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
        simpa [hjNe.symm] using congrArg (eval (Pi.single j 1)) (c.1 _ k (l _))
      rw [map_prod, Finset.prod_ne_zero_iff] at e
      have e' : ∀ᶠ i in σ.U, ∀ a ∈ (finite_rational_bounded_height n).toFinset, ¬ σ.rep (x j) i = a := (eventually_all_finset _).2 fun a ha =>
        Ultrafilter.eventually_not.2 fun k => e a ha (by
          have : x j = algebraMap Qbar σ.Q a := σ.eq_iff_eventually_rep_eq.2 ((k.and (σ.represents_const a)).mono fun _ k => k.1.trans k.2.symm)
          simp [x0, this])
      filter_upwards [e', σ.eventually_rep_one, (hV x).1 hx.2.1, eventually_all.2 hx.2.2.1, hx.2.2.2] with i e1 e2 hMulLe63 hEvalEq58 hEval50
      have hShiftZero : repTuple x i 0 = 1 := by rw [repTuple, x0, e2]
      refine ⟨repTuple x i, ⟨hShiftZero, hMulLe63, hEvalEq58, hEval50⟩, le_of_not_ge fun k => e1 _ ((Set.Finite.mem_toFinset _).2 ⟨hEvalEq58 j, ?_⟩) rfl⟩
      have hPairEq : ![1, σ.rep (x j) i] = repTuple x i ∘ ![0, j] := funext (Fin.forall_fin_two.2 ⟨hShiftZero.symm, rfl⟩)
      exact (congrArg algebraicTupleLogHeight hPairEq).trans_le ((affine_height_comp_le (repTuple x i) ![0, j]).trans k)
  obtain ⟨x, hx⟩ := exists_eventually_eq_rep_vector z
  have k := fun n => ((hz n).and hx).mono fun i h => (congrArg (fun z => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : Qbar), m < n ∧ (map_mem2 (D.f i))^[n] z = c • (map_mem2 (D.f i))^[m] z) ∧ (n : ℝ) ≤ algebraicTupleLogHeight z) h.2).mpr h.1
  have x0 : x 0 = 1 := σ.eq_iff_eventually_rep_eq.2 (((k 0).and σ.eventually_rep_one).mono fun _ h => h.1.1.1.trans h.2.symm)
  exact ⟨x, ⟨⟨fun e => one_ne_zero (x0.symm.trans (congrFun e 0)), (hV x).2 ((k 0).mono fun _ h => h.1.2.1),
    fun l => (k 0).mono fun _ h => h.1.2.2.1 l, (k 0).mono fun _ h => h.1.2.2.2⟩, x0⟩,
    tendsto_atTop.2 fun r => (k ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans h.2⟩

theorem analytic_frame_coordinates_of_coefficient_descent (coefficientDescent_holds : CoefficientDescent) : AnalyticFrameCoordinates := fun σ D c => by
  obtain ⟨D, ⟨c, e⟩, d⟩ := exists_frame_of_descent coefficientDescent_holds D c
  obtain ⟨T, t1, t2⟩ := exists_finite_coefficient_witness d
  obtain ⟨x, hx, t⟩ := hundred_le_lam D c
  choose W hWLowerBound two_mul_dist_le_of_geodesics using fun a : T => exists_finset_of_mem_adjoin (t1 a.1 a.2)
  choose z hRoot26 l topGram using fun q : Σ a : T, W a => hWLowerBound q.1 q.2.2
  let g := Fintype.equivFin (Option (Σ a : T, W a))
  obtain ⟨y, hyProps, y2, hyZ⟩ : ∃ y : Fin _ → Fin (D.M + 1) → σ.Q, (∀ i, y i ∈ D.P ∧ y i 0 = 1) ∧ y (g none) = x ∧ ∀ q, y (g (some q)) = z q :=
    ⟨fun i => (g.symm i).elim x z, fun i => by
      beta_reduce
      cases g.symm i
      exacts [hx, hRoot26 _], by simp, fun q => by simp⟩
  let σ' : InfiniteDepthScaling := ⟨σ.I, σ.U, fun i => algebraicTupleLogHeight (repTuple y.uncurry i), tendsto_atTop_mono (fun i => by
    rw [← y2]; exact affine_height_comp_le (repTuple y.uncurry i) fun j => (g none, j)) t⟩
  have d : sectionDefect (adjoin ℚ (Set.range y.uncurry)) D.I D.F := t2 _ fun a ha => adjoin.mono ℚ _ (Set.range y.uncurry) (fun u hu =>
    ⟨(g (some ⟨⟨a, ha⟩, u, hu⟩), l ⟨⟨a, ha⟩, u, hu⟩), (congrFun (hyZ _) _).trans (topGram _)⟩) (two_mul_dist_le_of_geodesics ⟨a, ha⟩)
  exact ⟨σ', ⟨{
    M := D.M, δ := D.δ, two := D.two, f := D.f, fHomogeneous := D.fHomogeneous, F := D.F, lim := D.lim, I := D.I, prime := D.prime, hom := D.hom
    maps := D.maps, nd := D.nd, κ := D.κ, pos := D.pos, dim := D.dim, diagonal_equalizer_stable := D.diagonal_equalizer_stable, dense := D.dense, linearlyNormal_preserved := c, frame := e
    s := _, y := y, mem := hyProps, one := σ'.ultralimit_scale_eq_one, coefficientDescent_holds := d }⟩⟩

end
end DerivationHeights.ProjPolynomial
