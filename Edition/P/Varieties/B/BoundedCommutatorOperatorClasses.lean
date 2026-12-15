/- Reading edition
Defines operators whose compositions with a sequence of bounded maps stay bounded with
bounded commutators, shows closure under sums, scalars and products by algebra elements,
and builds completion adjoint identities.
-/

import P.Varieties.H.HodgePackageHarmonicTheory

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
open HodgePackage
namespace harmonicChar
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : HodgePackage S} {u : Completion S}
def Good (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem Good.add (a : Good J X) (b : Good J Y) : Good J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem Good.smul (a : Good J X) (c : ℂ) : Good J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem Good.of_ext (a : Good J X) (e : ∀ u, X u = Y u) : Good J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : HodgePackage S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.lefschetzSubalgebra, ∀ b ∈ P.lefschetzSubalgebra, Good J (toEnd3 a * X * toEnd3 b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.neg2 (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.sub2 (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.neg2
theorem G.mul_left_of_mem2 (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.lefschetzSubalgebra) : G P J (toEnd3 c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).of_ext fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.lefschetzSubalgebra) : G P J (X * toEnd3 c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).of_ext fun _ => rfl
theorem G.isGrowthFunction (p : G P J X) : Good J X := (p 1 (one_mem _) 1 (one_mem _)).of_ext fun _ => rfl
theorem const_mul_norm_apply_le (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem norm_commutator_adjoint_le (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (hIndexJ : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have hNormPres : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← hIndexJ (c w), ← hIndexJ w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [hNormPres, hNormPres]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem d_mem_of_smoothing_family (A : P.HodgePackageAxioms) (M : P.IsSmoothingFamily J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (hSigmaInvol : ∀ u, P.σ (P.σ u) = u) (hSigmaMem2 : P.σ ∈ P.lefschetzSubalgebra) (adj : ∀ y ∈ P.lefschetzSubalgebra, ∃ y' ∈ P.lefschetzSubalgebra, IsAdjointPair2 (toEnd3 y) (toEnd3 y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', haComm⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨commConst, h2⟩ := M.commutatorBound
  obtain ⟨commConst2, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem hSigmaMem2 ha') hSigmaMem2)
  have hInnerPres : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, hSigmaInvol]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |commConst| * ‖b‖) + |commConst2| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨smoothConst, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |smoothConst| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |smoothConst| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (const_mul_norm_apply_le _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := norm_commutator_adjoint_le P.σ (P.σ * a' * P.σ) a (J k) P.d commConst2 hInnerPres (fun w z => (hσ w _).symm.trans ((haComm.symm _ _).symm.trans (hInnerPres _ _).symm)) (M.symm k) A.dSkewAdj (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |commConst| * ‖b‖ * ‖u‖) + |commConst2| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (const_mul_norm_apply_le _ _ _)))) (norm_nonneg _))) (h5.trans (const_mul_norm_apply_le _ _ _))))
      _ = _ := by ring
theorem tendsto_inner_smoothing (M : P.IsSmoothingFamily J) (hAdjoints : IsAdjointPair2 P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, hDeltaPos, hDeltaEq⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ hDeltaPos).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← hAdjoints.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem isOrtho_of_adjoint_tendsto_zero {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : IsAdjointPair2 X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : IsOrthogonalToRange X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem isOrtho_add (p : IsOrthogonalToRange X u) (q : IsOrthogonalToRange Y u) : IsOrthogonalToRange (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem integral_adjoints_add {X' Y' : Module.End ℂ S} (p : IsAdjointPair2 X X') (q : IsAdjointPair2 Y Y') : IsAdjointPair2 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem integral_adjoints_add_self (p : IsAdjointPair2 X Y) : IsAdjointPair2 (X + Y) (X + Y) := by
  have := integral_adjoints_add p p.symm
  rwa [add_comm Y X] at this
theorem inner_completion_eq_of_adjoint {y y' : S →L[ℂ] S} (h : IsAdjointPair2 (toEnd3 y') (toEnd3 y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem isOrtho_add_completion_apply {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : IsAdjointPair2 X Y) (hy : IsAdjointPair2 (toEnd3 y') (toEnd3 y))
    (e : toEnd3 y * X - X * toEnd3 y = c • Z) (e' : toEnd3 y' * X - X * toEnd3 y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (hZTendsto : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (hXOrtho : IsOrthogonalToRange X u) (hProdAux11 : IsOrthogonalToRange Z' u) : IsOrthogonalToRange (X + Y) (y.completion u) := by
  refine isOrtho_add (fun v => ?_) (isOrtho_of_adjoint_tendsto_zero (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [inner_completion_eq_of_adjoint hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, hXOrtho, hProdAux11, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (hZTendsto.const_smul c)
theorem completion_mul_apply3 (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem completion_add_apply (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem completion_algebraMap_apply (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end harmonicChar
open harmonicChar
theorem commutator_bounds_assembly : KaehlerIdentities → WeakStrongClosure → HarmonicCharacterization := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨hAlgebra, hProductNorm, hValEq, hσ, hSigmaInvol, hSigmaMem2, -, -, hLevelPow, -, -, -, hExtLabel, hDimLe, -, adj, nm⟩ := K S P A
  have hInvol2 : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun hSigmaInvol u
  have g := d_mem_of_smoothing_family A M hσ hInvol2 hSigmaMem2 adj
  have hNMem : P.N ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (by simp)
  have gc : G P J P.det_map_star_eq := (g.mul_left_of_mem2 hNMem).sub2 (g.r hNMem)
  have g1 : G P J P.delPart := (g.add gc).smul _
  have g2 : G P J P.halfDifferentialMinusCommutator := (g.sub2 gc).smul _
  have hGPrime : G P J P.dMinusAdjoint := ((g2.mul_left_of_mem2 hSigmaMem2).r hSigmaMem2).neg2
  have hGSecond : G P J P.dPlusAdjoint := ((g1.mul_left_of_mem2 hSigmaMem2).r hSigmaMem2).neg2
  have hGDeriv : G P J P.d' := ((g.mul_left_of_mem2 hSigmaMem2).r hSigmaMem2).neg2
  have hAdjoints : IsAdjointPair2 P.d P.d' := by rw [hValEq]; exact (congrArg (IsAdjointPair2 · _) hProductNorm).mpr (integral_adjoints_add hAlgebra.adjoints hAlgebra.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, IsAdjointPair2 X Y → G P J X → G P J Y → (∀ v, ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) v‖ ≤ ‖(X + Y) v‖) → ∀ u, IsOrthogonalToRange (X + Y) u → P.IsWeakHarmonic u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (integral_adjoints_add_self a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (hInvol2 v)).symm.trans (M.symm k u (P.σ v))) M.bdd (tendsto_inner_smoothing M hAdjoints)
      (p.add q).isGrowthFunction.1 (p.add q).isGrowthFunction.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z hZ => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, hNormOne, -, hNormEq⟩ := nm (s j)
    rw [hNormEq] at hNormOne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl
    · exact le (hNormOne.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (hNormOne.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.IsWeakHarmonic u → IsOrthogonalToRange P.delPart u ∧ IsOrthogonalToRange P.halfDifferentialMinusCommutator u ∧ IsOrthogonalToRange P.dMinusAdjoint u ∧ IsOrthogonalToRange P.dPlusAdjoint u := fun u ⟨s, hs, t⟩ =>
    ⟨isOrtho_of_adjoint_tendsto_zero hs hAlgebra.adjoints (t _ (by simp)), isOrtho_of_adjoint_tendsto_zero hs hAlgebra.adj (t _ (by simp)), isOrtho_of_adjoint_tendsto_zero hs hAlgebra.adjoints.symm (t _ (by simp)), isOrtho_of_adjoint_tendsto_zero hs hAlgebra.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ hAdjoints g hGDeriv fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.halfDifferentialMinusCommutator + P.dPlusAdjoint) v‖])
  have s2 := st _ _ hAlgebra.adj g2 hGSecond fun v => le_rfl
  have hStep := st _ _ hAlgebra.adjoints g1 hGPrime fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.harmonicSubspace ↔ P.IsWeakHarmonic u := fun u => ⟨fun h => s1 u (isOrtho_add h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (IsOrthogonalToRange · u) hProductNorm).mpr (isOrtho_add a b), (congrArg (IsOrthogonalToRange · u) hValEq).mpr (isOrtho_add c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => isOrtho_add (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => isOrtho_add (four u h).1 (four u h).2.2.1, hStep u⟩,
    fun h => isOrtho_add h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, hsMem, t⟩ := (hs u).1 hu
    have hCommute : toEnd3 P.L * P.halfDifferentialMinusCommutator - P.halfDifferentialMinusCommutator * toEnd3 P.L = (0 : ℂ) • P.halfDifferentialMinusCommutator := by rw [zero_smul, hExtLabel.eq, sub_self]
    have tb := t P.halfDifferentialMinusCommutator (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact isOrtho_add_completion_apply hsMem hAlgebra.adj A.hAdjN hLevelPow hLevelPow tb tb b b
    · exact isOrtho_add_completion_apply hsMem hAlgebra.adj A.hAdjL.symm hCommute hDimLe tb tb b c
    · exact isOrtho_add_completion_apply hsMem hAlgebra.adj A.hAdjL hDimLe hCommute tb (t P.dMinusAdjoint (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [completion_algebraMap_apply]; exact P.harmonicSubspace.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [completion_add_apply]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [completion_mul_apply3]; exact p _ (q u hu)
end ProjectiveVarieties2.OperatorModel
