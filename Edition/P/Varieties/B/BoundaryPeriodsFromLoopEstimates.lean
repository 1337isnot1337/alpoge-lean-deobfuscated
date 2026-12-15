/- Reading edition
Proves algebraic identities for frame matrices of number, Lefschetz and star operators,
including adjoint and commutation relations, then assembles them into boundary period
bounds.
-/

import P.Varieties.H.HodgePackageHarmonicTheory
import P.Varieties.C.CompletionAndMatrixLittleO
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
open HodgePackage
namespace AdjointOps
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : HodgePackage S} {P₀ : HodgePackage S₀}

theorem one_le_mul_N (P : HodgePackage S) : P.N ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (.inl rfl)

theorem tagged_limit_skew (h : P.HodgePackageAxioms) (u a z c : Completion S) (h1 : InClosedGraph P.d u a) (h2 : InClosedGraph P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => inner_limit_skew P.σ P.d h.dSkewAdj p.1 p.2 q.1 q.2

theorem isActiveSlot {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.IsPackageIso P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪conjugateOp e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (conjugateOp e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem sandwich_norm_le (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖conjugateOp e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem sandwich_add (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : conjugateOp e e' (y + y') = conjugateOp e e' y + conjugateOp e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem selfOpMatrix_structure (hKaehler3 : KaehlerIdentities) (hHarmonicRep : HarmonicMatrixRep) (h : P.IsAdmissible11) {r : ℕ} {b : Fin r → Completion S} (f : P.IsAdaptedBasis2 b) :
    selfOpMatrix b P.T = selfOpMatrix b P.N + I • (selfOpMatrix b P.L - selfOpMatrix b P.Λ) ∧ star (selfOpMatrix b P.T) = selfOpMatrix b P.T ∧ selfOpMatrix b P.σ = (selfOpMatrix b P.σ)ᴴ ∧ selfOpMatrix b P.σ * selfOpMatrix b P.σ = 1 ∧
    Commute (selfOpMatrix b P.N) (selfOpMatrix b P.L - selfOpMatrix b P.Λ) ∧ (∀ y c, IsAdEigenvector P.N y c → selfOpMatrix b P.N * selfOpMatrix b y - selfOpMatrix b y * selfOpMatrix b P.N = c • selfOpMatrix b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → selfOpMatrix b y' = selfOpMatrix b P.σ * (selfOpMatrix b y)ᴴ * selfOpMatrix b P.σ) ∧
    ∃ y ∈ P.lefschetzSubalgebra, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, hRhoInv, hSecond, -⟩ := hHarmonicRep S P h r b f
  obtain ⟨-, -, -, hAdjoint, hSigmaInvol, hNext, -⟩ := hKaehler3 S P h.1
  have e : selfOpMatrix b P.T = selfOpMatrix b P.N + I • (selfOpMatrix b P.L - selfOpMatrix b P.Λ) := by rw [HodgePackage.T, map_add, map_smul, map_sub]
  have hSigmaSq : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) hSigmaInvol
  have s2 : selfOpMatrix b P.σ * selfOpMatrix b P.σ = 1 := by rw [← ((hRhoInv _ hNext).1 P.σ).1, hSigmaInvol, m1]
  have cm : ∀ y, Commute P.N y → Commute (selfOpMatrix b P.N) (selfOpMatrix b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((hRhoInv _ (one_le_mul_N P)).1 y).1, ← ((hRhoInv _ (one_le_mul_N P)).1 y).2, c.eq]
  refine ⟨e, ?_, hSecond _ _ hAdjoint, s2, (cm _ h.1.hCommNL).sub_right (cm _ h.1.hNLam), fun y c w => ?_, fun y y' a => eq_conj_of_involution s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem hNext (one_le_mul_N P)) hNext, fun u w => ?_⟩
  · rw [e]
    exact selfAdjoint_combination (hSecond _ _ h.1.hAdjN) (hSecond _ _ h.1.hAdjL)
  · rw [← ((hRhoInv _ (one_le_mul_N P)).1 y).1, ← ((hRhoInv _ (one_le_mul_N P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((hRhoInv _ hNext).1 y').1, ← ((hRhoInv _ hNext).1 (P.σ * y')).2]
    refine hSecond _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [hSigmaSq] at q
    exact q
  · have hAdjSigma : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := hAdjoint _ _
    have hNSelfAdj : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.hAdjN _ _
    have hSigmaAdj : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := hAdjoint _ _
    rw [hSigmaSq] at hAdjSigma
    exact hAdjSigma.trans (hNSelfAdj.trans hSigmaAdj)
end AdjointOps
open AdjointOps

theorem boundary_periods_from_loop_bounds2 : SpectralProjectorFacts → KaehlerIdentities → HarmonicMatrixRep → FrameChangeLaws → TransportedBasisContinuous → FrameMatrixContinuity := by
  intro pl hKaehler3 hHarmonicRep tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb hIsometry θ hθ hTheta
  have A := fun t (h : t ∈ O) => selfOpMatrix_structure hKaehler3 hHarmonicRep (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (hHarmonicRep (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.baseCond (F.iso t h) (fb t h) hIsometry).2
  have hRc := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb hIsometry
  have hM : ∀ t ∈ O, opMatrix b₀ (b t) (e t) * (selfOpMatrix (b t) (P t).L - selfOpMatrix (b t) (P t).Λ) * opMatrix (b t) b₀ (e' t) = selfOpMatrix b₀ P₀.L - selfOpMatrix b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (opMatrix b₀ (b t) (e t) * selfOpMatrix (b t) (P t).N * opMatrix (b t) b₀ (e' t) - opMatrix b₀ (b s) (e s) * selfOpMatrix (b s) (P s).N * opMatrix (b s) b₀ (e' s) -
      (2 : ℂ) • (opMatrix b₀ (b s) (e s) * (θ s (t - s) + selfOpMatrix (b s) (P s).σ * (θ s (t - s))ᴴ * selfOpMatrix (b s) (P s).σ) * opMatrix (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := hTheta s h
    obtain ⟨y, hy1, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine littleO_of_involutive_left_mul (selfOpMatrix_structure hKaehler3 hHarmonicRep F.baseCond hIsometry).2.2.2.1 fun i j => (inner_completion_expansion s P₀.σ (fun t => conjugateOp (e t) (e' t) (P t).N) (fun v => conjugateOp (e s) (e' s) (x s v))
      (fun v => conjugateOp (e s) (e' s) (x' s v)) (fun v => conjugateOp (e s) (e' s) (x s v + x' s v)) (fun v => sandwich_add _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((hRc j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => sandwich_norm_le _ _ (hC v))
      fun v => isActiveSlot (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (inner_eq_of_graph_rel P₀.σ.completion (tagged_limit_skew F.baseCond.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (one_le_mul_N _))).1
    have e2 := (inner_eq_of_graph_rel P₀.σ.completion (tagged_limit_skew F.baseCond.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ hy1)).2
    rw [completion_inner_adjoint (isActiveSlot (F.iso s h) y2), completion_inner_adjoint (isActiveSlot (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, completion_mul_apply4, completion_mul_apply4, completion_mul_apply4, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, IsAdEigenvector (selfOpMatrix (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := commute_theta_of_little_o (θ s) (M := selfOpMatrix (b s) (P s).L - selfOpMatrix (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (commute_conj2 (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact commute_conj2 (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (opMatrix (b t) b₀ (e' t)) * alternatingProjectorSum P₀.n (selfOpMatrix (b t) (P t).T) * opMatrix (b t) b₀ (e' t) = selfOpMatrix b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (selfOpMatrix (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [add_twisted_adjoint_eq_sub_star (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, conj_add_I_smul (hM t ht), conj_add_I_smul (hM s h), add_sub_add_right_eq_sub]

end ProjectiveVarieties2.OperatorModel
