/- Reading edition
Uses spectral theory of self-adjoint adjoint operators and exponential convexity arguments
under a star structure to show invariant subspaces have invariant complements and
centralizer conditions hold.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity.CoordinatePair
open Finset Module
open scoped InnerProductSpace

section
variable {ι : Type} [Fintype ι] {c l : ι → ℝ}
def expSum2 (c l : ι → ℝ) (t : ℝ) : ℝ := ∑ i, Real.exp (t * l i) * c i
theorem expSum_le_zero_of_le (c0 : ∀ i, 0 ≤ c i) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : expSum2 c l 1 ≤ expSum2 c l 0) : expSum2 c l t ≤ expSum2 c l 0 := by
  have : expSum2 c l t ≤ (1 - t) * expSum2 c l 0 + t * expSum2 c l 1 := by
    simp only [expSum2, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := convexOn_exp.2 (Set.mem_univ (0 * l i)) (Set.mem_univ (1 * l i)) (sub_nonneg.2 t1) t0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at this
    rw [show (1 - t) * (0 * l i) + t * (1 * l i) = t * l i by ring] at this
    nlinarith [mul_le_mul_of_nonneg_right this (c0 i)]
  nlinarith [mul_le_mul_of_nonneg_left h t0]
theorem exponent_nonpos_of_bounded (c0 : ∀ i, 0 ≤ c i) {K : ℝ} (h : ∀ n : ℕ, expSum2 c l n ≤ K) {i : ι} (z : c i ≠ 0) : l i ≤ 0 := by
  by_contra! p
  have q := mul_pos p ((c0 i).lt_of_ne' z)
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (l i * c i))
  have a := (single_le_sum (f := fun i => Real.exp (n * l i) * c i) (fun j _ => mul_nonneg (Real.exp_pos _).le (c0 j))
    (mem_univ i)).trans (h n)
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (n * l i)) (c0 i), (div_lt_iff₀ q).1 hn, c0 i]
theorem hImageEq2 (h : ∀ t, expSum2 c l 0 ≤ expSum2 c l t) : ∑ i, l i * c i = 0 := by
  have : HasDerivAt (expSum2 c l) _ 0 := HasDerivAt.fun_sum fun i _ => (((hasDerivAt_id' (0 : ℝ)).mul_const (l i)).exp).mul_const (c i)
  simpa using IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall h) this
end

theorem isCompact_of_star_shaped_bounded {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] {S : Set F} (c : IsClosed S)
    (s : ∀ p ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • p ∈ S) (r : ∀ u, (∀ n : ℕ, (n : ℝ) • u ∈ S) → u = 0) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded c (by_contra fun b => ?_)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => Metric.sphere (0 : F) 1 ∩ (fun u => (n : ℝ) • u) ⁻¹' S) (fun n u m => ⟨m.1, by
      have p : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have := s _ m.2 (n / (n + 1 : ℕ)) (by positivity) ((div_le_one p).2 (by simp))
      rwa [smul_smul, div_mul_cancel₀ _ p.ne'] at this⟩) (fun n => by
      obtain ⟨p, m, q⟩ : ∃ p ∈ S, n < ‖p‖ := by
        by_contra! k
        exact b (isBounded_iff_forall_norm_le.2 ⟨n, k⟩)
      have z := n.cast_nonneg.trans_lt q
      refine ⟨‖p‖⁻¹ • p, by simp [norm_smul, z.ne'], ?_⟩
      have := s _ m (n / ‖p‖) (by positivity) ((div_le_one z).2 q.le)
      rwa [div_eq_mul_inv, ← smul_smul] at this)
    ((isCompact_sphere 0 1).inter_right (c.preimage (continuous_const_smul _)))
    fun n => Metric.isClosed_sphere.inter (c.preimage (continuous_const_smul _))
  rw [Set.mem_iInter] at hu
  have := (hu 0).1
  rw [r u fun n => (hu n).2] at this
  simp at this

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_exponential_map : ∃ X : End ℂ E → End ℂ E, (∀ p v (μ : ℂ), p v = μ • v → X p v = Complex.exp μ • v) ∧
    (∀ p q, p * q = q * p → X (p + q) = X p * X q) ∧ ∀ (B : E →ₗ[ℂ] End ℂ E) v, Continuous fun h => X (B h) v := by
  have := FiniteDimensional.complete ℂ E
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine ⟨fun p => (NormedSpace.exp (LinearMap.toContinuousLinearMap p) : E →L[ℂ] E), fun p v μ h => ?_, fun p q h => ?_, fun B v => ?_⟩
  · have k : ∀ n : ℕ, (LinearMap.toContinuousLinearMap p ^ n) v = μ ^ n • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, pow_succ, mul_smul, ← h]; rfl
    have a := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (LinearMap.toContinuousLinearMap p)).mapL (ContinuousLinearMap.apply ℂ E v)
    have b := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) μ).smul_const v
    simp only [NormedSpace.expSeries_apply_eq, ContinuousLinearMap.apply_apply, _root_.smul_apply, k] at a
    simp only [NormedSpace.expSeries_apply_eq, smul_assoc] at b
    rw [Complex.exp_eq_exp_ℂ]
    exact a.unique b
  · have : Commute (LinearMap.toContinuousLinearMap p) (LinearMap.toContinuousLinearMap q) :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v
    simp only [map_add]
    rw [NormedSpace.exp_add_of_commute this]
    rfl
  · exact (ContinuousLinearMap.apply ℂ E v).continuous.comp (NormedSpace.exp_continuous.comp
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).continuous_of_finiteDimensional)

abbrev OrthonormalFrame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := OrthonormalBasis (Fin (finrank ℂ E)) ℂ E
def SubFamily (T : End ℂ E) (b : OrthonormalFrame E) (l : Fin (finrank ℂ E) → ℝ) : Prop := ∀ i, T (b i) = (l i : ℂ) • b i
variable {T T' : End ℂ E} {b : OrthonormalFrame E} {l l' : Fin (finrank ℂ E) → ℝ}
theorem exists_of_isSymmetric (h : T.IsSymmetric) : ∃ b l, SubFamily T b l := ⟨_, _, h.apply_eigenvectorBasis rfl⟩
omit [FiniteDimensional ℂ E]
theorem SubFamily.inner_basis_apply (h : SubFamily T b l) (i) (v : E) : ⟪b i, T v⟫_ℂ = l i * ⟪b i, v⟫_ℂ :=
  LinearMap.congr_fun (show innerₛₗ ℂ (b i) ∘ₗ T = (l i : ℂ) • innerₛₗ ℂ (b i) from b.toBasis.ext fun j => by
    show ⟪b i, T (b j)⟫_ℂ = l i * ⟪b i, b j⟫_ℂ
    rw [h j, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs with e <;> simp [*]) v
theorem SubFamily.sym (h : SubFamily T b l) : T.IsSymmetric := fun u v => by
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner u]
  refine sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (T u), h.inner_basis_apply, h.inner_basis_apply, map_mul, inner_conj_symm, Complex.conj_ofReal]
  ring
theorem SubFamily.inner_re_eq_sum (h : SubFamily T b l) (v : E) : (⟪v, T v⟫_ℂ).re = ∑ i, l i * ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h.inner_basis_apply, ← inner_conj_symm v, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
theorem SubFamily.translateWitt (h : SubFamily T b l) (h' : SubFamily T' b l') {μ μ' : ℝ} (e : ∀ i, l i = μ → l' i = μ') {v : E} (k : T v = (μ : ℂ) • v) :
    T' v = (μ' : ℂ) • v := by
  refine b.repr.injective (PiLp.ext fun i => ?_)
  have := h.inner_basis_apply i v
  rw [k, inner_smul_right] at this
  rw [b.repr_apply_apply, b.repr_apply_apply, h'.inner_basis_apply, inner_smul_right]
  rcases mul_eq_mul_right_iff.1 this with q | q
  · rw [e i (Complex.ofReal_injective q).symm]
  · rw [q, mul_zero, mul_zero]
theorem SubFamily.inner_self_re_pos (h : SubFamily T b l) (p : ∀ i, 0 < l i) {v : E} (z : v ≠ 0) : 0 < (⟪v, T v⟫_ℂ).re := by
  obtain ⟨i, k⟩ : ∃ i, ⟪b i, v⟫_ℂ ≠ 0 := by
    by_contra! k
    exact z (by rw [← b.sum_repr' v]; simp [k])
  rw [h.inner_re_eq_sum]
  exact sum_pos' (fun j _ => mul_nonneg (p j).le (sq_nonneg _)) ⟨i, mem_univ i, mul_pos (p i) (pow_pos (norm_pos_iff.2 k) 2)⟩
theorem eq_zero_of_sum_inner_self {J : Type} [Fintype J] {v : J → E} (h : ∑ j, ⟪v j, v j⟫_ℂ = 0) (j : J) : v j = 0 := by
  have := congrArg Complex.re h
  rw [Complex.re_sum] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((inner_self_eq_norm_sq (𝕜 := ℂ) (v j)).symm.trans
    ((sum_eq_zero_iff_of_nonneg fun i _ => inner_self_nonneg (𝕜 := ℂ) (x := v i)).1 this j (mem_univ j))))

theorem translateWitt [FiniteDimensional ℂ E] {J : Type} [Fintype J] {y : J → End ℂ E} (h : ∑ j, (y j * star (y j) - star (y j) * y j) = 0)
    (W : Submodule ℂ E) (s : ∀ j, ∀ w ∈ W, y j w ∈ W) : ∃ π : End ℂ E, LinearMap.IsProj W π ∧ ∀ j v, π v = 0 → π (y j v) = 0 := by
  obtain ⟨π, p, q⟩ : ∃ π : End ℂ E, LinearMap.IsProj W π ∧ star π = π :=
    ⟨W.starProjection, ⟨W.starProjection_apply_mem, fun _ => Submodule.starProjection_eq_self_iff.2⟩,
      W.starProjection_isSymmetric.adjoint_eq⟩
  have p2 : π * π = π := LinearMap.ext fun v => p.2 _ (p.1 v)
  have hProjComp : ∀ j, π * (y j * π) = y j * π := fun j => LinearMap.ext fun v => p.2 _ (s j _ (p.1 v))
  obtain ⟨z, hz⟩ : ∃ z : J → End ℂ E, ∀ j, z j = π * y j - y j * π := ⟨_, fun _ => rfl⟩
  have t : ∀ j, LinearMap.trace ℂ E (z j * star (z j)) = LinearMap.trace ℂ E (π * (y j * star (y j) - star (y j) * y j) * π) := fun j => by
    have a := congrArg star (hProjComp j)
    simp only [star_mul, q] at a
    have e : z j * star (z j) = π * (y j * star (y j)) * π - y j * π * (π * star (y j)) := by
      rw [hz, star_sub, star_mul, star_mul, q]
      linear_combination (norm := noncomm_ring) 2 • (y j * p2 * star (y j)) - hProjComp j * star (y j) - y j * a
    rw [e, mul_sub, sub_mul, map_sub, map_sub, LinearMap.trace_mul_comm _ (y j * π)]
    simp only [mul_assoc]
  have u : ∑ k : J × Fin (finrank ℂ E), ⟪star (z k.1) (stdOrthonormalBasis ℂ E k.2), star (z k.1) (stdOrthonormalBasis ℂ E k.2)⟫_ℂ = 0 := by
    rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun j _ => ?_).trans (show ∑ j, LinearMap.trace ℂ E (z j * star (z j)) = 0 by
      simp only [t]; rw [← map_sum, ← sum_mul, ← mul_sum, h, mul_zero, zero_mul, map_zero])
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E)]
    exact sum_congr rfl fun i _ => LinearMap.adjoint_inner_left _ _ _
  refine ⟨π, p, fun j v k => ?_⟩
  have : z j = 0 := star_eq_zero.1 ((stdOrthonormalBasis ℂ E).toBasis.ext fun i => eq_zero_of_sum_inner_self u (j, i))
  simpa [hz, k] using LinearMap.congr_fun this v

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] (B : E →ₗ[ℂ] End ℂ E) (M V : Submodule ℂ E)
def nonnegEigenspan (p : End ℂ E) : Submodule ℂ E := .span ℂ {v | ∃ t : ℝ, 0 ≤ t ∧ p v = (t : ℂ) • v}
def IsAnnihilated (c : E) : Prop := ∀ a ∈ M, B a c = 0
structure LieAlgebraData : Prop where
  alt : ∀ x y, B x y = -B y x
  jac : ∀ x y, B (B x y) = B x * B y - B y * B x
  inj : Function.Injective B
  hDerivInner : ∀ d : End ℂ E, (∀ x, B (d x) = d * B x - B x * d) → ∃ h, B h = d
  hV : ∀ x ∈ V, ∀ c, IsAnnihilated B M c → B x c = 0
  key : ∀ h, ⨆ t : ℝ, End.eigenspace (B h) t = ⊤ → V ≤ nonnegEigenspan (B h) → ∀ a ∈ M, a ∈ nonnegEigenspan (B h) ∧ (a ∈ nonnegEigenspan (B (-h)) → B h a = 0)
def CompleteReducibility : Prop := (∀ c, (∀ x ∈ V, B x c = 0) → IsAnnihilated B M c) ∧ ∀ W : Submodule ℂ E, (∀ x ∈ V, ∀ w ∈ W, B x w ∈ W) →
  ∃ W', IsCompl W W' ∧ ∀ x ∈ V, ∀ w ∈ W', B x w ∈ W'
def IsUniformGrowth (g : End ℂ E) : Prop := (∀ x y, g (B x y) = B (g x) (g y)) ∧ ∀ c, IsAnnihilated B M c → g c = c
def weightAt (σ : E →ₛₗ[starRingEnd ℂ] E) : Submodule ℝ E where
  carrier := {h | σ h = h ∧ ∀ c, IsAnnihilated B M c → B h c = 0}
  add_mem' := fun a b => ⟨by rw [map_add, a.1, b.1], fun c k => by rw [map_add, LinearMap.add_apply, a.2 c k, b.2 c k, add_zero]⟩
  zero_mem' := ⟨map_zero σ, fun c _ => by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun t h a => by
    rw [← Complex.coe_smul]
    exact ⟨by rw [map_smulₛₗ, a.1, Complex.conj_ofReal], fun c k => by rw [map_smul, LinearMap.smul_apply, a.2 c k, smul_zero]⟩
def annihilator3 : Submodule ℝ E := (⨅ a ∈ M, LinearMap.ker (B a)).restrictScalars ℝ
variable {B M V}
theorem mem_annihilator_iff {c : E} : c ∈ annihilator3 B M ↔ IsAnnihilated B M c := by simp [annihilator3, IsAnnihilated]
theorem IsUniformGrowth.mul {g g' : End ℂ E} (h : IsUniformGrowth B M g) (h' : IsUniformGrowth B M g') : IsUniformGrowth B M (g * g') :=
  ⟨fun x y => by simp only [End.mul_apply, h.1, h'.1], fun c k => by rw [End.mul_apply, h'.2 c k, h.2 c k]⟩
theorem LieAlgebraData.bracket_eq_zero_symm (s : LieAlgebraData B M V) {x y : E} (h : B x y = 0) : B y x = 0 := by rw [s.alt, h, neg_zero]
theorem LieAlgebraData.commute_of_bracket_eq_zero (s : LieAlgebraData B M V) {x y : E} (h : B x y = 0) : B x * B y = B y * B x := by
  rw [← sub_eq_zero, ← s.jac, h, map_zero]
theorem top {ι : Type} [Fintype ι] {T : End ℂ E} {e : ι → E} {l : ι → ℝ} (h : ∀ i, T (e i) = (l i : ℂ) • e i)
    (s : ∀ v, ∃ w : ι → ℂ, ∑ i, w i • e i = v) : ⨆ t : ℝ, T.eigenspace t = ⊤ := eq_top_iff.2 fun v _ => by
  obtain ⟨w, rfl⟩ := s v
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (l i) (End.mem_eigenspace_iff.2 (h i)))
end

variable [FiniteDimensional ℂ E] {B : E →ₗ[ℂ] End ℂ E} {M V : Submodule ℂ E} {σ : E →ₛₗ[starRingEnd ℂ] E} (s : LieAlgebraData B M V)
  (adj : ∀ a, B (σ a) = star (B a))
include adj in
theorem exists_eigenbasis_of_fixed {h : E} (e : σ h = h) : ∃ b l, SubFamily (B h) b l :=
  exists_of_isSymmetric ((LinearMap.isSymmetric_iff_isSelfAdjoint _).2 ((adj h).symm.trans (congrArg B e)))
include s adj
theorem star_star2 (a : E) : σ (σ a) = a := s.inj (by rw [adj, adj, star_star])
theorem star_bracket (x y : E) : σ (B x y) = B (σ y) (σ x) := s.inj (by rw [adj, s.jac, s.jac, adj, adj, star_sub, star_mul, star_mul])
theorem bracket_star_eq_zero {x y : E} (h : B (σ x) y = 0) : B x (σ y) = 0 := by rw [← star_star2 s adj x, ← star_bracket s adj, s.bracket_eq_zero_symm h, map_zero]
variable (hM : ∀ a ∈ M, σ a ∈ M)
include hM
theorem isAnnihilated_of_fixed {h : E} (e : σ h = h) (k : V ≤ nonnegEigenspan (B h)) : IsAnnihilated B M h := fun a m => by
  obtain ⟨b, l, p⟩ := exists_eigenbasis_of_fixed adj e
  have K := s.key h (top p fun v => ⟨_, b.sum_repr' v⟩) k
  refine s.bracket_eq_zero_symm ((K a m).2 ?_)
  rw [← star_star2 s adj a]
  refine Submodule.span_le (p := (nonnegEigenspan (B (-h))).comap σ) |>.2 ?_ (K _ (hM a m)).1
  rintro v ⟨t, t0, q⟩
  refine Submodule.subset_span ⟨t, t0, ?_⟩
  rw [map_neg, LinearMap.neg_apply, ← s.alt, ← e, ← star_bracket s adj, q, map_smulₛₗ, Complex.conj_ofReal]

theorem exists_balanced_basis_change {J : Type} [Fintype J] (x : J → E) (hx : Submodule.span ℂ (Set.range x) = V) : ∃ g g' : End ℂ E, g' * g = 1 ∧ g * g' = 1 ∧
    IsUniformGrowth B M g ∧ ∀ q ∈ weightAt B M σ, ∑ j, (⟪g (x j), B q (g (x j))⟫_ℂ).re = 0 := by
  obtain ⟨X, hXProp, hXInv, hXRest⟩ := exists_exponential_map (E := E)
  have xV : ∀ j, x j ∈ V := fun j => hx ▸ Submodule.subset_span ⟨j, rfl⟩
  have hXZeroEq : X 0 = 1 := LinearMap.ext fun v => by simpa using hXProp 0 v 0 (by simp)
  have ex : ∀ {h b l} (t : ℝ), SubFamily (B h) b l → SubFamily (X (B (t • h))) b fun i => Real.exp (t * l i) := fun t p i => by
    rw [Complex.ofReal_exp]
    exact hXProp _ _ _ (by rw [← Complex.coe_smul, map_smul, LinearMap.smul_apply, p i, smul_smul, Complex.ofReal_mul])
  have up : ∀ h ∈ weightAt B M σ, IsUniformGrowth B M (X (B h)) ∧ (X (B h)).IsSymmetric ∧ ∀ v, v ≠ 0 → 0 < (⟪v, X (B h) v⟫_ℂ).re := fun h m => by
    obtain ⟨b, l, p⟩ := exists_eigenbasis_of_fixed adj m.1
    have q := ex 1 p
    rw [one_smul] at q
    refine ⟨⟨LinearMap.congr_fun₂ (show B.compr₂ (X (B h)) = B.compl₁₂ (X (B h)) (X (B h)) from
      LinearMap.ext_basis b.toBasis b.toBasis fun i j => ?_), fun c k => by simpa using hXProp _ c 0 (by rw [m.2 c k, zero_smul])⟩,
      q.sym, fun v => q.inner_self_re_pos fun _ => Real.exp_pos _⟩
    show X (B h) (B (b i) (b j)) = B (X (B h) (b i)) (X (B h) (b j))
    have := LinearMap.congr_fun (s.jac h (b i)) (b j)
    simp only [LinearMap.sub_apply, End.mul_apply, p i, p j, map_smul, LinearMap.smul_apply] at this
    rw [hXProp _ _ (l j + l i) (by rw [add_smul, this, add_sub_cancel]), hXProp _ _ _ (p i), hXProp _ _ _ (p j), map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, Complex.exp_add]
  have hSurjPosDef : ∀ g, IsUniformGrowth B M g → g.IsSymmetric → (∀ v, v ≠ 0 → 0 < (⟪v, g v⟫_ℂ).re) → ∃ h ∈ weightAt B M σ, X (B h) = g := fun g G y z => by
    obtain ⟨b, ν, p⟩ := exists_of_isSymmetric y
    have n0 : ∀ i, 0 < ν i := fun i => by
      have := z _ (b.orthonormal.ne_zero i)
      rwa [p.inner_basis_apply, orthonormal_iff_ite.1 b.orthonormal, if_pos rfl, mul_one, Complex.ofReal_re] at this
    obtain ⟨d, q⟩ : ∃ d, SubFamily d b fun i => (ν i).log := ⟨b.toBasis.constr ℂ _, b.toBasis.constr_basis ℂ _⟩
    obtain ⟨h, rfl⟩ := s.hDerivInner d fun u => LinearMap.ext fun v => eq_sub_of_add_eq (LinearMap.congr_fun₂
      (show B.compl₁₂ d .id + B.compl₁₂ .id d = B.compr₂ d from LinearMap.ext_basis b.toBasis b.toBasis fun i j => by
        show B (d (b i)) (b j) + B (b i) (d (b j)) = d (B (b i) (b j))
        rw [p.translateWitt q (μ := ν j * ν i) (fun _ => congrArg Real.log) (v := B (b i) (b j)) (by
          rw [G.1, p i, p j, map_smul, map_smul, LinearMap.smul_apply, smul_smul, Complex.ofReal_mul]), q i, q j, map_smul,
          map_smul, LinearMap.smul_apply, Real.log_mul (n0 j).ne' (n0 i).ne', Complex.ofReal_add, add_smul, add_comm]) u v)
    refine ⟨h, ⟨s.inj ((adj h).trans ((LinearMap.isSymmetric_iff_isSelfAdjoint _).1 q.sym)), fun c k => ?_⟩,
      b.toBasis.ext fun i => ?_⟩
    · simpa using p.translateWitt q (μ := 1) (fun _ => congrArg Real.log) (v := c) (by rw [G.2 c k, Complex.ofReal_one, one_smul])
    · show X (B h) (b i) = g (b i)
      rw [hXProp _ _ _ (q i), p i, ← Complex.ofReal_exp, Real.exp_log (n0 i)]
  have hTraceSum : ∀ {T b l} (y : J → E), SubFamily T b l → ∑ j, (⟪y j, T (y j)⟫_ℂ).re = ∑ i, l i * ∑ j, ‖⟪b i, y j⟫_ℂ‖ ^ 2 := fun y p => by
    simp only [p.inner_re_eq_sum, mul_sum]
    exact sum_comm
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ, ∀ h, f h = ∑ j, (⟪x j, X (B h) (x j)⟫_ℂ).re := ⟨_, fun _ => rfl⟩
  have hContinuous : Continuous f := by
    rw [funext hf]
    exact continuous_finsetSum _ fun j _ => Complex.continuous_re.comp (continuous_const.inner (hXRest B _))
  have hScaleFormula : ∀ {h b l}, SubFamily (B h) b l → ∀ t : ℝ, f (t • h) = expSum2 (fun i => ∑ j, ‖⟪b i, x j⟫_ℂ‖ ^ 2) l t := fun p t =>
    (hf _).trans (hTraceSum x (ex t p))
  obtain ⟨Z, hIsCompl⟩ := (weightAt B M σ ⊓ annihilator3 B M).exists_isCompl
  have K : IsCompact ((weightAt B M σ ⊓ Z : Submodule ℝ E) ∩ {h | f h ≤ f 0}) := by
    have := FiniteDimensional.proper ℂ E
    refine isCompact_of_star_shaped_bounded ((Submodule.closed_of_finiteDimensional _).inter (isClosed_le hContinuous continuous_const)) (fun h m t t0 t1 =>
      ⟨Submodule.smul_mem _ t m.1, ?_⟩) fun u m => ?_
    · obtain ⟨b, l, p⟩ := exists_eigenbasis_of_fixed adj m.1.1.1
      have := expSum_le_zero_of_le (l := l) (fun i => sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg ‖⟪b i, x j⟫_ℂ‖) t0 t1
      rw [← hScaleFormula p, ← hScaleFormula p, ← hScaleFormula p, one_smul, zero_smul] at this
      exact this m.2
    · have m1 := (m 1).1
      rw [Nat.cast_one, one_smul] at m1
      obtain ⟨b, l, p⟩ := exists_eigenbasis_of_fixed adj m1.1.1
      refine (Submodule.disjoint_def.1 hIsCompl.disjoint) u ⟨m1.1, neg_mem_iff.1 (mem_annihilator_iff.2 (isAnnihilated_of_fixed s adj hM (neg_mem m1.1).1 ?_))⟩ m1.2
      rw [← hx, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← b.sum_repr' (x j)]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases z : ⟪b i, x j⟫_ℂ = 0
      · rw [z, zero_smul]; exact zero_mem _
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨-l i, neg_nonneg.2 (exponent_nonpos_of_bounded (K := f 0)
        (fun i => sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg ‖⟪b i, x j⟫_ℂ‖) (fun n => (hScaleFormula p n).ge.trans (m n).2)
        (sum_pos' (fun k _ => sq_nonneg ‖⟪b i, x k⟫_ℂ‖) ⟨j, mem_univ j, pow_pos (norm_pos_iff.2 z) 2⟩).ne'), ?_⟩)
      rw [map_neg, LinearMap.neg_apply, p i, Complex.ofReal_neg, neg_smul]
  obtain ⟨p₀, m0, m768693⟩ := K.exists_isMinOn ⟨0, zero_mem _, le_refl (f 0)⟩ hContinuous.continuousOn
  have hMinOnSet : ∀ h ∈ weightAt B M σ, f p₀ ≤ f h := fun h m => by
    obtain ⟨z, a, q, c, rfl⟩ := Submodule.mem_sup.1 (hIsCompl.sup_eq_top.ge (Submodule.mem_top (x := h)))
    have d := (add_mem_cancel_left a.1).1 m
    have : f (z + q) = f q := by
      rw [hf, hf, add_comm z, map_add, hXInv _ _ (s.commute_of_bracket_eq_zero (d.2 z (mem_annihilator_iff.1 a.2)))]
      refine sum_congr rfl fun j _ => ?_
      rw [End.mul_apply, hXProp _ (x j) 0 (by rw [s.bracket_eq_zero_symm (s.hV _ (xV j) z (mem_annihilator_iff.1 a.2)), zero_smul]), Complex.exp_zero, one_smul]
    rw [this]
    exact (le_total (f q) (f 0)).elim (fun o => m768693 ⟨⟨d, c⟩, o⟩) (le_trans m0.2)
  obtain ⟨r, rfl, hRMem⟩ : ∃ r, r + r = p₀ ∧ r ∈ weightAt B M σ :=
    ⟨(2⁻¹ : ℝ) • p₀, by rw [← add_smul]; norm_num, Submodule.smul_mem _ _ m0.1.1⟩
  obtain ⟨G, y, z⟩ := up r hRMem
  refine ⟨X (B r), X (-B r), by rw [← hXInv _ _ (by simp), neg_add_cancel, hXZeroEq], by rw [← hXInv _ _ (by simp), add_neg_cancel, hXZeroEq], G,
    fun q m => ?_⟩
  obtain ⟨b, l, p⟩ := exists_eigenbasis_of_fixed adj m.1
  rw [hTraceSum _ p]
  refine hImageEq2 fun t => ?_
  obtain ⟨G', y', z'⟩ := up _ (Submodule.smul_mem _ t m)
  obtain ⟨h, hHMem, e⟩ := hSurjPosDef (X (B r) * (X (B (t • q)) * X (B r))) (G.mul (G'.mul G)) (fun u v => by
    simp only [End.mul_apply]; rw [y, y', y]) fun v k => by
      rw [End.mul_apply, End.mul_apply, ← y]
      exact z' _ fun o => by simpa [o] using z v k
  have := hMinOnSet h hHMem
  rw [hf, hf, e, map_add, hXInv _ _ rfl] at this
  refine (hTraceSum _ (ex 0 p)).ge.trans (le_trans (le_of_eq ?_) (this.trans (Eq.trans ?_ (hTraceSum _ (ex t p))).le)) <;>
    refine sum_congr rfl fun j _ => ?_
  · rw [zero_smul, map_zero, hXZeroEq, End.one_apply, y, End.mul_apply]
  · rw [y, End.mul_apply, End.mul_apply]

theorem completeReducibility : CompleteReducibility B M V := by
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  obtain ⟨g, g', hLeftInv, hRightInv, G, H⟩ := exists_balanced_basis_change s adj hM x hx
  have xV : ∀ j, x j ∈ V := fun j => hx ▸ Submodule.subset_span ⟨j, rfl⟩
  have hLeftInvApp : ∀ v, g' (g v) = v := LinearMap.congr_fun hLeftInv
  have hRightInvApp : ∀ v, g (g' v) = v := LinearMap.congr_fun hRightInv
  have G' : ∀ u v, B u (g' v) = g' (B (g u) v) := fun u v => by rw [← hLeftInvApp (B u (g' v)), G.1, hRightInvApp]
  have hVanish : ∀ j c, IsAnnihilated B M c → B (g (x j)) c = 0 := fun j c k => by rw [← G.2 c k, ← G.1, s.hV _ (xV j) c k, map_zero]
  have hAdjoint : ∀ a u v, ⟪B (σ a) u, v⟫_ℂ = ⟪u, B a v⟫_ℂ := fun a u v => by rw [adj]; exact LinearMap.adjoint_inner_left _ _ _
  have mu : ∑ j, B (g (x j)) (σ (g (x j))) = 0 := by
    generalize e : ∑ j, B (g (x j)) (σ (g (x j))) = μ
    have := H μ ⟨by simp only [← e, map_sum, star_bracket s adj, star_star2 s adj], fun c k => by
      rw [← e, map_sum, LinearMap.sum_apply]
      refine sum_eq_zero fun j _ => ?_
      have a : B (σ (g (x j))) c = 0 := by
        rw [← star_star2 s adj c]
        exact bracket_star_eq_zero s adj (by rw [star_star2 s adj]; exact hVanish j _ fun a m => bracket_star_eq_zero s adj (k _ (hM a m)))
      rw [s.jac, LinearMap.sub_apply, End.mul_apply, End.mul_apply, a, hVanish j c k, map_zero, map_zero, sub_zero]⟩
    rw [← Complex.re_sum, show ∑ j, ⟪g (x j), B μ (g (x j))⟫_ℂ = ⟪μ, μ⟫_ℂ by
      refine (sum_congr rfl fun j _ => ?_).trans ((sum_inner _ _ _).symm.trans (congrArg (⟪·, μ⟫_ℂ) e))
      rw [s.alt μ, inner_neg_right, ← hAdjoint, ← inner_neg_left, ← s.alt]] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((inner_self_eq_norm_sq (𝕜 := ℂ) μ).symm.trans this))
  replace mu := congrArg B mu
  simp only [map_sum, s.jac, map_zero] at mu
  refine ⟨fun c k => ?_, fun W k => ?_⟩
  · have a : ∀ j, B (g (x j)) (g c) = 0 := fun j => by rw [← G.1, k _ (xV j), map_zero]
    have a' : ∀ j, B (g (x j)) (σ (g c)) = 0 := fun j => bracket_star_eq_zero s adj (eq_zero_of_sum_inner_self (v := fun j => B (σ (g (x j))) (g c)) (by
      have := congrArg (fun T : End ℂ E => ⟪g c, T (g c)⟫_ℂ) mu
      simpa only [LinearMap.sum_apply, LinearMap.sub_apply, End.mul_apply, a, map_zero, sub_zero, inner_sum, hAdjoint,
        LinearMap.zero_apply, inner_zero_right] using this) j)
    have N : ∀ h, σ h = h → (∀ j, B (g (x j)) h = 0) → ∀ a ∈ M, a ∈ nonnegEigenspan (B (g' h)) ∧ (a ∈ nonnegEigenspan (B (-g' h)) → B (g' h) a = 0) :=
      fun h e z => by
        obtain ⟨b, l, p⟩ := exists_eigenbasis_of_fixed adj e
        refine s.key _ (top (e := fun i => g' (b i)) (l := l) (fun i => by rw [G', hRightInvApp, p i, map_smul]) fun v =>
          ⟨fun i => ⟪b i, g v⟫_ℂ, by simp only [← map_smul, ← map_sum, b.sum_repr', hLeftInvApp]⟩) ?_
        rw [← hx, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨0, le_rfl, by rw [s.bracket_eq_zero_symm (by rw [G', z, map_zero]), Complex.ofReal_zero, zero_smul]⟩
    have N' : ∀ h, σ h = h → (∀ j, B (g (x j)) h = 0) → IsAnnihilated B M (g' h) := fun h e z a m => s.bracket_eq_zero_symm ((N h e z a m).2 (by
      rw [← map_neg]
      exact (N (-h) (by rw [map_neg, e]) (fun j => by rw [map_neg, z, neg_zero]) a m).1))
    intro u m
    have n1 := N' (g c + σ (g c)) (by rw [map_add, star_star2 s adj, add_comm]) (fun j => by rw [map_add, a, a', add_zero]) u m
    have hNIApplied := N' (Complex.I • (g c - σ (g c))) (by rw [map_smulₛₗ, map_sub, star_star2 s adj, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
      (fun j => by rw [map_smul, map_sub, a, a', sub_zero, smul_zero]) u m
    simp only [map_add, map_smul, map_sub, hLeftInvApp, smul_eq_zero, Complex.I_ne_zero, false_or] at n1 hNIApplied
    linear_combination (norm := module) (2⁻¹ : ℂ) • n1 + (2⁻¹ : ℂ) • hNIApplied
  · simp only [adj] at mu
    obtain ⟨π, p, q⟩ := translateWitt mu (W.comap g') fun j w m => by
      rw [Submodule.mem_comap, ← G']; exact k _ (xV j) _ m
    refine ⟨LinearMap.ker (g' * π * g), LinearMap.IsProj.isCompl ⟨fun v => p.1 _, fun w m => ?_⟩, fun u m w z => ?_⟩
    · rw [End.mul_apply, End.mul_apply, p.2 _ (by rwa [Submodule.mem_comap, hLeftInvApp]), hLeftInvApp]
    · rw [← hx] at m
      refine Submodule.span_le (p := (LinearMap.ker (g' * π * g)).comap (B.flip w)) |>.2 ?_ m
      rintro _ ⟨j, rfl⟩
      show g' (π (g (B (x j) w))) = 0
      rw [G.1, q j _ (by rw [← hRightInvApp (π _), show g' (π (g w)) = 0 from z, map_zero]), map_zero]

omit s adj hM in
theorem invariant_of_adjoint {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] (c : InnerProductSpace.Core ℂ E) {B : E →ₗ[ℂ] End ℂ E}
    {M V : Submodule ℂ E} {σ : E →ₛₗ[starRingEnd ℂ] E} (s : LieAlgebraData B M V) (adj : ∀ a u v, c.inner (B (σ a) u) v = c.inner u (B a v))
    (hM : ∀ a ∈ M, σ a ∈ M) : CompleteReducibility B M V := by
  let _ : NormedAddCommGroup E := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ E := .ofCore c.toCore
  exact completeReducibility s (fun a => (LinearMap.eq_adjoint_iff _ _).2 (adj a)) hM

end PureShimura2.baseMultiplicity.CoordinatePair
