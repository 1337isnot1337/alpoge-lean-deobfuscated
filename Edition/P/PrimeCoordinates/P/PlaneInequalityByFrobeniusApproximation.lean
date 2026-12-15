/- Reading edition
Uses Frobenius rescaling, rounded truncations, and continuity to extend a squared norm
inequality for bounded integer filtrations to arbitrary filtration data.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData
public import P.Auxiliary.P.ProjectiveFiltrationGradedJets
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit
public import P.PrimeCoordinates.P.ProjectiveLineFirstMoments
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace BinaryProjectiveTriple
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem gram_support_fiber_opposite_eq_sum {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (s : OnePoint K) : pairing2 (supportFiberLimit p N z s) n' = ∑ v ∈ N, pairing2 (z v) n' := by
  have sum : ∑ v ∈ N, pairing2 (z v) n + ∑ v ∈ N, pairing2 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hv => (hn.compatible_iff_inner_add_eq_zero _).1 (hk v hv)
  linarith [sum_gram_le_supportFiberLimit p N z s n, sum_gram_le_supportFiberLimit p N z s n', hn.inner_add_inner_nonpos (supportFiberLimit p N z s)]

theorem sq_norm_shifted_support_fiber_eq {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    norm2 (supportFiberLimit p N z s ⊞₂ a • n') ^ 2 = norm2 (supportFiberLimit p N z s' ⊞₂ a • n') ^ 2 := by
  rw [normOf_box_sq, normOf_box_sq, inner_smul_right2, inner_smul_right2, gram_support_fiber_opposite_eq_sum hn hk, gram_support_fiber_opposite_eq_sum hn hk,
    norm_supportFiberLimit_indep p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem continuous_sq_norm2 {X : Type*} [MetricSpace X] [MetricCone X] : Continuous fun x : X => norm2 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem continuous_projective_support_limit (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => projectiveLimit p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (projective_limit_condition p N z').dist_le2 (projective_limit_condition p N z)) ?_
  simpa using lim.tendsto z

theorem continuous_genericFiber (s : OnePoint K) : Continuous fun ξ : FrobeniusProjectiveFiltration p M => ξ.eval2 s :=
  (LipschitzWith.mk_one fun ξ η => ProjectiveFiltration.dist_genericFiber_le ξ η s).continuous

theorem continuous_graded_jet_space (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) : Continuous fun ξ : FrobeniusProjectiveFiltration p M => ξ.gradedJetSpace f s c :=
  (LipschitzWith.mk_one fun ξ η => ProjectiveFiltration.dist_gradedJetSpace_le ξ η f s c).continuous

theorem continuous_support_fiber_limit (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => supportFiberLimit p N z s := by
  simp only [← generic_fiber_projective_limit]
  exact (continuous_genericFiber s).comp (continuous_projective_support_limit N)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuous_prime_field_extension [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => extendProjectiveFamily p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]

def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j)) ^ 2 + ∑ a, ∑ b, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily z a b)) ^ 2 -
    p * (norm2 z₀ ^ 2 + ∑ j, ∑ a, norm2 (z j a) ^ 2)

def rowJet (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) z j)).gradedJetSpace f OnePoint.infty c

def rhs (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  norm2 (supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p (rowJet f c z)) s ⊞₂ (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z') ^ 2

theorem continuous_row_support_limit (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j) :=
  (continuous_projective_support_limit _).comp (continuous_prime_field_extension fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem continuous_line_support_limit (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily z a b) :=
  (continuous_projective_support_limit _).comp (continuous_prime_field_extension fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem continuous_lhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_sq_norm2.comp (continuous_row_support_limit z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_sq_norm2.comp (continuous_line_support_limit a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      continuous_sq_norm2.comp (continuous_apply_apply j a))))

theorem continuous_rhs (f : ℕ) (c : CellDecomposition M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p (rowJet f c z)) s := (continuous_support_fiber_limit _ s).comp
    (continuous_prime_field_extension fun j => (continuous_graded_jet_space f _ c).comp (continuous_row_support_limit _ j))
  have box := continuous_box.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z')))
  exact continuous_sq_norm2.comp box

theorem rhs_independent_of_point (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact sq_norm_shifted_support_fiber_eq c.of_equiv2 (fun v _ => ProjectiveFiltration.gradedJetSpace_cancels _ f _ c) _ s s'

section GridBounded
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) (e : ℕ)
include hy

theorem scaled_fiber_eq_truncated_fiber (s : OnePoint K) : supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) s =
    ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R (exists_root_of_pow_eq p e s) := by
  have hQ : (FrobeniusData.iterateFrobenius2 K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((FrobeniusData.iterateFrobenius2 K p).qpow_pos e).ne'
  have fr := supportFiberLimit_prime_smul p (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, extendProjectiveFamily, smul_inv_smul₀ ne] at fr
  rw [← supportFiberLimit_eq_truncated p _ (extendProjectiveFamily p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem scaled_limit_eq_generated_filtration : projectiveLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) =
    ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) e :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by rw [generic_fiber_projective_limit, scaled_fiber_eq_truncated_fiber hy, ProjectiveFiltration.eval_smul_of_ne_zero]; rfl

theorem norm_scaled_limit_eq_truncated_norm : norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t)) =
    ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ * norm2 (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R OnePoint.infty) := by
  rw [norm_projective_limit_eq_fiber p _ _ OnePoint.infty, scaled_fiber_eq_truncated_fiber hy, normOf_smul]
  rfl
end GridBounded

omit [Algebra (ZMod p) K] in
theorem graded_jet_space_add_level {Λ : FrobeniusData K} (ξ : ProjectiveFiltration Λ M) (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (i : ℕ) (c' : CellDecomposition M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.gradedJetSpace (f + i) s c' = ξ.gradedJetSpace f s c := by
  induction i generalizing c' with
  | zero => exact ξ.gradedJetSpace_translate f s c c' 0 (by simpa [FrobeniusData.Q] using hz) (by simpa [FrobeniusData.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, FrobeniusData.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.gradedJetSpace_succ_smul (f + i)]
    refine ξ.gradedJetSpace_translate _ s _ c' 0 ?_ ?_
    · simpa [CellDecomposition.smul, step] using hz
    · simpa [CellDecomposition.smul, step] using hz'

section ProjectivePlaneFiltrationData
variable {f i : ℕ} {c : CellDecomposition M} {P : ProjectivePlaneFiltrationData p M} (hz : P.c.z = (FrobeniusData.iterateFrobenius2 K p).Q i • c.z)
  (hz' : P.c.z' = (FrobeniusData.iterateFrobenius2 K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem inv_frobenius_scale_add (f i : ℕ) (x : M.F) :
    ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • x = ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (FrobeniusData.iterateFrobenius2 K p).Q i • x := by
  rw [smul_smul, show (FrobeniusData.iterateFrobenius2 K p).Q (f + i) = (FrobeniusData.iterateFrobenius2 K p).Q f * (FrobeniusData.iterateFrobenius2 K p).Q i by
    simp [FrobeniusData.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((FrobeniusData.iterateFrobenius2 K p).qpow_pos i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem row_data_smul (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    parallelLineFamily (t • z₀) (fun j a => t • z j a) j = extendProjectiveFamily p fun u => t • u.elim z₀ (z j) :=
  congrArg (extendProjectiveFamily p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem line_data_smul (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    incidentLineFamily (fun j a => t • z j a) a b = extendProjectiveFamily p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (extendProjectiveFamily p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem row_data_integer_step (P : ProjectivePlaneFiltrationData p M) (j t : OnePoint (ZMod p)) : IsIntegerStep (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem lhs_scaled_integer_data : lhs (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) =
    (((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, norm2 (P.parallelLineFiber j) ^ 2 + ∑ a, ∑ b, norm2 (P.incidentLineFiber a b) ^ 2 -
      p * (norm2 P.c.z ^ 2 + ∑ j, ∑ a, norm2 (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (norm2 <| projectiveLimit p (primeFieldProjectivePoints p K) ·) (row_data_smul _ P.c.z P.z j)).trans
    (norm_scaled_limit_eq_truncated_norm (row_data_integer_step P j) (f + i))
  have off := fun a b => (congrArg (norm2 <| projectiveLimit p (primeFieldProjectivePoints p K) ·) (line_data_smul _ P.z a b)).trans
    (norm_scaled_limit_eq_truncated_norm (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [inv_frobenius_scale_add f i, ← hz, lhs]
  simp only [star, off, normOf_smul, mul_pow, ← Finset.mul_sum, ProjectivePlaneFiltrationData.parallelLineFiber, ProjectivePlaneFiltrationData.incidentLineFiber]
  simp only [parallelLineFamily, incidentLineFamily, NNReal.coe_inv]
  ring

include hz hz' in
theorem row_jet_scaled_integer_data (j : OnePoint (ZMod p)) : rowJet f c (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.H j := by
  rw [rowJet, inv_frobenius_scale_add f i, ← hz, row_data_smul, scaled_limit_eq_generated_filtration (row_data_integer_step P j), ProjectiveFiltration.gradedJetSpace_smul,
    ← graded_jet_space_add_level _ f _ c i P.c hz hz', SaturatedFiltration.gradedJetSpace_generatedFiltration]
  rfl

include hz hz' in
theorem rhs_scaled_integer_data_infty (hH : ∀ j, IsIntegerStep (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * norm2 P.signedCoordinateSum ^ 2 := by
  rw [rhs, funext (row_jet_scaled_integer_data hz hz'), scaled_fiber_eq_truncated_fiber hH, inv_frobenius_scale_add f i, ← hz', smul_comm, ← smul_box, normOf_smul, mul_pow]
  rfl
end ProjectivePlaneFiltrationData

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_rescaled_normalize_trunc (f A : ℕ) (x : M.F) : Tendsto (fun i => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ •
    normalizeTrunc (p ^ (f + i) * (A + i)) ((FrobeniusData.iterateFrobenius2 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.truncate2 (A + i : ℕ))) atTop (𝓝 0) :=
    (Filtration2.tendsto_dist_truncate x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have hTendstoZero : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.mass2) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.mass2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using hTendstoZero.add clip))
  have ne := ((FrobeniusData.iterateFrobenius2 K p).qpow_pos (f + i)).ne'
  have round := Filtration2.dist_discretize_le (θ := 0) one_pos ((FrobeniusData.iterateFrobenius2 K p).Q (f + i) • x.truncate2 (A + i : ℕ))
  refine (dist_triangle _ (x.truncate2 (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [normalizeTrunc, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (FrobeniusData.iterateFrobenius2 K p).Q (f + i) from rfl, Filtration2.truncate_smul ne,
    ← inv_smul_smul₀ ne (x.truncate2 (A + i : ℕ)), MetricCone.dist_smul_smul, inv_smul_smul₀ ne, dist_comm]
  simp only [FrobeniusData.Q, FrobeniusData.iterateFrobenius2, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

def approx (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : ProjectivePlaneFiltrationData p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).of_equiv2,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := normalizeTrunc (p ^ (f + i) * (c.R + i)) ((FrobeniusData.iterateFrobenius2 K p).Q (f + i) • z j a)
  int _ _ := boundedBy_rounded_truncation _ _

theorem lhs_le_rhs_of_integer_bound (count : ∀ P : ProjectivePlaneFiltrationData p M, ∑ j, norm2 (P.parallelLineFiber j) ^ 2 + ∑ a, ∑ b, norm2 (P.incidentLineFiber a b) ^ 2 -
      p * (norm2 P.c.z ^ 2 + ∑ j, ∑ a, norm2 (P.z j a) ^ 2) ≤ norm2 P.signedCoordinateSum ^ 2)
    (hH : ∀ (P : ProjectivePlaneFiltrationData p M) j, IsIntegerStep (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have lim : Tendsto (fun i j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_rescaled_normalize_trunc f c.R (z j a)
  rw [rhs_independent_of_point f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((continuous_lhs _).tendsto z).comp lim)
    (((continuous_rhs f c _).tendsto z).comp lim) fun i => ?_
  refine ((lhs_scaled_integer_data (P := approx f c z i) rfl).trans_le ?_).trans_eq (rhs_scaled_integer_data_infty rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end BinaryProjectiveTriple
end AuxiliaryTheory.PrimeCoordinates
