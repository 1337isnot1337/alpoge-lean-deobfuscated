/- Reading edition
Over an infinite perfect field of characteristic p, use truncations and Frobenius roots to
pass step membership to fibre limits for closed families stable under the finite construction.
-/

module

public import P.PrimeCoordinates.S.SupportFiberLimitProperties
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances
import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.SupportFiberApproximation
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section FiltrationConfiguration
variable (p : ℕ) [Fact p.Prime]

theorem prime_pow_nnreal_ne_zero (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_prime_pow_atTop : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def rescaledTrunc (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • normalizeTrunc (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem smul_rescaledTrunc (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • rescaledTrunc p f z = normalizeTrunc (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (prime_pow_nnreal_ne_zero p f) _

theorem isIntegerStep_smul_rescaledTrunc (f : ℕ) (z : M.F) : IsIntegerStep ((p : ℝ≥0) ^ f • rescaledTrunc p f z) (p ^ f * f) :=
  smul_rescaledTrunc p f z ▸ boundedBy_rounded_truncation _ _

theorem dist_rescaledTrunc_le (f : ℕ) (z : M.F) : dist (rescaledTrunc p f z) z ≤ √M.mass2 / p ^ f + dist z (z.truncate2 f) := by
  have round : dist (rescaledTrunc p f z) (z.truncate2 f) ≤ √M.mass2 / p ^ f := by
    have hFiltrationEstimate := Filtration2.dist_discretize_le (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.truncate2 f)
    conv_lhs => rw [← inv_smul_smul₀ (prime_pow_nnreal_ne_zero p f) (z.truncate2 f)]
    rw [rescaledTrunc, MetricCone.dist_smul_smul, normalizeTrunc, Nat.cast_mul, Nat.cast_pow,
        Filtration2.truncate_smul (prime_pow_nnreal_ne_zero p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact hFiltrationEstimate.trans_eq (one_mul _)
  linarith [dist_triangle_right (rescaledTrunc p f z) z (z.truncate2 f)]

theorem tendsto_rescaled_truncation (z : M.F) : Tendsto (fun f => rescaledTrunc p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_rescaledTrunc_le p f z) ?_)
  simpa using ((tendsto_prime_pow_atTop p).const_div_atTop √M.mass2).add (Filtration2.tendsto_dist_truncate z)

theorem rescaledTrunc_step_mem {𝒟 : Set (UnitSubobject M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (rescaledTrunc p f z).step a ∈ 𝒟 := by
  rw [rescaledTrunc, Filtration2.smul_step_of_ne_zero (inv_ne_zero (prime_pow_nnreal_ne_zero p f)), normalizeTrunc,
      Filtration2.step_discretize, Filtration2.step_truncate,
    Filtration2.smul_step_of_ne_zero (prime_pow_nnreal_ne_zero p f)]
  split_ifs
  exacts [top, hz _, bot]
end FiltrationConfiguration

section Node
omit [Field K]
def enumeratedNode (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem nodeIndex_mem (N : Finset (OnePoint K)) (v : Fin N.card) : enumeratedNode N v ∈ N := (N.equivFin.symm v).2

theorem exists_nodeIndex_eq {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, enumeratedNode N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [enumeratedNode]⟩

theorem sum_nodeIndex {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (enumeratedNode N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem chart_first_row_cross_products_ne2 {a b : OnePoint K} (h : a ≠ b) :
    chartMatrix a 0 0 * chartMatrix b 0 1 ≠ chartMatrix a 0 1 * chartMatrix b 0 0 := by
  cases a <;> cases b <;> simp_all [chartMatrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure RepresentsScaledFiber (f : ℕ) (y : OnePoint K → UnitFiltration M) (D : Data2 M N.card) : Prop where
  g : D.g = fun v => chartMatrix (invFrobenius p f (enumeratedNode N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (enumeratedNode N v)
  fib : ∀ s, D.supportFiltration.eval2 (point2 (invFrobenius p f s)) = (p : ℝ≥0) ^ f • supportFiberLimit p N y s

theorem exists_rep_of_scaled_integer_steps (f : ℕ) {y : OnePoint K → UnitFiltration M} (hy : ∀ v ∈ N, ∃ R,
    IsIntegerStep ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, RepresentsScaledFiber p N f y D := by
  classical
  choose R hR using fun v => hy _ (nodeIndex_mem N v)
  have inj : Function.Injective fun v => invFrobenius p f (enumeratedNode N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((FrobeniusData.ofCharP K p).up_down2 f) h))
  let D : Data2 M N.card :=
    { g v := chartMatrix (invFrobenius p f (enumeratedNode N v))
      det v := by rw [det_chartMatrix]; exact one_ne_zero
      pairwise_first_rows_independent _ _ h := chart_first_row_cross_products_ne2 (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (enumeratedNode N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← supportFiberLimit_frobenius p N y s f]
  refine (supportFiberLimit_eq_filtration p _ _ _ D (fun v => invFrobenius p f (enumeratedNode N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (chart_first_coord_eq_zero_iff _ _).2 rfl) fun v => by rw [FrobeniusData.up_down2]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := exists_nodeIndex_eq hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (nodeIndex_mem N v)

theorem exists_rescaledTrunc_representation (f : ℕ) (z : OnePoint K → UnitFiltration M) : ∃ D,
    RepresentsScaledFiber p N f (fun v => rescaledTrunc p f (z v)) D :=
  exists_rep_of_scaled_integer_steps p N f fun v _ => ⟨_, isIntegerStep_smul_rescaledTrunc p f (z v)⟩

theorem tendsto_supportFiberLimit2 {y : ℕ → OnePoint K → UnitFiltration M} {z : OnePoint K → UnitFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => supportFiberLimit p N (y f) s) atTop (𝓝 (supportFiberLimit p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_supportFiberLimit_le p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v hVMem => tendsto_iff_dist_tendsto_zero.1 (h v hVMem)

theorem tendsto_rescaledTrunc_support_fiber (z : OnePoint K → UnitFiltration M) (s : OnePoint K) :
    Tendsto (fun f => supportFiberLimit p N (fun v => rescaledTrunc p f (z v)) s) atTop (𝓝 (supportFiberLimit p N z s)) :=
  tendsto_supportFiberLimit2 p N (fun v _ => tendsto_rescaled_truncation p (z v)) s

theorem supportFiberLimit_step_mem {𝒟 : Set (UnitSubobject M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : ValuedLattice.valClosure 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data2 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.supportFiltration.eval2 q).step a ∈ 𝒟)
    {z : OnePoint K → UnitFiltration M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (supportFiberLimit p N z s).step a ∈ 𝒟 := by
  refine (Filtration2.isClosed_steps_mem closed).mem_of_tendsto (tendsto_rescaledTrunc_support_fiber p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := exists_rescaledTrunc_representation p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, Filtration2.smul_step_of_ne_zero (prime_pow_nnreal_ne_zero p f)]
    exact rescaledTrunc_step_mem p top bot (hz _ (nodeIndex_mem N v)) f _
  rw [← inv_smul_smul₀ (prime_pow_nnreal_ne_zero p f) (supportFiberLimit p N _ s), ← hD.fib,
      Filtration2.smul_step_of_ne_zero (inv_ne_zero (prime_pow_nnreal_ne_zero p f))]
  exact fib D steps _ (pointToModel_ne_zero _) _
end AuxiliaryTheory.PrimeCoordinates.SupportFiberApproximation
