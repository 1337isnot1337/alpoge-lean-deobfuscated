/- Reading edition
Combines disjoint prime contributions and an infinite-place estimate through ultrafilter
limits to bound the sum of depth-weighted local defects by the global degree defect.
-/

module

public import P.Auxiliary.S.SquarefreeReductionToPrimes
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory
open MetricCone

theorem DegreeTheory.boxDegreeDefect_le_sub_local_sums {A : ArithmeticModel} (d : DegreeTheory A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).volume3 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y ρ) (hz : LocalModels.IsIntegerStep z ρ) :
    d.boxDegreeDefect y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := grid_bounded_one_iff_integer_step.2 hy
  have hZAux := grid_bounded_one_iff_integer_step.2 hz
  have part := (d.summable_log_mul_map_vector one_pos compatibility_of_successive_data hFixedPair my hZAux).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.map_vector_nonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.local_b_add_sub_defect_le one_pos compatibility_of_successive_data hFixedPair my hZAux ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace EffectiveMixedShimuraModelForm

def Place2.primeDivisors : Place2 → ℕ → Finset Nat.Primes
  | .fin u, i => FinitePlace2.supportFunction (u i)
  | .inf _, _ => ∅
def Place2.finiteWeight : Place2 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem Place2.IsCoprime2.disjoint_primeDivisors {R : GrowthScale} : ∀ {𝔭 𝔮 : Place2}, 𝔭.IsCoprime2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.primeDivisors i) (𝔮.primeDivisors i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (FinitePlace2.mem_primeSupport_iff.1 h₁) (FinitePlace2.mem_primeSupport_iff.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem exists_zero_volume_local_limit : ∀ {𝔭 : Place2}, 𝔭.withinBounds R → ∀ p : (S.stageFactor 𝔭).B, ∃ n : S.LocalSequence,
    (∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.DegreeCompatible y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.primeDivisors i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finiteWeight * (𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finite_stage_factor_spec h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [Place2.finiteWeight, one_mul]
    exact S.tendsto_div_lam_sq_J h ((S.finite_stage_factor_spec h).weighted_sum_tendsto x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => ImportedChain.o, fun _ ℓ => (S.A.pl ℓ).height_origin, fun x y _ => by simp [Place2.primeDivisors, Place2.finiteWeight]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem defect_bound_limit_nonneg (hy : S.DegreeCompatible y x.1) (hy' : S.DegreeCompatible y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, LocalModels.IsIntegerStep (y i) (c * S.lam i)) (boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.boxDegreeDefect (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendsto_scale_atTop
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.eventually_one_le_lam_and_J] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (grid_bounded_one_iff_integer_step.2 (int i))
    (grid_bounded_one_iff_integer_step.2 (boundedBy_dual i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hScaledLogBound := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem infinite_defect_le_limit {𝔭 : Place2} (h : 𝔭.withinBounds R) {u} (hu : 𝔭 = .inf u) (p : (S.stageFactor 𝔭).B)
    (hy : S.DegreeCompatible y x.1) (hy' : S.DegreeCompatible y' z.1)
    (int : ∀ i, LocalModels.IsIntegerStep (y i) (c * S.lam i)) (boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.boxDegreeDefect (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.stageFactor 𝔭).busemannSlope x p + (S.stageFactor 𝔭).busemannSlope z p - (S.stageFactor 𝔭).busemannSlope (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' hLtEPrime => ?_
  have ev := (S.tendsto_div_lam_sq_log h hd he).eventually_lt_const hLtEPrime
  subst hu
  have col := (S.infinite_stage_factor_spec h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.eventually_log_pos, S.eventually_one_le_lam_and_J] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, boundedBy_dual i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sum_le_add_finite_weighted_sum {ι : Type} [Fintype ι] {𝔭 : ι → Place2} (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finiteWeight * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, Place2.finiteWeight, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').IsCoprime2 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [Place2.finiteWeight, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [Place2.finiteWeight, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → Place2} (h : ∀ a, (𝔭 a).withinBounds R)
  (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) (p : ∀ a, (S.stageFactor (𝔭 a)).B)
include h hd

theorem sum_weighted_defects_le_of_bounded {a₀ : ℝ≥0} (hx : x ∈ S.boundedStepPoints a₀) (hz : z ∈ S.boundedStepPoints a₀) :
    ∑ a, (𝔭 a).depth R * ((S.stageFactor _).busemannSlope x (p a) + (S.stageFactor _).busemannSlope z (p a) - (S.stageFactor _).busemannSlope (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := exists_rep_integer_step hx hc
  obtain ⟨y', hy', ht', boundedBy_dual⟩ := exists_rep_integer_step hz hc
  have hw : S.DegreeCompatible (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n volume3 lim using fun a => S.exists_zero_volume_local_limit (h a) (p a)
  have hEventuallyDisjointPrimes : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).primeDivisors i) ((𝔭 a').primeDivisors i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).disjoint_primeDivisors
  have hE := hEventuallyDisjointPrimes.mono fun i hi =>
    S.d.boxDegreeDefect_le_sub_local_sums hi (fun a => n a i) (fun a => volume3 a i) (hy.1.fin i) (hy'.1.fin i) (int i) (boundedBy_dual i)
  have he := ((((IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).1.add (IsAdmissibleExtension.tendsto_height_and_nonneg hy'.1).1).sub (IsAdmissibleExtension.tendsto_height_and_nonneg hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sum_le_add_finite_weighted_sum hd _ (defect_bound_limit_nonneg hy hy' (Nat.le_add_left _ _) int boundedBy_dual hE he)
    fun a u ha => infinite_defect_le_limit (h a) ha (p a) hy hy' int boundedBy_dual hE he
  linarith [S.D_le_ht hw]

theorem sum_weighted_defects_le (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.stageFactor _).busemannSlope x (p a) + (S.stageFactor _).busemannSlope z (p a) - (S.stageFactor _).busemannSlope (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.truncate2 A x ⊞ S.truncate2 A z) atTop (𝓝 (x ⊞ z)) :=
    (GramCone.continuous_box.tendsto (x, z)).comp (f := fun A => (S.truncate2 A x, S.truncate2 A z))
      ((S.tendsto_truncate2 x).prodMk_nhds (S.tendsto_truncate2 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.additionLawsExistIff (h a)).tendsto_pairing2 (S.tendsto_truncate2 x) (tendsto_const_nhds (x := p a))).add
      ((S.additionLawsExistIff (h a)).tendsto_pairing2 (S.tendsto_truncate2 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.additionLawsExistIff (h a)).tendsto_pairing2 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuous_D _ r hr)] with A hA
  linarith [sum_weighted_defects_le_of_bounded h hd p (truncate_mem A x) (truncate_mem A z), S.D_truncate_le2 A x, S.D_truncate_le2 A z]

end FinitePlace2
end EffectiveMixedShimuraModelForm
end AuxiliaryTheory
