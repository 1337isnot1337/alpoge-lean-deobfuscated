/- Reading edition
Characterizes the finite tests for an embedded certificate and recovers them from theta
interpolation, standardness and the two arithmetic conditions.
-/

import P.Periods.P.PadicThetaBalanceAndTorsionFixing
import P.Periods.S.SubalgebraInertiaCriteria
import P.Periods.M.MinorRankSpanCharacterization
import P.Periods.T.ThetaTableRealizationAtDividingLevels
import P.Periods.E.ExplicitPeriodEncodingSearch

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : Reduction2 f →+* AlgebraicClosureRat) (ζ : Reduction2 f)
  (y : BoundedCoordinatePair (Fin g) (certificateDenominator g k) → Reduction2 f) (c : Finset (BoundedCoordinatePair (Fin g) k))
  (v : Fin m → BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) → Reduction2 f) (o : Fin m → Reduction2 f)
  (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → Reduction2 f)

noncomputable def certificateOfLists : HasCertificate g k m where
  classes := c
  table l b := φ (certificateTableEntry k ζ y l b)
  thetaNullValue b := φ (certificateTableEntry k ζ y (0 : BoundedCoordinatePair (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  forms2 := List.ofFn fun i => φ ∘ F i

private theorem span_range_ite_zero_eq_span_image {ι W : Type} [AddCommGroup W] [Module AlgebraicClosureRat W] (p : ι →
    Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span AlgebraicClosureRat (Set.range fun i => if p i then u i else 0) = Submodule.span AlgebraicClosureRat
      (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

private theorem norm_dominated_ite_iff_image {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔
    q i) {z : ι →
    Reduction2 f} {δ u : AlgebraicClosureRat} :
    IsNormDominatedAwayFrom δ u (Set.range fun i => φ (if p i then z i else 0)) ↔
      IsNormDominatedAwayFrom δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ =>
    ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

private theorem torsion_pair_index_injective {r : ℕ} :
    Function.Injective (torsionPairIndex (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans
    finProdFinEquiv).injective

private theorem congr_imp_iff_forall_scaled_shift {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (CompatibleOrder (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [congr_iff_exists_smul_shift, forall_exists_index, smul_add, mul_smul]

private theorem table_entry_eq_origin_of_lift_zero {r t : ℕ} {l : BoundedCoordinatePair (Fin g) t} (hl : integerRepresentatives l = 0)
    (b : BoundedCoordinatePair (Fin g) r) :
    certificateTableEntry k ζ y l b = certificateTableEntry k ζ y (0 : BoundedCoordinatePair (Fin g) 1) b := by
  rw [certificateTableEntry, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (Reduction2 f)} (h : IsChartCover Z φ) {K : AlgebraicIntermediateField2}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → Reduction2 f} (hκ : ∀ i, φ (κ i) = β i) {δ : Reduction2 f}
    (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem certificate_tests_iff (k₀ : k ≠ 0) {C : HasCertificate g k m} (e : C = certificateOfLists φ ζ y c v o F) :
    VanishesOnIdeal k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, integerRepresentatives a = 0) ∧ ThetaInterpolationCriterion ζ y) ∧
      Submodule.span AlgebraicClosureRat (Set.range C.value) = Submodule.span AlgebraicClosureRat ((fun b l =>
        C.table l b) '' {b | C.admitsExpansions b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔
        u ∈ Submodule.span AlgebraicClosureRat {Q | Q ∈ C.forms2}) ∧
      (∀ l, integerRepresentatives l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.GoodReductionAwayFrom K (2 * φ δ) ∧
        C.ThreeTorsionConditions K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by
    rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀)
      ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * certificateDenominator g k) := ⟨by
    unfold certificateDenominator relationDegree2
    positivity⟩
  refine and_congr .rfl (and_congr ((minor_ranks_iff_mapped_spans_eq h.injective).trans (Eq.congr_right ?_))
    (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← span_range_ite_zero_eq_span_image]
    refine congrArg (Submodule.span AlgebraicClosureRat <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((orthogonal_ranks_iff_span_eq_kernel h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [certificateOfLists, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.scaled_div_iff_norm_dominated torsion_pair_index_injective (ne _) (it _),
    h.ratioInvariant_iff_inertiaFixed hκ (ne _) (it _), mul,
    norm_dominated_ite_iff_image φ fun _ => congr_iff_exists_smul_shift, congr_imp_iff_forall_scaled_shift]
  simp only [congr_iff_exists_smul_shift, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.dist_reduction_is_little_o, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [certificateOfLists, table_entry_eq_origin_of_lift_zero ζ y hl] using b
  · simpa only [certificateOfLists,
      table_entry_eq_origin_of_lift_zero ζ y (l := (0 : BoundedCoordinatePair _ (16 * k * certificateDenominator g k))) rfl] using
      b.dist_reduction_is_little_o 0 rfl

theorem VanishesOnIdeal.valid (a : VanishesOnIdeal k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (independence : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (exists_bad_primes : ∀ z ∈ K,
      InertiaFixesTorsionAbove ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (certificateOfLists φ ζ y c v o F).IsStandard K ν ∧ (certificateOfLists φ ζ y c v o F).GoodReductionAwayFrom K (2 * φ δ) ∧
      (certificateOfLists φ ζ y c v o F).ThreeTorsionConditions K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, coeffs_eq_zero, kernel, origin, two, three⟩ := (certificate_tests_iff h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.is_theta_value_table (theta_level_le_certificate_denom g (by omega)) (Dvd.dvd.mul_right (by
    omega) _)
    (dvd_mul_right _ _) h.injective, coeffs_eq_zero, kernel,
      ⟨independence.1, List.forall_mem_ofFn_iff.2 independence.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp =>
      two.dist_reduction_is_little_o a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => exists_bad_primes z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [table_entry_eq_origin_of_lift_zero ζ y hl, certificateTableEntry, certificateTableEntry, e, smul_smul]
  congr 2
  rw [certificateDenominator, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by
    decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem tests_of_valid_certificate (null : ThetaInterpolationCriterion ζ y) (valid : (certificateOfLists φ ζ y c v o F).IsStandard K ν)
    (two : (certificateOfLists φ ζ y c v o F).GoodReductionAwayFrom K (2 * φ δ))
      (three : (certificateOfLists φ ζ y c v o F).ThreeTorsionConditions K (3 * φ δ)) :
    VanishesOnIdeal k ζ y Z κ δ c v o F := by
  exact (certificate_tests_iff h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.coeffs_eq_zero,
    valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end PeriodLatticeRealization.PeriodEncodingEnumeration
