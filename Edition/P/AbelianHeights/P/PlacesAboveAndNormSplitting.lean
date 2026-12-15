/- Reading edition
Constructs places above and below a given finite place, relates their orders, norms and
ramification data, and proves that ideal norms split over places.
-/

module
public import P.AbelianHeights.P.PlaceOrderArithmetic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
open NumberField IsDedekindDomain Module FractionalIdeal
open scoped nonZeroDivisors

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

def placeAbove (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) : HeightOneSpectrum (𝓞 L') where
  asIdeal := q.1
  isPrime := q.2.1
  ne_bot := by
    haveI := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot q.1

def placeBelow2 (w' : HeightOneSpectrum (𝓞 L')) : HeightOneSpectrum (𝓞 L) where
  asIdeal := w'.asIdeal.under (𝓞 L)
  isPrime := inferInstance
  ne_bot := fun h => w'.ne_bot (Ideal.eq_bot_of_under_eq_bot h)

theorem placeBelow_placeAbove (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    placeBelow2 (placeAbove w q) = w := by
  haveI := q.2.2
  exact HeightOneSpectrum.ext (Ideal.LiesOver.over (P := q.1) (p := w.asIdeal)).symm

theorem placeOrder_placeAbove (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) (c : L) :
    placeOrder2 (placeAbove w q) (algebraMap L L' c) = (q.1.ramificationIdx (𝓞 L) : ℤ) * placeOrder2 w c := by
  haveI := q.2.2
  haveI := q.2.1
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : (placeAbove w q).asIdeal.LiesOver w.asIdeal := q.2.2
  have h := HeightOneSpectrum.valuation_liesOver L' w (placeAbove w q) c
  unfold placeOrder2
  rw [← h, WithZero.log_pow, nsmul_eq_mul, show (placeAbove w q).asIdeal = q.1 from rfl,
    Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal q.1 w.ne_bot]
  ring

theorem isAbovePlace_placeAbove (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    IsAbovePlace2 w (placeAbove w q) := by
  haveI := q.2.1
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have he : 0 < (q.1.ramificationIdx (𝓞 L) : ℤ) := by exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_order_pos2 _ ((_root_.map_ne_zero _).2 hc), valuation_lt_one_iff_order_pos2 _ hc, placeOrder_placeAbove]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith
  · intro h
    positivity

theorem absNorm_placeAbove (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    (Ideal.absNorm (placeAbove w q).asIdeal : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ q.1.inertiaDeg (𝓞 L) := by
  haveI := q.2.1
  haveI := q.2.2
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have h := Ideal.absNorm_pow_inertiaDeg (p := w.asIdeal) (q := q.1)
  change (Ideal.absNorm q.1 : ℝ) = _
  rw [← h]
  push_cast
  rfl

theorem log_absNorm_eq_sum_count {I : FractionalIdeal (𝓞 L')⁰ L'} (hI : I ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 L')))
    (hT : ∀ v, count L' v I ≠ 0 → v ∈ T) :
    Real.log (absNorm I : ℝ) = ∑ v ∈ T, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hfac := finprod_heightOneSpectrum_factorization' (K := L') hI
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 L') =>
      (v.asIdeal : FractionalIdeal (𝓞 L')⁰ L') ^ count L' v I) ⊆ T := by
    intro v hWitness
    by_contra hCountNe
    exact hWitness (by dsimp only; rw [show count L' v I = 0 from by_contra fun h => hCountNe (hT v h), zpow_zero])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hfac
  conv_lhs => rw [← hfac]
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  · intro v _
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
    exact zpow_ne_zero _ (Nat.cast_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem absNorm_splits_over_places : AbsNormSplitsOverPlaces := by
  intro L L' _ _ _ _ _ I hI0
  classical
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : ∀ w : HeightOneSpectrum (𝓞 L), Fintype (w.asIdeal.primesOver (𝓞 L')) := fun w => Fintype.ofFinite _
  let ratio : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.primesOver (𝓞 L') → ℝ := fun w q =>
    (count L' (placeAbove w q) I : ℝ) / (q.1.ramificationIdx (𝓞 L) : ℝ)
  choose selectionMatrix hRep using fun w : HeightOneSpectrum (𝓞 L) =>
    Finset.exists_max_image Finset.univ (ratio w) Finset.univ_nonempty
  set T := (Filter.eventually_cofinite.1 (finite_factors (K := L') I)).toFinset with hTDef
  have hT : ∀ v, count L' v I ≠ 0 → v ∈ T := fun v h => by simpa [T] using h
  set U := T.image (placeBelow2 (L := L))
  have hRatio : ∀ w q, localNormContribution w (placeAbove w q) I = ratio w q * Real.log (Ideal.absNorm w.asIdeal) := by
    intro w q
    have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
      haveI := q.2.1
      exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
    have hP : (0 : ℝ) < placeOrder2 w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast placeOrder_absNorm_pos w
    unfold localNormContribution
    rw [placeOrder_placeAbove]
    push_cast
    simp only [ratio]
    field_simp
  have hZeroOut : ∀ w, w ∉ U → localNormContribution w (placeAbove w (selectionMatrix w)) I = 0 := by
    intro w hw
    rw [hRatio]
    have h0 : count L' (placeAbove w (selectionMatrix w)) I = 0 := by
      by_contra h
      exact hw (Finset.mem_image.2 ⟨_, hT _ h, placeBelow_placeAbove w _⟩)
    simp [ratio, h0]
  have hsupp : Function.support (fun w => localNormContribution w (placeAbove w (selectionMatrix w)) I) ⊆ U := fun w hw => by
    by_contra h
    exact hw (hZeroOut w h)
  refine ⟨fun w => placeAbove w (selectionMatrix w), fun w => isAbovePlace_placeAbove w _, U.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, log_absNorm_eq_sum_count hI0 T hT,
    ← Finset.sum_fiberwise_of_maps_to (g := placeBelow2 (L := L)) (t := U) (fun v hWitness => Finset.mem_image_of_mem _ hWitness)]
  have hd : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  have hFinrank : finrank (𝓞 L) (𝓞 L') = finrank L L' := (IsFractionRing.finrank_eq (𝓞 L) L (𝓞 L') L').symm
  have hFinrankPos : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hinner : ∑ v ∈ T with placeBelow2 v = w, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      ∑ q : w.asIdeal.primesOver (𝓞 L'),
        (count L' (placeAbove w q) I : ℝ) * Real.log (Ideal.absNorm (placeAbove w q).asIdeal) := by
    refine Finset.sum_bij_ne_zero (fun v hWitness _ => ⟨v.asIdeal, v.isPrime, ⟨by
        rw [← (Finset.mem_filter.1 hWitness).2]
        rfl⟩⟩) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
    · intro a _ _ b _ _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _ hq
      refine ⟨placeAbove w q, Finset.mem_filter.2 ⟨hT _ fun h0 => hq (by rw [h0]; simp),
        placeBelow_placeAbove w q⟩, hq, rfl⟩
  have hLogNonneg : 0 ≤ Real.log (Ideal.absNorm w.asIdeal : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)))
  have hbound : ∑ q : w.asIdeal.primesOver (𝓞 L'),
      (count L' (placeAbove w q) I : ℝ) * Real.log (Ideal.absNorm (placeAbove w q).asIdeal) ≤
        (finrank L L' : ℝ) * (ratio w (selectionMatrix w) * Real.log (Ideal.absNorm w.asIdeal)) := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 L) (S := 𝓞 L') w.asIdeal
    rw [hFinrank] at hsum
    calc _ = ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w q * Real.log (Ideal.absNorm w.asIdeal)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
            haveI := q.2.1
            exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
          rw [absNorm_placeAbove, Real.log_pow]
          simp only [ratio]
          push_cast
          field_simp
      _ ≤ ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w (selectionMatrix w) * Real.log (Ideal.absNorm w.asIdeal)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hRep w).2 q (Finset.mem_univ _)) hLogNonneg) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
  rw [hinner, hRatio, hd, Nat.cast_mul]
  rw [show (finrank ℚ L : ℝ) / (finrank ℚ L * finrank L L') = 1 / finrank L L' by field_simp,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hFinrankPos]
  linarith

end ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
