/- Reading edition
Defines fiber homogeneity, the base subfield, and a partially defined restriction map on
fractions with nonvanishing chart restriction, proving it is additive, multiplicative, and
stable under iterated fiber derivations.
-/

module
public import P.AbelianHeights.T.ThetaFiberFieldAndCoefficientData
public import P.AbelianHeights.E.ExtendedChartDerivationVanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def isFiberHomogeneous (m : ℕ) (F : ExtendedChartAlgebra g) : Prop :=
  ∀ x x' : extendedChartOpen g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem isFiberHomogeneous.add {m : ℕ} {F G : ExtendedChartAlgebra g} (hF : isFiberHomogeneous m F)
    (hG : isFiberHomogeneous m G) : isFiberHomogeneous m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem isFiberHomogeneous.mul {m n : ℕ} {F G : ExtendedChartAlgebra g} (hF : isFiberHomogeneous m F)
    (hG : isFiberHomogeneous n G) : isFiberHomogeneous (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem isFiberHomogeneous_zero (m : ℕ) : isFiberHomogeneous m (0 : ExtendedChartAlgebra g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem isFiberHomogeneous_basePullback (F : SiegelChartAlgebra g) : isFiberHomogeneous 0 (basePullback g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : siegelChartOpen g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem isFiberHomogeneous_thetaCoordinates (M : ℕ) (c : ThetaCharacteristic g M) :
    isFiberHomogeneous 1 (scaledThetaGenerator (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem isFiberHomogeneous_prod {ι : Type} (s : Finset ι) (f : ι → ExtendedChartAlgebra g)
    (hf : ∀ i, isFiberHomogeneous 1 (f i)) : isFiberHomogeneous s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFiberHomogeneous_basePullback (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev baseFunctionField (g : ℕ) : Subfield (ThetaFiberFractionField g) := (baseFractionToFiberField g).fieldRange

theorem baseFractionToFiberField_algebraMap2 (F : SiegelChartAlgebra g) :
    baseFractionToFiberField g (algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) F) = baseToFiberField g F :=
  IsFractionRing.lift_algebraMap (g := (baseToFiberField g).toRingHom) base_to_fiber_field_injective F

theorem algebraMap_basePullback_eq (F : SiegelChartAlgebra g) :
    algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (basePullback g F) = baseToFiberField g F := rfl

theorem baseToFiberField_mem_baseFunctionField (F : SiegelChartAlgebra g) : baseToFiberField g F ∈ baseFunctionField g :=
  ⟨_, baseFractionToFiberField_algebraMap2 F⟩

theorem baseToFiberField_ne_zero {F : SiegelChartAlgebra g} (hF : F ≠ 0) : baseToFiberField g F ≠ 0 := fun h =>
  hF (base_to_fiber_field_injective (h.trans (map_zero (baseToFiberField g)).symm))

theorem exists_base_fraction_repr {r : ThetaFiberFractionField g} (hr : r ∈ baseFunctionField g) :
    ∃ a b : SiegelChartAlgebra g, b ≠ 0 ∧ r * baseToFiberField g b = baseToFiberField g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := SiegelChartAlgebra g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, baseFractionToFiberField_algebraMap2, baseFractionToFiberField_algebraMap2,
    div_mul_cancel₀ (baseToFiberField g a) (baseToFiberField_ne_zero (nonZeroDivisors.ne_zero hb))]

def hasRegularRestriction (x : ThetaFiberFractionField g) : Prop :=
  ∃ F t : ExtendedChartAlgebra g, restrictToChart g t ≠ 0 ∧
    x * algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) t = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F

def chartRegularSubring (g : ℕ) : Subring (ThetaFiberFractionField g) where
  carrier := {x | hasRegularRestriction x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def restrictFraction (x : ThetaFiberFractionField g) : ThetaFiberFractionField g :=
  if h : hasRegularRestriction x then
    baseToFiberField g (restrictToChart g h.choose) / baseToFiberField g (restrictToChart g h.choose_spec.choose)
  else 0

theorem restrict_fraction_well_defined {x : ThetaFiberFractionField g} {F t F' t' : ExtendedChartAlgebra g} (ht : restrictToChart g t ≠ 0)
    (ht' : restrictToChart g t' ≠ 0)
    (h : x * algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) t = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F)
    (h' : x * algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) t' = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F') :
    baseToFiberField g (restrictToChart g F) / baseToFiberField g (restrictToChart g t) =
      baseToFiberField g (restrictToChart g F') / baseToFiberField g (restrictToChart g t') := by
  rw [div_eq_div_iff (baseToFiberField_ne_zero (g := g) ht) (baseToFiberField_ne_zero (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (ExtendedChartAlgebra g) (ThetaFiberFractionField g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => baseToFiberField g (restrictToChart g u)) key

theorem restrictFraction_eq {x : ThetaFiberFractionField g} {F t : ExtendedChartAlgebra g} (ht : restrictToChart g t ≠ 0)
    (h : x * algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) t = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F) :
    restrictFraction x = baseToFiberField g (restrictToChart g F) / baseToFiberField g (restrictToChart g t) := by
  have hx : hasRegularRestriction x := ⟨F, t, ht, h⟩
  rw [restrictFraction, dite_eq_left hx]
  exact restrict_fraction_well_defined hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem algebraMap_mem_chartRegularSubring (F : ExtendedChartAlgebra g) : algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F ∈ chartRegularSubring g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem restrictFraction_algebraMap (F : ExtendedChartAlgebra g) :
    restrictFraction (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F) = baseToFiberField g (restrictToChart g F) := by
  rw [restrictFraction_eq (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem restrictFraction_add {x x' : ThetaFiberFractionField g} (hx : x ∈ chartRegularSubring g) (hx' : x' ∈ chartRegularSubring g) :
    restrictFraction (x + x') = restrictFraction x + restrictFraction x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [restrictFraction_eq ht h, restrictFraction_eq ht' h', restrictFraction_eq (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := baseToFiberField_ne_zero ht
  have h2 := baseToFiberField_ne_zero ht'
  simp only [map_add, map_mul]
  field_simp

theorem restrictFraction_mul {x x' : ThetaFiberFractionField g} (hx : x ∈ chartRegularSubring g) (hx' : x' ∈ chartRegularSubring g) :
    restrictFraction (x * x') = restrictFraction x * restrictFraction x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [restrictFraction_eq ht h, restrictFraction_eq ht' h', restrictFraction_eq (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem restrictFraction_sum {ι : Type} (s : Finset ι) (f : ι → ThetaFiberFractionField g) (hf : ∀ i ∈ s, f i ∈ chartRegularSubring g) :
    restrictFraction (∑ i ∈ s, f i) = ∑ i ∈ s, restrictFraction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using restrictFraction_algebraMap (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, restrictFraction_add (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem restrictFraction_of_mem_base {r : ThetaFiberFractionField g} (hr : r ∈ baseFunctionField g) :
    r ∈ chartRegularSubring g ∧ restrictFraction r = r := by
  obtain ⟨a, b, hb, hab⟩ := exists_base_fraction_repr hr
  have hb' : restrictToChart g (basePullback g b) ≠ 0 := by rwa [restrict_basePullback]
  refine ⟨⟨basePullback g a, basePullback g b, hb', hab⟩, ?_⟩
  rw [restrictFraction_eq (F := basePullback g a) hb' hab, restrict_basePullback, restrict_basePullback, ← hab,
    mul_div_cancel_right₀ r (baseToFiberField_ne_zero hb)]

theorem fiberDerivation_mem_regular (j : Fin g) {x : ThetaFiberFractionField g} (hx : x ∈ chartRegularSubring g) :
    fiberFieldDerivation j x ∈ chartRegularSubring g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * normalizedCoordinateDerivation j F - F * normalizedCoordinateDerivation j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (fiberFieldDerivation j) h
  simp only [Derivation.leibniz, fiber_field_derivation_algebraMap, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) t) * hd

theorem det_mem_subfield3 {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def iteratedFiberDerivation (l : List (Fin g)) (x : ThetaFiberFractionField g) : ThetaFiberFractionField g :=
  l.foldr (fun j h => fiberFieldDerivation j h) x

theorem iteratedFiberDerivation_append (l : List (Fin g)) (j : Fin g) (x : ThetaFiberFractionField g) :
    iteratedFiberDerivation (l ++ [j]) x = iteratedFiberDerivation l (fiberFieldDerivation j x) := by
  simp [iteratedFiberDerivation, List.foldr_append]

theorem iteratedFiberDerivation_add (l : List (Fin g)) (x x' : ThetaFiberFractionField g) :
    iteratedFiberDerivation l (x + x') = iteratedFiberDerivation l x + iteratedFiberDerivation l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (fiberFieldDerivation j) ih).trans (map_add _ _ _)

theorem iteratedFiberDerivation_algebraMap (l : List (Fin g)) (F : ExtendedChartAlgebra g) :
    iteratedFiberDerivation l (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F) =
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (l.foldr (fun j G => normalizedCoordinateDerivation j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (fiberFieldDerivation j) ih).trans (fiber_field_derivation_algebraMap _ _)

theorem iteratedFiberDerivation_mem_regular (l : List (Fin g)) {x : ThetaFiberFractionField g} (hx : x ∈ chartRegularSubring g) :
    iteratedFiberDerivation l x ∈ chartRegularSubring g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact fiberDerivation_mem_regular j ih

theorem restrict_iterated_mul_eq_zero {a h : ThetaFiberFractionField g} (ha : a ∈ chartRegularSubring g) (hh : h ∈ chartRegularSubring g)
    (hIndexJ : ∀ l, restrictFraction (iteratedFiberDerivation l h) = 0) (l : List (Fin g)) : restrictFraction (iteratedFiberDerivation l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (restrictFraction_mul ha hh).trans (by rw [show restrictFraction h = 0 from hIndexJ [], mul_zero])
  | append_singleton l j ih =>
    have hDh := fiberDerivation_mem_regular j hh
    have hda := fiberDerivation_mem_regular j ha
    rw [iteratedFiberDerivation_append, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iteratedFiberDerivation_add,
      restrictFraction_add (iteratedFiberDerivation_mem_regular l (mul_mem ha hDh)) (iteratedFiberDerivation_mem_regular l (mul_mem hh hda)),
      ih ha hDh (fun l' => by rw [← iteratedFiberDerivation_append]; exact hIndexJ _), mul_comm h, ih hda hh hIndexJ, add_zero]

theorem exists_integral_linear_relation {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have hNeJ : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (hNeJ i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (hNeJ i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have hSumEq : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (hNeJ i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, hSumEq]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end ArithmeticCore.AbelianHeights2
