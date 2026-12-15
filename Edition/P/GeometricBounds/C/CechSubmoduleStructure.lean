/- Reading edition
Defines localized and homogeneous-quotient subalgebras of Laurent series along a branch
plus the sum submodule with polar series, proving regular functions preserve it and act
surjectively modulo it.
-/

import P.GeometricBounds.R.RelationVectorConstruction
import P.GeometricBounds.I.InfiniteAlgebraActionComparison
import P.GeometricBounds.B.BasisPolynomialMultiple
import P.GeometricBounds.L.LaurentAdjoinApproximation
import P.GeometricBounds.R.RegularFunctionHomogeneousCriterion

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.CechSubmoduleStructure

open ArithmeticCore.MilnorWood2.PlaneCurveHeights ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RelationVectorConstruction

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

def xHomogeneousSubalgebra (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {y | ∃ (n : ℕ) (H : CoordDual K), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H}
  mul_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', hOneLeH3, hb⟩
    refine ⟨n + m, H * H', hH.mul hOneLeH3, ?_⟩
    rw [map_mul, ← ha, ← hb]; ring
  one_mem' := ⟨0, 1, isHomogeneous_one _ _, by simp⟩
  add_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', hOneLeH3, hb⟩
    refine ⟨n + m, H * MvPolynomial.X 0 ^ m + H' * MvPolynomial.X 0 ^ n, ?_, ?_⟩
    · exact (hH.mul (isHomogeneous_X_pow _ _)).add (by
        simpa [add_comm] using hOneLeH3.mul (isHomogeneous_X_pow 0 n))
    · simp only [map_add, map_mul, map_pow, aeval_X, ← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, isHomogeneous_zero _ _ _, by simp⟩
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ c, by simp⟩

def xLocalizedSubalgebra (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {q | ∃ N : ℕ, q * X 0 ^ N ∈ (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show a * b * (X 0 ^ n * X 0 ^ m) = (a * X 0 ^ n) * (b * X 0 ^ m) by ring]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := ⟨0, by simpa using Subalgebra.one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    have hX : X 0 ∈ (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range := ⟨MvPolynomial.X 0, aeval_X _ _⟩
    refine ⟨n + m, ?_⟩
    rw [show (a + b) * X 0 ^ (n + m) = (a * X 0 ^ n) * X 0 ^ m + (b * X 0 ^ m) * X 0 ^ n by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (Subalgebra.pow_mem _ hX _))
      (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ hX _))
  zero_mem' := ⟨0, by simpa using Subalgebra.zero_mem _⟩
  algebraMap_mem' c := ⟨0, by simpa using Subalgebra.algebraMap_mem _ c⟩

def polarSeries (X : Fin 3 → K⸨X⸩) (E : ℕ → CoordDual K) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.single (-(n + 1 : ℕ) : ℤ) 1 * aeval X (E n)

def basisSeries (δ : ℕ) (X : Fin 3 → K⸨X⸩) (ι : Fin (genus2 δ)) : K⸨X⸩ :=
  HahnSeries.single (-((genusIndexEquiv δ ι).1.2 : ℤ)) 1 * X 2 ^ (genusIndexEquiv δ ι).1.1

def cechSubmodule (X : Fin 3 → K⸨X⸩) (E : ℕ → CoordDual K) : Submodule K K⸨X⸩ :=
  Subalgebra.toSubmodule (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range ⊔ Subalgebra.toSubmodule (xHomogeneousSubalgebra X) ⊔
    Submodule.span K (Set.range (polarSeries X E))

variable {δ : ℕ} {G : CoordDual K} {X : Fin 3 → K⸨X⸩} {E : ℕ → CoordDual K}

lemma single_neg_mul_x0_pow (hP : IsNormalizedPlaneBranch δ G X) (j : ℕ) :
    HahnSeries.single (-(j : ℤ)) (1 : K) * X 0 ^ j = 1 := by
  rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

lemma regular_mem_homogeneous_quotients (hB : LaurentBranchProperties) (hP : IsNormalizedPlaneBranch δ G X) {f : K⸨X⸩} (hf : f ∈ regularSubalgebra3 X) :
    (∃ (n : ℕ) (H : CoordDual K), H.IsHomogeneous n ∧ f * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : CoordDual K), H.IsHomogeneous n ∧ f * X 2 ^ n = aeval X H := by
  obtain ⟨hG, -, -, hXZeroNe5, hX1, ρ, hρ⟩ := hP
  rw [((hB δ K G hG).2 _ _ _ hρ).1 f] at hf
  refine (RegularDifferentialCriterion2.isRegularDifferentialCoeff_iff (by simp [hXZeroNe5]) (by simp [hX1]) ?_ f).mp hf
  simpa using (hρ.2.1 2).1

lemma regular_le_x_homogeneous (hB : LaurentBranchProperties) (hP : IsNormalizedPlaneBranch δ G X) : regularSubalgebra3 X ≤ xHomogeneousSubalgebra X :=
  fun _ hf => (regular_mem_homogeneous_quotients hB hP hf).1

lemma range_le_x_localized : (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range ≤ xLocalizedSubalgebra X :=
  fun q hq => ⟨0, by simpa using hq⟩

lemma x_homogeneous_le_x_localized : xHomogeneousSubalgebra X ≤ xLocalizedSubalgebra X := by
  rintro q ⟨n, H, -, h⟩
  exact ⟨n, H, h.symm⟩

private lemma algebraMap_eq_single3 (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma pow_orderTop_ge2 {x : K⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : K))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma le_orderTop_of_coeff_eq_zero {x : K⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    (a : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by rw [← hg] at hlt; exact_mod_cast hlt))

private lemma coords_order_top_nonneg (hP : IsNormalizedPlaneBranch δ G X) : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨-, -, -, hXZeroNe5, hX1, ρ, hρ⟩ := hP
  intro i
  apply le_orderTop_of_coeff_eq_zero
  intro m hm
  fin_cases i
  · simp [hXZeroNe5, HahnSeries.coeff_single, show m ≠ 1 by omega]
  · simp [hX1, HahnSeries.coeff_one, show m ≠ 0 by omega]
  · exact (hρ.2.1 2).2 m hm

private lemma aeval_orderTop_nonneg2 (hP : IsNormalizedPlaneBranch δ G X) (F : CoordDual K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq_single3]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (coords_order_top_nonneg hP i)

lemma aeval_coeff_neg_eq_zero (hP : IsNormalizedPlaneBranch δ G X) (F : CoordDual K) {m : ℤ} (hm : m < 0) : (aeval X F).coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) (aeval_orderTop_nonneg2 hP F))

lemma coeff_aeval_eq_ite (hP : IsNormalizedPlaneBranch δ G X) (hE : IsIdempotentFamily δ X E) (n : ℕ) {i : ℤ} (hi : i ≤ n) :
    (aeval X (E n)).coeff i = if i = 0 then 1 else 0 := by
  obtain ⟨-, ⟨u, ⟨U, rfl⟩, hu⟩, -, -⟩ := hE n
  have h2 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * aeval X U).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
      obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
      apply le_orderTop_of_coeff_eq_zero
      intro m hm
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
      · exact (hρ.2.1 2).2 m h
      · subst h; simpa using (hρ.2.1 2).1
    have := add_le_add (pow_orderTop_ge2 h1 (n + 1)) (aeval_orderTop_nonneg2 hP U)
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz : (X 2 ^ (n + 1) * aeval X U).coeff i = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by push_cast; exact_mod_cast (by omega : i < n + 1)) h2)
  have := congrArg (fun x : K⸨X⸩ => x.coeff i) hu
  simp only [HahnSeries.coeff_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [hz, sub_eq_zero] at this
  rw [← this, HahnSeries.coeff_one]
  split_ifs <;> rfl

lemma basis_series_mem_localized (hP : IsNormalizedPlaneBranch δ G X) (ι : Fin (genus2 δ)) : basisSeries δ X ι ∈ xLocalizedSubalgebra X := by
  refine ⟨(genusIndexEquiv δ ι).1.2, MvPolynomial.X 2 ^ (genusIndexEquiv δ ι).1.1, ?_⟩
  rw [basisSeries, mul_comm (HahnSeries.single _ _), mul_assoc, single_neg_mul_x0_pow hP, mul_one]
  simp

lemma polar_series_mul_x0_pow (hP : IsNormalizedPlaneBranch δ G X) (n : ℕ) :
    polarSeries X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [polarSeries, mul_comm (HahnSeries.single _ _), mul_assoc, single_neg_mul_x0_pow hP, mul_one]

lemma cech_submodule_le_localized (hP : IsNormalizedPlaneBranch δ G X) : cechSubmodule X E ≤ Subalgebra.toSubmodule (xLocalizedSubalgebra X) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun q hq => range_le_x_localized hq
  · exact fun q hq => x_homogeneous_le_x_localized hq
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, E n, (polar_series_mul_x0_pow hP n).symm⟩

lemma mem_range_sup_span_of_z_pow (hP : IsNormalizedPlaneBranch δ G X) (hE : IsIdempotentFamily δ X E) {q : K⸨X⸩} (hq : q ∈ xLocalizedSubalgebra X)
    {N : ℕ} (hz : q * X 2 ^ N ∈ (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range) :
    q ∈ Subalgebra.toSubmodule (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range ⊔
      Submodule.span K (Set.range (polarSeries X E)) := by
  obtain ⟨hqDeg, hqSpec⟩ := hq
  set S := (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hXPowSingle : ∀ k : ℕ, X 0 ^ k = HahnSeries.single (k : ℤ) 1 := fun k => by
    rw [hP.2.2.2.1, HahnSeries.single_pow, one_pow]; simp
  set L := max hqDeg N
  set v := q - ∑ n ∈ Finset.range hqDeg, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * polarSeries X E n with hvDef
  have hz2 : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · subst h; simpa using (hρ.2.1 2).1
  have hqc : ∀ m : ℤ, m < -(hqDeg : ℤ) → q.coeff m = 0 := by
    intro m hm
    obtain ⟨F, hF⟩ := hqSpec
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF
    have h := aeval_coeff_neg_eq_zero hP F (m := m + hqDeg) (by omega)
    rw [hF, hXPowSingle, HahnSeries.coeff_mul_single_add, mul_one] at h
    exact h
  have hpc : ∀ (n : ℕ) (m : ℤ), m < 0 → (polarSeries X E n).coeff m = if m = -(n + 1 : ℕ) then 1 else 0 := by
    intro n m hm
    rw [polarSeries, HahnSeries.coeff_single_mul, one_mul, coeff_aeval_eq_ite hP hE n (by push_cast; omega)]
    push_cast
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hvMem : v ∈ S := by
    obtain ⟨-, hu, hw, ht⟩ := hE L
    refine LaurentAdjoinApproximation.exists_truncated_range_approx hP.2.2.2.1 hP.2.2.2.2.1 hz2 (N := hqDeg) (M := L + 1)
      (by omega) (AlgHom.mem_range_self _ _) hu hw ht ?_ ?_ ?_
    · intro m hm
      rw [hvDef, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp only [algebraMap_eq_single3, HahnSeries.coeff_single_mul, sub_zero, hpc _ m hm, mul_ite, mul_one,
        mul_zero]
      by_cases hmN : -(hqDeg : ℤ) ≤ m
      · rw [Finset.sum_eq_single_of_mem (-m - 1).toNat (by simp; omega)]
        · rw [if_pos (by omega), show (-(((-m - 1).toNat + 1 : ℕ) : ℤ)) = m by omega, sub_self]
        · intro b _ hb
          rw [if_neg (by omega)]
      · rw [hqc m (by omega), Finset.sum_eq_zero (fun b hb => by
          rw [if_neg (by simp at hb; omega)]), sub_zero]
    · rw [hvDef, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ hqSpec (Subalgebra.sum_mem _ fun n hn => ?_)
      have hn' : n + 1 ≤ hqDeg := by simp at hn; omega
      rw [mul_assoc, show X 0 ^ hqDeg = X 0 ^ (n + 1) * X 0 ^ (hqDeg - (n + 1)) by
        rw [← pow_add]; congr 1; omega, ← mul_assoc (polarSeries X E n), polar_series_mul_x0_pow hP]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) (Subalgebra.pow_mem _ (hX 0) _))
    · rw [hvDef, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun n hn => ?_)
      · rw [show X 2 ^ (L + 1) = X 2 ^ N * X 2 ^ (L + 1 - N) by
          rw [← pow_add]; congr 1; omega, ← mul_assoc]
        exact Subalgebra.mul_mem _ hz (Subalgebra.pow_mem _ (hX 2) _)
      · have hnLe : n ≤ L := by simp at hn; omega
        obtain ⟨-, -, ⟨w, hwMem15, hw⟩, -⟩ := hE n
        have hPolarEq : polarSeries X    E n * X 2 ^ (n + 1) = w := by
          rw [polarSeries, mul_assoc,   mul_comm (aeval X (E n)), hw, ← mul_assoc,
            single_neg_mul_x0_pow hP,             one_mul]
        rw [mul_assoc, show X 2     ^ (L + 1) = X 2 ^ (n + 1) * X 2 ^ (L - n) by
          rw [← pow_add]; congr     1; omega, ← mul_assoc (polarSeries X E n), hPolarEq]
        exact Subalgebra.mul_mem    _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _     hwMem15 (Subalgebra.pow_mem _ (hX 2) _))
  have hqv : q = v + ∑ n ∈ Finset.range hqDeg, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * polarSeries X E n := by
    rw [hvDef]; ring
  rw [hqv]
  refine Submodule.add_mem _ (Submodule.mem_sup_left hvMem) (Submodule.mem_sup_right ?_)
  exact Submodule.sum_mem _ fun n _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma regular_mul_localized_mem (hB : LaurentBranchProperties) (hP : IsNormalizedPlaneBranch δ G X) {f : K⸨X⸩} (hf : f ∈ regularSubalgebra3 X)
    {q : K⸨X⸩} (hq : q ∈ xLocalizedSubalgebra X) : f * q ∈ xLocalizedSubalgebra X :=
  Subalgebra.mul_mem _ (x_homogeneous_le_x_localized (regular_le_x_homogeneous hB hP hf)) hq

lemma polar_series_mul_z_pow_mem (hP : IsNormalizedPlaneBranch δ G X) (hE : IsIdempotentFamily δ X E) (n : ℕ) :
    polarSeries X E n * X 2 ^ (n + 1) ∈ (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range := by
  obtain ⟨-, -, ⟨w, hwMem15, hw⟩, -⟩ := hE n
  rw [polarSeries, mul_assoc, mul_comm (aeval X (E n)), hw, ← mul_assoc, single_neg_mul_x0_pow hP, one_mul]
  exact hwMem15

lemma regular_mul_cech_mem (hB : LaurentBranchProperties) (hP : IsNormalizedPlaneBranch δ G X) (hE : IsIdempotentFamily δ X E)
    {f : K⸨X⸩} (hf : f ∈ regularSubalgebra3 X) {q : K⸨X⸩} (hq : q ∈ cechSubmodule X E) : f * q ∈ cechSubmodule X E := by
  obtain ⟨-, hDiffBound, hHomQuot, -, hfz⟩ := regular_mem_homogeneous_quotients hB hP hf
  have key : ∀ x ∈ xLocalizedSubalgebra X, ∀ M : ℕ, x * X 2 ^ M ∈ (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range →
      f * x ∈ cechSubmodule X E := by
    intro x hx M hRangeMem
    have h := mem_range_sup_span_of_z_pow hP hE (regular_mul_localized_mem hB hP hf hx) (N := hDiffBound + M) (by
      rw [pow_add, show f * x * (X 2 ^ hDiffBound * X 2 ^ M) = (f * X 2 ^ hDiffBound) * (x * X 2 ^ M) by ring, hfz]
      exact Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) hRangeMem)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) (Submodule.mem_sup_right hb)
  suffices h : cechSubmodule X E ≤ (cechSubmodule X E).comap (LinearMap.mulLeft K f) from h hq
  refine sup_le (sup_le ?_ ?_) ?_
  · intro a ha
    exact key a (range_le_x_localized ha) 0 (by simpa using ha)
  · intro b hb
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Subalgebra.mul_mem _ (regular_le_x_homogeneous hB hP hf) hb))
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact key _ (cech_submodule_le_localized hP (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n))))
      (n + 1)
      (polar_series_mul_z_pow_mem hP hE n)

private lemma exists_X_pow_mul_unit_add (N : Polynomial K) (hN : N ≠ 0) :
    ∃ (m : ℕ) (c : K) (h : Polynomial K), c ≠ 0 ∧ N = Polynomial.X ^ m * (Polynomial.C c + Polynomial.X * h) := by
  induction hd : N.natDegree using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases h0 : N.coeff 0 = 0
    · have hN' : N = Polynomial.X * N.divX := by
        have := Polynomial.X_mul_divX_add N
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have hDivXNe : N.divX ≠ 0 := fun h => hN (by rw [hN', h, mul_zero])
      have hlt : N.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have : N.natDegree ≠ 0 := by
          intro hz
          rw [Polynomial.natDegree_eq_zero] at hz
          obtain ⟨a, ha⟩ := hz
          rw [← ha, Polynomial.coeff_C_zero] at h0
          exact hN (by rw [← ha, h0, map_zero])
        omega
      obtain ⟨m, c, h, hc, he⟩ := ih _ hlt N.divX hDivXNe rfl
      exact ⟨m + 1, c, h, hc, by rw [hN', he, pow_succ]; ring⟩
    · exact ⟨0, N.coeff 0, N.divX, h0, by rw [pow_zero, one_mul, add_comm, Polynomial.X_mul_divX_add]⟩

lemma exists_preimage_mod_cech (hB : LaurentBranchProperties) (hP : IsNormalizedPlaneBranch δ G X) {f : K⸨X⸩} (hf : f ∈ regularSubalgebra3 X)
    (hfNe10 : f ≠ 0) {q : K⸨X⸩} (hq : q ∈ xLocalizedSubalgebra X) :
    ∃ q' ∈ xLocalizedSubalgebra X, f * q' - q ∈ cechSubmodule X E := by
  obtain ⟨⟨n, F, -, hFEq⟩, -⟩ := regular_mem_homogeneous_quotients hB hP hf
  obtain ⟨L, hL⟩ := hq
  have hXZeroNe5 : X 0 ≠ 0 := by
    rw [hP.2.2.2.1]; exact HahnSeries.single_ne_zero one_ne_zero
  have hF0 : aeval X F ≠ 0 := by rw [← hFEq]; exact mul_ne_zero hfNe10 (pow_ne_zero _ hXZeroNe5)
  obtain ⟨f', hfLift, N, hN, hFact⟩ := BasisPolynomialMultiple.mem_regular_of_mem_aeval hP (AlgHom.mem_range_self _ F) hF0
  obtain ⟨m, c, h, hc, rfl⟩ := exists_X_pow_mul_unit_add N hN
  set S := (aeval X : CoordDual K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hAevalMem : Polynomial.aeval (X 0) h ∈ S := by
    have : Algebra.adjoin K {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hX 0))
    exact this (Polynomial.aeval_mem_adjoin_singleton K (X 0))
  set t : K⸨X⸩ := -(X 0 * Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹ with htDef2
  have htS : t ∈ S := Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hX 0) hAevalMem))
    (Subalgebra.algebraMap_mem _ _)
  have hct : algebraMap K K⸨X⸩ c * (1 - t) = algebraMap K K⸨X⸩ c + X 0 * Polynomial.aeval (X 0) h := by
    have hcc : algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [htDef2]
    linear_combination (X 0 * Polynomial.aeval (X 0) h) * hcc
  have hSingleMulPow : HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m = 1 := single_neg_mul_x0_pow hP m
  set P : K⸨X⸩ := ∑ i ∈ Finset.range L, t ^ i
  have hPMem : P ∈ S := Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ htS _
  refine ⟨f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ⟨L, hL⟩) ⟨m, by rw [hSingleMulPow]; exact Subalgebra.one_mem _⟩
    exact range_le_x_localized (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hfLift
      (Subalgebra.pow_mem _ (hX 0) _)) (Subalgebra.algebraMap_mem _ _)) hPMem)
  · have hDiffEq : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) - q =
        -(t ^ L * q) := by
      have h1 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) =
          (aeval X F * f') * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1 := by
        rw [← hFEq]; ring
      rw [h1, hFact]
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      rw [← hct]
      have hGeomSum : (1 - t) * P = 1 - t ^ L := by
        rw [show (1 - t) * P = -((∑ i ∈ Finset.range L, t ^ i) * (t - 1)) by simp only [P]; ring, geom_sum_mul]
        ring
      calc X 0 ^ m * (algebraMap K K⸨X⸩ c * (1 - t)) * algebraMap K K⸨X⸩ c⁻¹ * P * q *
            HahnSeries.single (-(m : ℤ)) 1 - q
          = (HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m) *
              (algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹) * ((1 - t) * P) * q - q := by ring
        _ = -(t ^ L * q) := by
          rw [hSingleMulPow, ← map_mul, mul_inv_cancel₀ hc, map_one, hGeomSum]; ring
    rw [hDiffEq]
    refine Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    obtain ⟨F', hF'⟩ := hL
    have htPow : t ^ L = X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L := by
      rw [← mul_pow]; congr 1; rw [htDef2]; ring
    show t ^ L * q ∈ S
    rw [htPow, show X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L * q =
      (q * X 0 ^ L) * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L by ring]
    exact Subalgebra.mul_mem _ ⟨F', hF'⟩ (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ hAevalMem) (Subalgebra.algebraMap_mem _ _)) _)

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.CechSubmoduleStructure
