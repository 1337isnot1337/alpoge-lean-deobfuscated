/- Reading edition
Shows coefficient spaces are closed under sums and constants, introduces scaled membership
in powers of a submodule, and combines these to bound generator counts by leading-exponent
cardinality times dimension.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.L.LeadingExponentDimensionCounting
set_option autoImplicit false
noncomputable section
namespace UniformBounds2.LiftImageCounting
open Module Submodule Set Pointwise MvPowerSeries Filter

section
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] {q : ℕ} (τ : F →ₐ[k] MvPowerSeries (Fin q) F)
  {s s' : MvPowerSeries (Fin q) K}
theorem filteredWindow_mem_coefficientSpace {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : filteredWindow τ u c ∈ filteredSeriesSet τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem sec_one {U : Set K} {u : K} (h : u ∈ U) (c : F) : C u * MvPowerSeries.map (algebraMap F K) (τ c) ∈ filteredSeriesSet τ U := by
  have := filteredWindow_mem_coefficientSpace τ (fun _ : Unit => u) (fun _ => c) fun _ => h
  rwa [filteredWindow, Fintype.sum_unique] at this
theorem C_mem_coefficientSpace {U : Set K} {u : K} (h : u ∈ U) : C u ∈ filteredSeriesSet τ U := by
  have := sec_one τ h 1
  rwa [map_one, map_one, mul_one] at this
variable {τ}
theorem add_mem_coefficientSpace {U : Set K} (h : s ∈ filteredSeriesSet τ U) (h' : s' ∈ filteredSeriesSet τ U) : s + s' ∈ filteredSeriesSet τ U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨m, u', c', hu', rfl⟩ := h'
  have := filteredWindow_mem_coefficientSpace τ (U := U) (Sum.elim u u') (Sum.elim c c') fun i => Sum.casesOn i (fun i => hu ⟨i, rfl⟩) fun i => hu' ⟨i, rfl⟩
  rwa [filteredWindow, Fintype.sum_sum_type] at this
theorem coeff_mem_span_of_mem_coefficientSpace {U : Set K} (h : s ∈ filteredSeriesSet τ U) (γ : Fin q →₀ ℕ) : coeff γ s ∈ span F U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  rw [filteredWindow, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact smul_mem _ _ (subset_span (hu ⟨i, rfl⟩))
variable [Algebra k K] {U : Submodule k K} {n m : ℕ}
theorem mul_mem_coefficientSpace_pow (h : s ∈ filteredSeriesSet τ ((U ^ n :) : Set K)) (h' : s' ∈ filteredSeriesSet τ ((U ^ m :) : Set K)) : s * s' ∈ filteredSeriesSet τ ((U ^ (n + m) :) : Set K) := by
  obtain ⟨a, u, c, hu, rfl⟩ := h
  obtain ⟨b, u', c', hu', rfl⟩ := h'
  have := filteredWindow_mem_coefficientSpace τ (U := ((U ^ (n + m) :) : Set K)) (fun p : Fin a × Fin b => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun p => by
    rw [pow_add]
    exact mul_mem_mul (hu ⟨p.1, rfl⟩) (hu' ⟨p.2, rfl⟩)
  have e : filteredWindow τ u c * filteredWindow τ u' c' = filteredWindow τ (fun p : Fin a × Fin b => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [filteredWindow, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rwa [e]
variable (τ U) in
def HasScaledCoefficients (n : ℕ) (g : MvPowerSeries (Fin q) K) : Prop := ∃ w : K, w ≠ 0 ∧ C w * g ∈ filteredSeriesSet τ ((U ^ n :) : Set K)
theorem HasScaledCoefficients.mul (h : HasScaledCoefficients τ U n s) (h' : HasScaledCoefficients τ U m s') : HasScaledCoefficients τ U (n + m) (s * s') := by
  obtain ⟨w, hwMem12, h⟩ := h
  obtain ⟨v, v0, h'⟩ := h'
  refine ⟨w * v, mul_ne_zero hwMem12 v0, ?_⟩
  rw [map_mul, mul_mul_mul_comm]
  exact mul_mem_coefficientSpace_pow h h'
theorem descendedHeightWitness_one (hU : U ≠ ⊥) (n : ℕ) : HasScaledCoefficients τ U n 1 := by
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨u ^ n, pow_ne_zero _ u0, ?_⟩
  rw [mul_one]
  exact C_mem_coefficientSpace τ (Submodule.pow_mem_pow U hu n)
theorem HasScaledCoefficients.mono (hU : U ≠ ⊥) (h : HasScaledCoefficients τ U n s) (l : n ≤ m) : HasScaledCoefficients τ U m s := by
  have := h.mul (descendedHeightWitness_one hU (m - n))
  rwa [mul_one, Nat.add_sub_cancel' l] at this
theorem descendedHeightWitness_of_mem_pow (hU : U ≠ ⊥) {T : Set (MvPowerSeries (Fin q) K)} (h : ∀ g ∈ T, HasScaledCoefficients τ U n g) (i : ℕ) : ∀ g ∈ T ^ i, HasScaledCoefficients τ U (n * i) g := by
  induction i with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    rw [Set.mem_one.1 hg]
    exact descendedHeightWitness_one hU _
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).mul (h b hb)
theorem finiteDimensional_span_of_fg (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (h : U.FG) : FiniteDimensional F (span F (U : Set K)) := by
  obtain ⟨T, rfl⟩ := h
  rw [Submodule.span_span_of_tower]
  exact FiniteDimensional.span_finset F T
theorem exists_descendedHeightWitness_X (gen : IntermediateField.adjoin k {a | ∃ g ∈ (U : Set K), ∃ g' ∈ (U : Set K), a = g / g'} = ⊤) {t : F} {i : Fin q}
    (e : τ t = C t + X i) : ∃ c, HasScaledCoefficients τ U c (X i) := by
  obtain ⟨c, w, h1, h2, h3⟩ := exists_pow_mul_mem_of_mem_ratio_field U (a := algebraMap F K t) (by rw [gen]; exact IntermediateField.mem_top)
  refine ⟨c, w, h2, ?_⟩
  have e' : (C w * X i : MvPowerSeries (Fin q) K) = C w * MvPowerSeries.map (algebraMap F K) (τ t) + C (-(w * algebraMap F K t)) := by
    rw [e, map_add, map_C, map_X, map_neg, map_mul]
    ring
  rw [e']
  exact add_mem_coefficientSpace (sec_one τ h1 t) (C_mem_coefficientSpace τ ((U ^ c).neg_mem h3))
theorem sum_mem_coefficientSpace {ι : Type} [Fintype ι] (f : ι → MvPowerSeries (Fin q) K) (h : ∀ i, f i ∈ filteredSeriesSet τ (U : Set K)) : ∑ i, f i ∈ filteredSeriesSet τ (U : Set K) := by
  refine Finset.sum_induction f (fun x => x ∈ filteredSeriesSet τ (U : Set K)) (fun _ _ ha hb => add_mem_coefficientSpace ha hb) ?_ fun i _ => h i
  have := C_mem_coefficientSpace τ (U := (U : Set K)) U.zero_mem
  rwa [map_zero] at this
theorem exists_independent_family_bound (hNonzero : U ≠ ⊥) (hq : 0 < q) {c a B j : ℕ} {S : Set (MvPowerSeries (Fin q) K)} (hFinite48 : S.Finite) (hS : ∀ g ∈ S, HasScaledCoefficients τ U 1 g)
    (ho : ∀ g ∈ S, (a : ℕ∞) ≤ g.order) (hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), HasScaledCoefficients τ U c g)
    (hB : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ^ B ≤ Ideal.span S) (hj : c * B ≤ j) :
    ∃ (n : ℕ) (g : Fin n → MvPowerSeries (Fin q) K), (∀ i, HasScaledCoefficients τ U (2 * j) (g i)) ∧ UnitIndependent g ∧ (a * j + q - 1).choose q ≤ n := by
  have hE : ∀ i < j, ∀ d < B, S ^ i * range (X : Fin q → MvPowerSeries (Fin q) K) ^ d ⊆ {g | HasScaledCoefficients τ U (2 * j) g} := by
    intro i hi d hd z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hz
    have l : c * d ≤ c * B := Nat.mul_le_mul_left c hd.le
    have l' : 1 * i + c * d ≤ 2 * j := by omega
    exact HasScaledCoefficients.mono hNonzero (HasScaledCoefficients.mul (descendedHeightWitness_of_mem_pow hNonzero hS i x hx) (descendedHeightWitness_of_mem_pow hNonzero hY d y hy)) l'
  obtain ⟨n, g, h1, h2, h3⟩ := chain_of_normal (K := K) (m := Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K))) exists_constant_sub_mem_span_X hFinite48 (finite_range _) rfl hB hE
  exact ⟨n, g, fun i => (h1 i).1, h2, low hq (a * j) (Ideal.span S ^ j) (ord2 ho j) g fun f => h3 f Submodule.mem_top⟩
theorem finrank_mul_card_le_leadingExponents [IsScalarTower k F K] (hU : U.FG) (hτ : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (g : Fin n → MvPowerSeries (Fin q) K)
    (h1 : ∀ i, HasScaledCoefficients τ U (2 * j) (g i)) (h2 : UnitIndependent g) (fin : (leadingExponents τ ((U ^ (3 * j) :) : Set K)).Finite) :
    finrank F (span F ((U ^ j :) : Set K)) * n ≤ (leadingExponents τ ((U ^ (3 * j) :) : Set K)).ncard * finrank F (span F ((U ^ (3 * j) :) : Set K)) := by
  choose w hwMem12 hw using h1
  have f1 := finiteDimensional_span_of_fg F (hU.pow j)
  have hFinite := finiteDimensional_span_of_fg F (hU.pow (3 * j))
  obtain ⟨u, u1, -, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq F ((U ^ j :) : Set K)
  obtain ⟨τ', e⟩ : ∃ τ' : F →+* MvPowerSeries (Fin q) K, ∀ f, τ' f = MvPowerSeries.map (algebraMap F K) (τ f) :=
    ⟨(MvPowerSeries.map (algebraMap F K)).comp τ.toRingHom, fun _ => rfl⟩
  refine count2 τ' (fun f => by rw [e, constantCoeff_map, hτ]) g h2 w hwMem12 u hSpanEq (span F ((U ^ (3 * j) :) : Set K))
    (filteredSeriesSet τ ((U ^ (3 * j) :) : Set K)) (fun c => sum_mem_coefficientSpace _ fun p => ?_) (fun s hs γ => coeff_mem_span_of_mem_coefficientSpace hs γ) _ fin fun s hs γ a1 a2 => ⟨s, hs, a1, a2⟩
  rw [e, ← mul_assoc, mul_comm _ (C (u p.2)), show 3 * j = j + 2 * j by omega]
  exact mul_mem_coefficientSpace_pow (sec_one τ (u1 p.2) (c p)) (hw p.1)
end

theorem countingBound_of_relationPropagation (binomialMatrix : UniformBounds2.TaylorExpansionProperties) : UniformBounds2.FilteredOrderCountingBound := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U ty hU hNonzero gen hq a N S hS hN
  have hX : ∀ i, ∃ c, HasScaledCoefficients τ U c (X i) := fun i => exists_descendedHeightWitness_X gen ((binomialMatrix.1 k F ty.toTranscendenceBasisWithDualDerivations.fg (Fin q) t D ty.toTranscendenceBasisWithDualDerivations).2 τ ty i)
  choose c hc using hX
  have hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), HasScaledCoefficients τ U (Finset.univ.sup c) g := by
    rintro _ ⟨i, rfl⟩
    exact (hc i).mono hNonzero (Finset.le_sup (f := c) (Finset.mem_univ i))
  have hS1 : ∀ g ∈ (S : Set (MvPowerSeries (Fin q) K)), HasScaledCoefficients τ U 1 g := fun g hg => ⟨1, one_ne_zero, by
    rw [map_one, one_mul, pow_one]
    exact (hS g hg).1⟩
  have hr : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ≤ (Ideal.span (S : Set (MvPowerSeries (Fin q) K))).radical :=
    Ideal.span_le.2 (range_subset_iff.2 fun i => Ideal.mem_radical_iff.2 ⟨N, hN i⟩)
  obtain ⟨B, hB⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (Submodule.fg_span (finite_range _))
  refine (eventually_ge_atTop (Finset.univ.sup c * B)).mono fun j hj fin => ?_
  obtain ⟨n, g, h1, h2, l1⟩ := exists_independent_family_bound hNonzero hq S.finite_toSet hS1 (fun s hs => (hS s hs).2) hY hB hj
  unfold growthRate
  exact (Nat.mul_le_mul_left _ l1).trans (finrank_mul_card_le_leadingExponents hU ty.const g h1 h2 fin)

end UniformBounds2.LiftImageCounting
