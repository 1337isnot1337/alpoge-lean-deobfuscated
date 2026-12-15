/- Reading edition
Iterates the polynomial 3x² − 2x³ to refine approximate idempotents with power
divisibility, and combines trace and integrality facts to show an approximate idempotent
or its complement becomes integral after scaling.
-/

import P.PureShimura.B.BoundedFunctionsAndIdempotentSplitting

set_option autoImplicit false

namespace PureShimura2.AsympMonotone.T

theorem newton_idempotent_iteration_dvd {B : Type*} [CommRing B] {π e e' : B} (h : π ∣ e ^ 2 - e) (h' : π ∣ e - e') (N : B → B)
    (hN : ∀ x, N x = 3 * x ^ 2 - 2 * x ^ 3) (m : ℕ) :
    π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e ∧
      π ^ (m + 1) ∣ N^[m + 1] e - N^[m] e := by
  have st : ∀ x, N x - x = (x ^ 2 - x) * (1 - 2 * x) := fun x => by rw [hN]; ring
  suffices H : π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e from
    ⟨H.1, H.2.1, H.2.2, by rw [Function.iterate_succ_apply', st]; exact H.1.mul_right _⟩
  induction m with
  | zero => simpa using ⟨h, h'⟩
  | succ m ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize N^[m] e = x at *
    generalize N^[m] e' = y at *
    obtain rfl : y = x - π ^ (m + 1) * b := by rw [← hb]; ring
    refine ⟨⟨π ^ m * a ^ 2 * (4 * x ^ 2 - 4 * x - 3), ?_⟩, ⟨π ^ m * b * (-6 * a - 3 * b + 6 * x * b - 2 * π ^ (m + 1) * b ^ 2), ?_⟩,
      π ^ m * a * (1 - 2 * x) + c, ?_⟩
    · rw [hN]; linear_combination (4 * x ^ 2 - 4 * x - 3) * (x ^ 2 - x + π ^ (m + 1) * a) * ha
    · rw [hN, hN]; linear_combination (-6 * π ^ (m + 1) * b) * ha
    · linear_combination st x + (1 - 2 * x) * ha + hc

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

theorem trace_mem_of_isIntegral {R : Subring F} [IsIntegrallyClosedIn R F] {x : L} (h : IsIntegral R x) : Algebra.trace F L x ∈ R := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L := F) h)
  exact hy ▸ y.2

omit [FiniteDimensional F L] in
theorem isIntegral_of_le6 {R R' : Subring F} (l : R ≤ R') {x : L} (h : IsIntegral R x) : IsIntegral R' x :=
  h.map_of_comp_eq (Subring.inclusion l) (RingHom.id L) rfl

omit [FiniteDimensional F L] in
theorem exists_common_denominator23 {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Finite ι] (V : ValuationSubring k) (B : Subring A)
    (hV : ∀ c ∈ V, algebraMap k A c ∈ B) (y : ι → A) (den : ∀ i, ∃ c : k, c ≠ 0 ∧ c • y i ∈ B) :
    ∃ d ∈ V, d ≠ 0 ∧ ∀ i, d • y i ∈ B := by
  choose c c0 hc using den
  obtain ⟨d, d0, hd⟩ := small V (fun o : Option ι => o.elim 1 c) fun o => by cases o <;> simp [c0]
  refine ⟨d, (V.valuation_le_one_iff _).mp (by simpa using hd none), d0, fun i => ?_⟩
  rw [← div_mul_cancel₀ d (c0 i), mul_smul, Algebra.smul_def]
  exact mul_mem (hV _ ((V.valuation_le_one_iff _).mp (by rw [map_div₀]; exact div_le_one_of_le₀ (hd (some i)) zero_le'))) (hc i)

theorem idempotent_integrality_dichotomy {k : Type*} [Field k] [IsAlgClosed k] [Algebra k F] [Algebra k L] [IsScalarTower k F L] [Algebra.IsSeparable F L]
    (V : ValuationSubring k) (O R R' : Subring F) [IsIntegrallyClosedIn O F] [IsIntegrallyClosedIn R F]
    [IsIntegrallyClosedIn R' F] [IsFractionRing R F] (l : R ≤ O) (l' : R' ≤ O) (hV : ∀ c ∈ V, algebraMap k F c ∈ O)
    (den : ∀ a : F, ∃ c : k, c ≠ 0 ∧ c • a ∈ O)
    (hBounded16 : ∀ W : Submodule k F, W.FG → ∀ f : F →ₗ[k] k, ∃ c, ∀ y ∈ W, y ∈ O → V.valuation (f y) ≤ V.valuation c)
    (auxiliary_bound_of_function_estimate : ∀ b : L, IsIntegral R b → ∃ c : F, IsIntegral R' (c • b) ∧ ∃ W : Submodule k F, W.FG ∧ ∀ η ∈ V, ∀ a ∈ R, ∀ a' ∈ R',
      ∀ o ∈ O, c * a - a' = η • o → ∃ w ∈ W, ∃ o' ∈ O, a - w = η • o')
    {π : k} (hPiNe5 : π ≠ 0) (hPiMem5 : π ∈ V) (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε)
    {e e' : L} (he : IsIntegral R e) (hIntegral55 : IsIntegral R' e') (h : IsIntegral O (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral O (π⁻¹ • (e - e'))) : IsIntegral O (π⁻¹ • e) ∨ IsIntegral O (π⁻¹ • (e - 1)) := by
  classical
  set B := (integralClosure O L).toSubring
  have ForAllBoundedChartTorusData : ∀ a ∈ O, ∀ y ∈ B, a • y ∈ B := fun a ha y hy => IsIntegral.smul (⟨a, ha⟩ : O) hy
  have hMapMemB : ∀ c ∈ V, algebraMap k L c ∈ B := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F L, Algebra.algebraMap_eq_smul_one]; exact ForAllBoundedChartTorusData _ (hV c hc) _ (one_mem _)
  have hSmulMemB : ∀ c ∈ V, ∀ y ∈ B, c • y ∈ B := fun c hc y hy => Algebra.smul_def c y ▸ mul_mem (hMapMemB c hc) hy
  let ϖ : B := ⟨_, hMapMemB π hPiMem5⟩
  have hUniformizerPowMul : ∀ (m : ℕ) (w : B), (ϖ ^ m * w).1 = (π ^ m) • w.1 := fun m w => by rw [Algebra.smul_def, map_pow]; rfl
  have hUniformizerDvd : ∀ x : B, π⁻¹ • x.1 ∈ B → ϖ ∣ x := fun x hx =>
    ⟨⟨_, hx⟩, Subtype.ext (by rw [← pow_one ϖ, hUniformizerPowMul, pow_one, smul_inv_smul₀ hPiNe5])⟩
  let N : B → B := fun x => 3 * x ^ 2 - 2 * x ^ 3
  set E : B := ⟨e, isIntegral_of_le6 l he⟩
  set E' : B := ⟨e', isIntegral_of_le6 l' hIntegral55⟩
  have it := newton_idempotent_iteration_dvd (e := E) (e' := E') (hUniformizerDvd _ h) (hUniformizerDvd _ h') N fun _ => rfl
  have hIterateIntegral : ∀ (S : Subring F) (x : B), IsIntegral S x.1 → ∀ m, IsIntegral S (N^[m] x).1 := fun S x hx m => by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((isIntegral_natCast 3).mul (ih.pow 2)).sub ((isIntegral_natCast 2).mul (ih.pow 3))
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral R F L
  have hBasisMemB : ∀ i, b i ∈ B := fun i => isIntegral_of_le6 l (hb i)
  obtain ⟨u, ex⟩ : ∃ u : s → L, ∀ x : L, x = ∑ i, Algebra.trace F L (x * b i) • u i :=
    ⟨(Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b, fun x => by
      conv_lhs => rw [← ((Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b).sum_repr x]
      simp only [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]⟩
  have hScaleIntoB : ∀ y : L, ∃ c : k, c ≠ 0 ∧ c • y ∈ B := fun y => by
    obtain ⟨d, -, d0, hd⟩ := exists_common_denominator23 V O hV (b.repr y) fun i => den _
    refine ⟨d, d0, ?_⟩
    rw [← b.sum_repr y, Finset.smul_sum]
    exact sum_mem fun i _ => smul_assoc d (b.repr y i) (b i) ▸ ForAllBoundedChartTorusData _ (hd i) _ (hBasisMemB i)
  let t : s → F →ₗ[k] L := fun i => (LinearMap.toSpanSingleton F L (u i)).restrictScalars k
  choose c hc W fg hW using fun i => auxiliary_bound_of_function_estimate _ (hb i)
  obtain ⟨d, hDMemV, d0, hd⟩ := exists_common_denominator23 V B hMapMemB u fun i => hScaleIntoB _
  obtain ⟨ε, ε0, hε⟩ := exists_small_product_split V B hMapMemB hScaleIntoB (fun W fg f => by
    obtain ⟨c, hc⟩ := (boundedFunctions V {y // y ∈ W ∧ y ∈ B}).sum_mem (t := Finset.univ)
      (f := fun i y => f (Algebra.trace F L (y.1 * b i) • u i)) fun i _ => by
        obtain ⟨c, hc⟩ := hBounded16 _ (fg.map (((Algebra.trace F L).comp (LinearMap.mulRight F (b i))).restrictScalars k)) (f.comp (t i))
        exact ⟨c, fun y => hc _ ⟨y, y.2.1, rfl⟩ (trace_mem_of_isIntegral (mul_mem y.2.2 (hBasisMemB i)))⟩
    exact ⟨c, fun y h h' => by simpa only [Finset.sum_apply, ← map_sum, ← ex] using hc ⟨y, h, h'⟩⟩)
    (Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i))
    ((Submodule.fg_span_singleton _).sup (Submodule.fg_iSup _ fun i => (fg i).map _)) hPiNe5
  obtain ⟨ε', hSmallEpsPos, hε'⟩ := small V ![ε, 1] (by simp [Fin.forall_fin_two, ε0])
  obtain ⟨m, hm⟩ := arch (ε' * d) (mul_ne_zero hSmallEpsPos d0)
  have hValDivLt : V.valuation (π ^ m / d) < V.valuation ε' := by
    rwa [map_div₀, div_lt_iff₀ (V.valuation.pos_iff.mpr d0), ← map_mul]
  have hPiPowDivDMemV : π ^ m / d ∈ V := (V.valuation_le_one_iff _).mp (hValDivLt.le.trans (by simpa using hε' 1))
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -⟩ := it m
  replace h₁ : (N^[m] E).1 ^ 2 - (N^[m] E).1 = _ := (congrArg Subtype.val h₁).trans (hUniformizerPowMul ..)
  replace h₂ : (N^[m] E).1 - (N^[m] E').1 = _ := (congrArg Subtype.val h₂).trans (hUniformizerPowMul ..)
  replace h₃ : (N^[m] E).1 - e = algebraMap k L π * a₃ := congrArg Subtype.val h₃
  choose w hwMem10 o hoMem ho using fun i => hW i _ (pow_mem hPiMem5 (m + 1)) _ (trace_mem_of_isIntegral ((hIterateIntegral R E he m).mul (hb i))) _
    (trace_mem_of_isIntegral ((hIterateIntegral R' E' hIntegral55 m).mul (hc i))) _ (trace_mem_of_isIntegral (mul_mem a₂.2 (isIntegral_of_le6 l' (hc i)) : _ ∈ B)) (by
      rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, ← map_sub, ← sub_mul, h₂, smul_mul_assoc, LinearMap.map_smul_of_tower])
  have hScaledSumMemB : ∑ i, o i • d • u i ∈ B := sum_mem fun i _ => ForAllBoundedChartTorusData _ (hoMem i) _ (hd i)
  have hIterateMemB := (N^[m] E).2
  have hDiffMemSup : (N^[m] E).1 - π • (π ^ m / d) • ∑ i, o i • d • u i ∈ Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i) := by
    rw [ex (N^[m] E).1, smul_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.mem_sup_right (Submodule.sum_mem_iSup fun i => ⟨w i, hwMem10 i, ?_⟩)
    rw [smul_comm (o i), smul_smul, mul_assoc, div_mul_cancel₀ _ d0, ← pow_succ', ← smul_assoc, ← ho, ← sub_smul, sub_sub_cancel]
    rfl
  generalize (N^[m] E).1 = x at *
  generalize ∑ i, o i • d • u i = g at *
  have hScaledMemB := hSmulMemB _ hPiPowDivDMemV _ hScaledSumMemB
  have hSubMemB := sub_mem hIterateMemB (hSmulMemB _ hPiMem5 _ hScaledMemB)
  have pi : algebraMap k L π⁻¹ * algebraMap k L π = 1 := by rw [← map_mul, inv_mul_cancel₀ hPiNe5, map_one]
  have hMapDivMulD : algebraMap k L (π ^ m / d) * algebraMap k L d = algebraMap k L π ^ m := by
    rw [← map_mul, div_mul_cancel₀ _ d0, map_pow]
  refine (hε _ hDiffMemSup _ (sub_mem hDiffMemSup (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))) hSubMemB (sub_mem hSubMemB (one_mem _)) _
    (hValDivLt.trans_le (hε' 0)) ⟨_, hSmulMemB _ hPiMem5 _ (sub_mem (hSmulMemB _ hDMemV _ a₁.2) (mul_mem hScaledSumMemB (add_mem hIterateMemB (sub_mem hSubMemB (one_mem _))))), ?_⟩).imp
    (fun k => ?_) fun k => ?_
  · simp only [Algebra.smul_def, map_pow] at h₁ ⊢
    linear_combination h₁ - algebraMap k L π * a₁ * hMapDivMulD
  all_goals
    have := sub_mem (add_mem k hScaledMemB) a₃.2
    refine (show _ ∈ B from Set.mem_of_eq_of_mem ?_ this)
    simp only [Algebra.smul_def]
    linear_combination -algebraMap _ L π⁻¹ * h₃ + (algebraMap _ L (π ^ m / d) * g - a₃) * pi

end PureShimura2.AsympMonotone.T
