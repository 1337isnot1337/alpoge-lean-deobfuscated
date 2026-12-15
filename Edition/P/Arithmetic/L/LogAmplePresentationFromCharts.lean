/- Reading edition
Develops closure properties of subring units and chart membership criteria, then proves
that the chart morphism is ample with an explicit presentation, assembling the log-ample
presentation property.
-/

import P.Arithmetic.H.HypothesisBundleChainSecondHalf
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

noncomputable section
namespace ArithmeticCore.Pipeline
open Polynomial CategoryTheory AlgebraicGeometry SmoothCurveData
open scoped Classical Polynomial.Bivariate

namespace AmplePresentation

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem mul_unit2 (h : IsSubringUnit C x) (h' : IsSubringUnit C x') : IsSubringUnit C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem isUnit_of_valuation_eq_one3 (h : IsSubringUnit C x) : IsSubringUnit C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem pow5 (h : IsSubringUnit C x) (n : ℕ) : IsSubringUnit C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem isSubringUnit_mono (h : IsSubringUnit C x) (le : C ≤ C') : IsSubringUnit C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem is_subring_unit_of_mul_right (h : IsSubringUnit C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : IsSubringUnit C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : ProperIntegralModel F) {y : M.X} {f : M.X.functionField}

theorem mem_subsystem_iff : f ∈ localRing2 y ↔ M.ι f ∈ M.CoordPolynomial y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem preimage_basic_open_iff_is_unit : IsUnitAt2 y f ↔ IsSubringUnit (M.CoordPolynomial y) (M.ι f) := by
  rw [IsUnitAt2, IsSubringUnit, mem_subsystem_iff M, mem_subsystem_iff M, map_inv₀, _root_.map_ne_zero]

theorem exists_isUnit {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.CoordPolynomial y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, IsSubringUnit (M.CoordPolynomial y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := WeightedCopyFamily.RationalFunctionLocalRings.algebra_map_injective y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (preimage_basic_open_iff_is_unit M).1 ((WeightedCopyFamily.RationalFunctionLocalRings.isUnitAt_algebraMap_iff2 _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → coordinateData.V.Place2 K L} {d : Derivation K L L}
  {k : ℕ} {A : FiniteChartCover Q d k}

theorem val_mem_of_coeff_mem (c : GaussianRayAgreement K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [GaussianRayAgreement.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem div_mem_regularSubalgebra (Δ : ChartFamily K L m) {R : Subring K} {x : L} (h : InSubringSpan R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebraMap_mem_gen (ha i)) (mem_gen_of_mem ⟨i, rfl⟩)

theorem clear (Δ : ChartFamily K L m) {R : Subring K} {b : Bool} (h : InSubringSpan R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := div_mem_regularSubalgebra Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact algebraMap_mem_gen ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact mem_gen_of_mem ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : ProperAtlasModel A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.IsChartCompatible l g fun c => c.chartRatio Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem mem_chart_open_iff {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (wittForm A.ρ j) b ≤ S.X.CoordPolynomial y :=
  ((S.chart2 j hj).2.1 b).2.2.2 y

include hj in
theorem exists_mem_chart_of_image_mem {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.chart2 j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem isUnit_ratio {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    IsSubringUnit (S.X.CoordPolynomial y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (mem_chart_open_iff S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have hChartMem : ∀ c ∈ (A.Δ j).toImportedCharts b, c.φ ∈ S.X.CoordPolynomial y ∧ c.z ∈ S.X.CoordPolynomial y ∧ c.val c.h ∈ S.X.CoordPolynomial y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.chart2 b c hc
    have hφ : c.φ ∈ S.X.CoordPolynomial y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, val_mem_of_coeff_mem c _ (fun i i' => le (algebraMap_mem_gen (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := exists_isUnit S.X _ _ (fun c hc => mul_mem (le (hβ c)) (hChartMem c hc).2.2) e
  have u' := is_subring_unit_of_mul_right u (le (hβ c)) (hChartMem c hc).2.2
  have lc : c.ring (wittForm A.ρ j) ≤ S.X.CoordPolynomial y := gen_le_iff.2 ⟨fun a ha => le (algebraMap_mem_gen ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(hChartMem c hc).1, (hChartMem c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have hValBound := isSubringUnit_mono (G.chart2 b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have hNeParts := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, hNeParts.1, hNeParts.2, (div_ne_zero_iff.1 hValBound.1).1⟩
  convert mul_unit2 hValBound (isUnit_of_valuation_eq_one3 (pow5 u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem exists_section_eq_scaled_ratio (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := isUnit_ratio S hg hj ((S.chart2 j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem isAmple (hk : 0 < k) : IsAmple2 S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := exists_mem_chart_of_image_mem S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.chart2 j hj).2.1 b
  obtain ⟨a, haMem, hBasicLe⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := exists_section_eq_scaled_ratio S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (wittForm A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' regularFunctions (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, IsSubringUnit (S.X.CoordPolynomial z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← preimage_basic_open_iff_is_unit, Scheme.mem_basicOpen _ a z hz, ← WeightedCopyFamily.RationalFunctionLocalRings.isUnitAt_algebraMap_iff2,
      WeightedCopyFamily.RationalFunctionLocalRings.algebraMap_germ_eq_generic_germ hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (isUnit_ratio S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [preimage_basic_open_iff_is_unit, e]
    exact mul_unit2 (pow5 (isUnit_ratio S hg hj hy).1 _) ((key y hy).2 hBasicLe)
  obtain ⟨b', hz⟩ := exists_mem_chart_of_image_mem S hj hz
  obtain ⟨u, -, -, n⟩ := isUnit_ratio S hg hj hz
  have le := (mem_chart_open_iff S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have hLe := le (div_mem_regularSubalgebra _ hu b')
  rw [mem_subsystem_iff, preimage_basic_open_iff_is_unit, e]
  refine ⟨e' ▸ mul_mem m1 hLe, fun hs => ?_⟩
  have hDivMem := is_subring_unit_of_mul_right (e' ▸ hs) m1 hLe
  have hzMemU : z ∈ S.U j b := (mem_chart_open_iff S hj).2 (gen_le_iff.2 ⟨fun a ha => le (algebraMap_mem_gen ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (mem_gen_of_mem ⟨i, rfl⟩)) hDivMem.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact haMem ((key z hzMemU).1 (is_subring_unit_of_mul_right hs (pow_mem (isUnit_ratio S hg hj hzMemU).1.2.1 _) ((mem_chart_open_iff S hj).1 hzMemU hβ)))

theorem exists_presentation : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), IsPresentation2 g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => exists_section_eq_scaled_ratio S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (mem_chart_open_iff S h₀).1 ((S.chart2 j₀ h₀).2.1 false).2.1 (algebraMap_mem_gen (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := exists_mem_chart_of_image_mem S hj hV
  obtain ⟨u, n1, hNeParts, hyProp⟩ := isUnit_ratio S hg hj hy
  have le := (mem_chart_open_iff S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [mem_subsystem_iff, e1]
    exact le (div_mem_regularSubalgebra _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [preimage_basic_open_iff_is_unit, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self hyProp]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [mem_subsystem_iff, e2]
    exact mul_mem u.2.2 (le (algebraMap_mem_gen (A.glue j hj _ (τ i).1.2).1))
  · rw [preimage_basic_open_iff_is_unit, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact isUnit_of_valuation_eq_one3 u

end AmplePresentation

theorem log_ample_of_etale_marking (_h : HypEtaleMarking) : LogAmplePresentation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨AmplePresentation.isAmple S hg hk, AmplePresentation.exists_presentation S hg⟩

end ArithmeticCore.Pipeline
