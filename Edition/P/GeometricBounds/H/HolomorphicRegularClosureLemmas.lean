/- Reading edition
Shows that holomorphic functions on the cover are closed under sums, products, powers,
inverses and composition, and that polynomially bounded regular functions form a similar
algebra with uniform growth bounds.
-/

import P.GeometricBounds.C.ComplexCoordinateAndPolynomialGrowthBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {f g : X → ℂ}

theorem isLocalSection_of_subset {O O' : Set (ComplexVec n)} {σ : ComplexVec n → X} (h : U.IsLocalSection O σ) (hOpen48 : IsOpen O') (hs : O' ⊆ O) :
    U.IsLocalSection O' σ := ⟨hOpen48, h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem tendsto_section_nhds_within {O : Set (ComplexVec n)} {σ : ComplexVec n → X} (h : U.IsLocalSection O σ) {ξ : ComplexVec n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem holomorphic_congr (hf : U.IsRegularAlong f) (h : EqOn f g U.Ω) : U.IsRegularAlong g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem holomorphic_const (c : ℂ) : U.IsRegularAlong fun _ => c := fun _ _ _ => differentiableOn_const c

theorem holomorphic_add (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem holomorphic_sub (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem holomorphic_mul (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem holomorphic_pow (hf : U.IsRegularAlong f) (k : ℕ) : U.IsRegularAlong fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem holomorphic_inv (hf : U.IsRegularAlong f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.IsRegularAlong fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem holomorphic_finset_prod {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.IsRegularAlong (F i)) :
    U.IsRegularAlong fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using holomorphic_const 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      holomorphic_mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem holomorphic_comp_proj {S : Set (ComplexVec n)} {u : ComplexVec n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.IsRegularAlong fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem holomorphic_eval_proj (Q : MvPolynomial (Fin n) ℂ) : U.IsRegularAlong fun x => MvPolynomial.eval (U.p x) Q :=
  holomorphic_comp_proj (differentiable_mv_polynomial_eval2 Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem growth_bound_raise_exponent {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + normSq2 (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + normSq2 (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := exists_pos_norm_eval_le U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := one_le_one_add_sum_norm_sq (U.p x)
  have h0 := one_add_sum_norm_sq_pos (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + normSq2 (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + normSq2 (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + normSq2 (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + normSq2 (U.p x)) ^ e := by gcongr

theorem regular_of_growth_bound (hf : U.IsRegularAlong f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + normSq2 (U.p x)) ^ m) : U.IsRegularFunction f := by
  obtain ⟨C', -, h'⟩ := growth_bound_raise_exponent h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem regular_bound_eventually (hf : U.IsRegularFunction f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact growth_bound_raise_exponent h k (by nlinarith [Nat.zero_le k])

theorem exists_uniform_regular_bound {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.IsRegularFunction (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => regular_bound_eventually (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := one_add_sum_norm_sq_pos (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem regular_congr (hf : U.IsRegularFunction f) (h : EqOn f g U.Ω) : U.IsRegularFunction g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨holomorphic_congr hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem regular_eval_proj (Q : MvPolynomial (Fin n) ℂ) : U.IsRegularFunction fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := exists_pos_norm_eval_le Q
  exact regular_of_growth_bound (holomorphic_eval_proj Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem regular_const (c : ℂ) : U.IsRegularFunction fun _ => c :=
  regular_of_growth_bound (holomorphic_const c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem regular_add (hf : U.IsRegularFunction f) (hg : U.IsRegularFunction g) : U.IsRegularFunction fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((regular_bound_eventually hf).and (regular_bound_eventually hg)).exists
  refine ⟨holomorphic_add hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem regular_mul2 (hf : U.IsRegularFunction f) (hg : U.IsRegularFunction g) : U.IsRegularFunction fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨holomorphic_mul hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem regular_sub (hf : U.IsRegularFunction f) (hg : U.IsRegularFunction g) : U.IsRegularFunction fun x => f x - g x :=
  regular_congr (regular_add hf (regular_mul2 (regular_const (-1)) hg)) fun x _ => by ring

theorem regular_pow (hf : U.IsRegularFunction f) (k : ℕ) : U.IsRegularFunction fun x => f x ^ k := by
  induction k with
  | zero => simpa using regular_const 1
  | succ k ih => simpa [pow_succ] using regular_mul2 ih hf

theorem regular_finset_sum {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.IsRegularFunction (F i)) :
    U.IsRegularFunction fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using regular_const 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      regular_add (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem regular_prod {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.IsRegularFunction (F i)) :
    U.IsRegularFunction fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using regular_const 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      regular_mul2 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem regular_inv_discriminant (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.IsRegularFunction fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  regular_of_growth_bound (holomorphic_inv (holomorphic_eval_proj U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end ArithmeticCore.MilnorWood2.ChartCover2
