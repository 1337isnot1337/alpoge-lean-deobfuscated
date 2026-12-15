/- Reading edition
Proves closure of chart functions under finite sums, scalars and determinants. Also covers
C¹ regularity, frame derivatives, kernel vectors of linear families and the real–imaginary
split, which together establish the adjoint-pairs package.
-/

import Mathlib
import P.AdditionalResults.C.ChartFunctionCalculusRules

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.AdjointBasics

open Metric Set Module Filter Topology ChartCalculus

theorem chart_fn_finset_sum {X ι : Type} {C : LocalAlgebraicChart X} {d : ℕ} (s : Finset ι) {f : ι → X → ℝ}
    (h : ∀ i, ArithmeticCompatibleForms C d (f i)) : ArithmeticCompatibleForms C d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .congr (fun x _ => by simp) (.mono (Nat.zero_le _) (.const 0))
  | insert a s ha ih => exact .congr (fun x _ => by rw [Finset.sum_insert ha]) (.add (h a) ih)

theorem chart_fn_const_mul {X : Type} {C : LocalAlgebraicChart X} {d : ℕ} {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) (c : ℝ) :
    ArithmeticCompatibleForms C d (fun x => c * f x) := .mono (by omega) (.mul (.const c) h)

theorem chart_fn_det {X : Type} {C : LocalAlgebraicChart X} {d n : ℕ} (A : X → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ArithmeticCompatibleForms C d (fun x => A x i j)) : ArithmeticCompatibleForms C (n * d) (fun x => (A x).det) :=
  .congr (fun x _ => Matrix.det_apply' (A x))
    (chart_fn_finset_sum Finset.univ fun σ : Equiv.Perm (Fin n) => chart_fn_const_mul (chart_fn_finset_prod fun i => h (σ i) i) _)

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem cont_diff_on_of_chart_fn {C : LocalAlgebraicChart X} (hC : IsCOneChart C) {d : ℕ} {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) :
    ContDiffOn ℝ 1 f C.U := by
  induction h with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | mono _ _ h1 => exact h1
  | congr he _ h1 => exact h1.congr he

theorem differentiable_at_of_chart_fn {C : LocalAlgebraicChart X} (hC : IsCOneChart C) {d : ℕ} {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) {x : X}
    (hx : x ∈ C.U) : DifferentiableAt ℝ f x :=
  ((cont_diff_on_of_chart_fn hC h).differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hx)

noncomputable def co [FiniteDimensional ℝ V] {ι : Type} (B : Basis ι ℝ V) (i : ι) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (B.coord i)

theorem coord_eq_repr [FiniteDimensional ℝ V] {ι : Type} (B : Basis ι ℝ V) (i : ι) (v : V) :
    co B i v = B.repr v i := rfl

theorem cont_diff_on_of_poly_map [FiniteDimensional ℝ V] {C : LocalAlgebraicChart X} (hC : IsCOneChart C) {d : ℕ} {F : X → V}
    (h : IsPolyMap C d F) : ContDiffOn ℝ 1 F C.U := by
  let B := Module.finBasis ℝ V
  have : F = fun x => ∑ i, co B i (F x) • B i := by
    funext x; exact (B.sum_repr (F x)).symm
  rw [this]
  exact ContDiffOn.sum fun i _ => (cont_diff_on_of_chart_fn hC (h (co B i))).smul contDiffOn_const

theorem chart_fn_fderiv_frame {C : LocalAlgebraicChart X} {α : ℕ} {ξ : X → X →L[ℝ] X} (hC : AdmissibleFrame C α ξ) {d : ℕ} {f : X → ℝ}
    (h : ArithmeticCompatibleForms C d f) (e : X) : ArithmeticCompatibleForms C (d + α) (fun x => fderiv ℝ f x (ξ x e)) := by
  induction h with
  | const c => exact .congr (fun x _ => by simp) (.mono (Nat.zero_le _) (.const 0))
  | gen hg => exact .mono (by omega) (hC.frame _ hg e)
  | add hf hg h1 h2 =>
    refine .congr (fun x hx => ?_) (.add h1 h2)
    rw [fderiv_fun_add (differentiable_at_of_chart_fn hC.smooth hf hx) (differentiable_at_of_chart_fn hC.smooth hg hx)]; rfl
  | mul hf hg h1 h2 =>
    refine .congr (fun x hx => ?_) (.add (.mono (by omega) (.mul hf h2)) (.mono (by omega) (.mul hg h1)))
    rw [fderiv_fun_mul (differentiable_at_of_chart_fn hC.smooth hf hx) (differentiable_at_of_chart_fn hC.smooth hg hx)]; rfl
  | mono hle _ h1 => exact .mono (by omega) h1
  | congr he _ h1 =>
    refine .congr (fun x hx => ?_) h1
    rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hC.smooth.1.mem_nhds hx) he)]

theorem det_to_matrix_ne_zero_iff_bijective {n : ℕ} {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (B : Basis (Fin n) ℝ E) (B' : Basis (Fin n) ℝ F) (f : E →ₗ[ℝ] F) :
    (LinearMap.toMatrix B B' f).det ≠ 0 ↔ Function.Bijective f := by
  constructor
  · intro h
    have := (LinearEquiv.ofIsUnitDet (f := f) (v := B) (v' := B') (isUnit_iff_ne_zero.2 h)).bijective
    have e : ⇑(LinearEquiv.ofIsUnitDet (f := f) (v := B) (v' := B') (isUnit_iff_ne_zero.2 h)) = f := by
      funext x; simp
    rwa [e] at this
  · intro h
    exact isUnit_iff_ne_zero.1 (LinearEquiv.isUnit_det (LinearEquiv.ofBijective f h) B B')

theorem exists_kernel_vector_field [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] {C : LocalAlgebraicChart X} {d : ℕ} (L : X → X →L[ℝ] V)
    (hL : ∀ e, IsPolyMap C d (fun x => L x e)) (hdim : finrank ℝ V + 1 = finrank ℝ X) :
    ∃ t : X → X, IsPolyMap C (finrank ℝ X * d) t ∧
      ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0) := by
  classical
  set m := finrank ℝ V with hm
  let B : Basis (Fin (m + 1)) ℝ X := Module.finBasisOfFinrankEq ℝ X hdim.symm
  let B' : Basis (Fin m) ℝ V := Module.finBasisOfFinrankEq ℝ V rfl
  let f : X → (X →ₗ[ℝ] ℝ) → X →ₗ[ℝ] (Fin (m + 1) → ℝ) := fun x l =>
    LinearMap.pi (Fin.cons l fun i => (B'.coord i).comp (L x).toLinearMap)
  let A : X → (X →ₗ[ℝ] ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun x l =>
    LinearMap.toMatrix B (Pi.basisFun ℝ _) (f x l)
  have hAZero : ∀ x l j, A x l 0 j = l (B j) := fun x l j => by
    simp [A, f, LinearMap.toMatrix_apply]
  have hAs : ∀ x l i j, A x l (Fin.succ i) j = co B' i (L x (B j)) := fun x l i j => by
    simp [A, f, LinearMap.toMatrix_apply, coord_eq_repr]
  let cofactor : X → Fin (m + 1) → ℝ := fun x j =>
    (-1) ^ (j : ℕ) * (Matrix.of fun i k => co B' i (L x (B (j.succAbove k)))).det
  let t : X → X := fun x => ∑ j, cofactor x j • B j
  have hlt : ∀ x (l : X →ₗ[ℝ] ℝ), l (t x) = (A x l).det := by
    intro x l
    rw [Matrix.det_succ_row_zero]
    simp only [t, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (A x l).submatrix Fin.succ j.succAbove =
        Matrix.of fun i k => co B' i (L x (B (j.succAbove k))) := by
      ext i k; exact hAs x l i _
    rw [this, hAZero]; simp only [cofactor]; ring
  refine ⟨t, fun l => ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · refine .congr (g := fun x => l (t x)) (f := fun x => ∑ j, l (B j) * cofactor x j) (fun x _ => ?_)
      (chart_fn_finset_sum _ fun j => chart_fn_const_mul (chart_fn_const_mul (.mono ?_ (chart_fn_det
        (fun x => Matrix.of fun i k => co B' i (L x (B (j.succAbove k))))
        fun i k => hL (B (j.succAbove k)) (co B' i))) ((-1) ^ (j : ℕ))) (l (B j)))
    · simp only [t, map_sum, map_smul, smul_eq_mul, mul_comm]
    · rw [← hdim]; nlinarith
  · refine B'.ext_elem fun i => ?_
    have := hlt x ((B'.coord i).comp (L x).toLinearMap)
    rw [Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
      (funext fun j => by rw [hAZero, hAs]; rfl)] at this
    simpa using this
  · intro hs hPos12
    have hk : finrank ℝ (LinearMap.ker (L x).toLinearMap) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (L x).toLinearMap
      rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
      omega
    obtain ⟨k, hkNeZero, hkSpan⟩ := finrank_eq_one_iff'.1 hk
    obtain ⟨j, hj⟩ : ∃ j, B.repr k.1 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hkNeZero (Subtype.ext (B.ext_elem fun i => by simpa using hc i))
    have hinj : Function.Injective (f x (B.coord j)) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hzKer : z ∈ LinearMap.ker (L x).toLinearMap := by
        rw [LinearMap.mem_ker]
        refine B'.ext_elem fun i => ?_
        simpa [f] using congrFun hz i.succ
      obtain ⟨c, hc⟩ := hkSpan ⟨z, hzKer⟩
      have hz' : z = c • k.1 := (congrArg Subtype.val hc).symm
      have h0 : B.repr z j = 0 := by simpa [f] using congrFun hz 0
      rw [hz', map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      rw [hz', (mul_eq_zero.1 h0).resolve_right hj, zero_smul]
    have := (det_to_matrix_ne_zero_iff_bijective B (Pi.basisFun ℝ _) _).2 ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [← hdim])).1 hinj⟩
    exact this ((hlt x _).symm.trans (by rw [hPos12, map_zero]))
  · intro hPos12 v
    obtain ⟨j, hj⟩ : ∃ j, B.repr (t x) j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hPos12 (B.ext_elem fun i => by simpa using hc i)
    have hb := (det_to_matrix_ne_zero_iff_bijective B (Pi.basisFun ℝ _) (f x (B.coord j))).1 (by
      have := hlt x (B.coord j); exact this ▸ hj)
    obtain ⟨z, hz⟩ := hb.2 (Fin.cons 0 fun i => B'.repr v i)
    exact ⟨z, B'.ext_elem fun i => by simpa [f] using congrFun hz i.succ⟩

theorem poly_map_complex_iff_re_im {X : Type} {C : LocalAlgebraicChart X} (d : ℕ) (f : X → ℂ) :
    IsPolyMap C d f ↔ ArithmeticCompatibleForms C d (fun x => (f x).re) ∧ ArithmeticCompatibleForms C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine .congr (fun x _ => ?_) (.add (chart_fn_const_mul h.1 (l 1)) (chart_fn_const_mul h.2 (l Complex.I)))
  have : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

end EffectiveZilberPink.K.AdjointBasics

namespace EffectiveZilberPink.K

open Module ChartCalculus AdjointBasics

theorem adjoint_pairs_proof : AdjointPairs := by
  intro X _ _ _ C
  refine ⟨fun hC V _ _ _ d F h => cont_diff_on_of_poly_map hC h, fun α ξ d f hC h e => chart_fn_fderiv_frame hC h e,
    fun V _ _ _ d L hL => ⟨fun hdim => ?_, exists_kernel_vector_field L hL⟩, poly_map_complex_iff_re_im, fun d f => ⟨fun h => h (.id ℝ ℝ),
      fun h l => ?_⟩, fun V _ _ d e L t hL ht l => ?_, fun d e f g hf hg => ?_⟩
  · let B := Module.finBasisOfFinrankEq ℝ X rfl
    let B' := Module.finBasisOfFinrankEq ℝ V hdim
    refine ⟨fun x => (LinearMap.toMatrix B B' (L x).toLinearMap).det, chart_fn_det _ fun i j => ?_,
      fun x => det_to_matrix_ne_zero_iff_bijective B B' _⟩
    exact .congr (fun x _ => by rw [LinearMap.toMatrix_apply]; rfl) (hL (B j) (co B' i))
  · refine .congr (fun x _ => ?_) (chart_fn_const_mul h (l 1))
    have : l (f x) = l (f x • (1 : ℝ)) := by simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  · let B := Module.finBasis ℝ X
    refine .congr (fun x _ => ?_) (chart_fn_finset_sum Finset.univ fun i => .mul (hL (B i) l) (ht (co B i)))
    show l (L x (t x)) = _
    conv_lhs => rw [← B.sum_repr (t x)]
    simp only [map_sum, map_smul, smul_eq_mul, coord_eq_repr, mul_comm]
  · obtain ⟨f1, f2⟩ := (poly_map_complex_iff_re_im d f).1 hf
    obtain ⟨g1, g2⟩ := (poly_map_complex_iff_re_im e g).1 hg
    exact (poly_map_complex_iff_re_im _ _).2 ⟨.congr (fun x _ => by rw [Complex.mul_re]; ring)
      (chart_fn_add_smul (.mul f1 g1) (.mul f2 g2) (-1)),
      .congr (fun x _ => by rw [Complex.mul_im]) (.add (.mul f1 g2) (.mul f2 g1))⟩

end EffectiveZilberPink.K
