/- Reading edition
Lifts Laurent expansions across base change and identifies marked points through vanishing
ideals to prove uniqueness of splitting size and existence after field extension.
-/

import P.GeometricBounds.F.FinitePointedCurveQuotients
import P.GeometricBounds.R.ReducedQuotientGaloisSplitting
import P.Curves.W.WeightedCopyIngredientChain
import P.Curves.M.MarkedNodalFamiliesAndHeightInputs
import P.Curves.M.MarkedHeightUnderScalarExtension

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly
open MilnorWood2 CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem exists_section_eq_scaled_ratio {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : regularOff2 j) : ∃ f, j f = a.1 := by
  have : regularOff2 j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem eq_zero_of_inv_mem_valuation_lt_one {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : WeightedCopyFamily.BaseIngredients) {C : SmoothCurveData F}
include hG

theorem isClosed_singleton_of_vanishesAt {y : C.X} {f : C.field} (hf : f ≠ 0) (h : VanishesAt2 y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.hKernelInput F C
  obtain ⟨h1, h2, -⟩ := hG.vanishing_of_vanishing_on_generators F C y _ (he y).1
  exact h2.2 fun ht => hf (eq_zero_of_inv_mem_valuation_lt_one _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem vanishesAt_iff_eq_zero {y : C.X} {f : C.field} {c : F} (h : VanishesAt2 y (f - algebraMap F _ c)) :
    VanishesAt2 y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.hKernelInput F C
  obtain ⟨h1, -⟩ := hG.vanishing_of_vanishing_on_generators F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (eq_zero_of_inv_mem_valuation_lt_one _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem exists_ideal_of_point {x : C.RationalPoint2} {j} (hj : IsExpansion2 x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').IsIdeal2 j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (regularOff2 j ⧸ J) ∧ 0 < finrank F (regularOff2 j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, hIndexJ, h0, hr, hd⟩ := hG.divisor_ideal_exists F (Pair.mk C x {z} h h') j hj
  have := StepBounds.Divisor2.finite_quotient_from_cells hG.cells F _ _ J hA h0
  have hJNeTop : J ≠ ⊤ := fun ht => by
    have h1 := (hIndexJ 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((vanishesAt_iff_eq_zero hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 hJNeTop
  have hp : 0 < finrank F (regularOff2 j ⧸ J) := finrank_pos
  exact ⟨J, hIndexJ, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem mem_delta_of_ideal_vanishes {P : Pair F} {j I} (hj : IsExpansion2 P.x j) (hI : P.IsIdeal2 j I) {z : P.C.X}
    (hz : z ≠ P.x.centre2) (h : ∀ f (a : regularOff2 j), j f = a.1 → a ∈ I → VanishesAt2 z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.divisor_ideal_exists F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := exists_section_eq_scaled_ratio j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := exists_section_eq_scaled_ratio j a
  have hc : IsClosed {z} := isClosed_singleton_of_vanishesAt hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, hIndexJ, -, -, hd'⟩ := hG.divisor_ideal_exists F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := exists_section_eq_scaled_ratio j a
    rw [hIndexJ f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun hWitness => (hI f a hf).2 fun y hy => hWitness y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := exists_ideal_of_point hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.degree3 = P.C.hom.residueDegree z + P.degree3 := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : SmoothCurveData E} {p : C'.X ⟶ P.C.X} {x' : C'.RationalPoint2}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (regularOff2 j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : IsExpansion2 x' j'
  ring : regularOff2 j' = extend2 (regularOff2 j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  vanishing_of_vanishing_on_generators : ∀ y f, VanishesAt2 y (i f) ↔ VanishesAt2 (p y) f
  fibre : ∀ y, p y = P.x.centre2 ↔ y = x'.centre2

theorem Lift.map_eq_up_of_expansion {i j'} (L : Lift p x' j i j') {f} {a : regularOff2 j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, up_val, h]

section
variable [NumberField F] [NumberField E] (hG : WeightedCopyFamily.BaseIngredients)
include hG

omit [NumberField E] in
theorem Lift.mem_subsystem_iff {i j'} (L : Lift p x' j i j') (hj : IsExpansion2 P.x j) (hI : P.IsIdeal2 j I) {w : C'.X}
    (hw : w ≠ x'.centre2) : p w ∈ P.Δ ↔ ∀ f (a : regularOff2 j), j f = a.1 → a ∈ I → VanishesAt2 w (i f) :=
  ⟨fun h f a hf ha => (L.vanishing_of_vanishing_on_generators w f).2 ((hI f a hf).1 ha _ h),
    fun h => mem_delta_of_ideal_vanishes hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.vanishing_of_vanishing_on_generators w f).1 (h f a hf ha)⟩

variable (hE : LaurentExpansionBaseChange)
include hE

theorem nonempty_lift_int (hp : IsBaseChange2 p) (hx : p x'.centre2 = P.x.centre2) (hj : IsExpansion2 P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, hiBase, hiStep, hiCompat⟩ := hG.baseChange7 F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (hiBase a).symm
  obtain ⟨-, e, he⟩ := hG.hKernelInput E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance hiStep j hj.1
  have h4 : ∀ y, p y = P.x.centre2 → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (hiCompat y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (hiCompat y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (order_map_leadingCoeff_map _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.centre2).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem exists_lift_with_split_evaluations {n : ℕ} (σ : P.Split2 E n) (hj : IsExpansion2 P.x j) (hI : P.IsIdeal2 j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → regularOff2 j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, IsValue2 j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := nonempty_lift_int hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).centre2 ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have hWitness : ∀ k, IsValue2 j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), hWitness,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := exists_section_eq_scaled_ratio j a
  exact (vanishesAt_iff_eq_zero hG (hWitness k _ _ (L.map_eq_up_of_expansion hf))).1 ((L.vanishing_of_vanishing_on_generators _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem splitting_of_expansion_base_change (hG : WeightedCopyFamily.BaseIngredients) (hE : LaurentExpansionBaseChange) : SplittingProperties2 := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.hSectionAux3 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.divisor_ideal_exists F P j hj
  have hfin := StepBounds.Divisor2.finite_quotient_from_cells hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, hKGalois, -, -, hKSplit, hk₀, -⟩ := StepBounds.Divisor2.exists_galois_splitting_factorial F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := Approximation3.CommonExtension.exists_common_numberField_extension2 F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (regularOff2 j ⧸ I)) → regularOff2 j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (postcomp_scalar_tower_injective M).comp hKSplit, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := exists_section_eq_scaled_ratio j a₀
  have hf0NeZero : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, hWitness, hz⟩ := exists_lift_with_split_evaluations hG hE σ hj hI
    refine le_antisymm (by simpa using card_le_finrank_quotient (I := I) ((restrict_algHom_injective L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = ultraproduct_transfer L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := surjective_of_order_nonpos hA.2.1 L.ring (ψ k)
      have hIndexJ : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← restriction_apply, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.divisor_of_radical_ideal E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => hf0NeZero (by
        have h1 := hIndexJ a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.map_eq_up_of_expansion hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := exists_section_eq_scaled_ratio j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.mem_subsystem_iff hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.map_eq_up_of_expansion hg)).1 (hIndexJ a ha) w hw)
        exact (vanishesAt_iff_eq_zero hG (hWitness l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.curve_base_change_properties F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).centre2 = P.x.centre2 := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := nonempty_lift_int hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => surjective_of_order_nonpos hA.2.1 L.ring (ψ k)
  have hWitness : ∀ k, IsValue2 j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.centre2 ≠ (e₀ P.x).centre2 := fun k h =>
    (e.symm (χ k)).2 ((hG.injectivity M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).centre2 := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.mem_subsystem_iff hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using isClosed_singleton_of_vanishesAt hG ((map_ne_zero i).2 hf0NeZero) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).centre2 ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, hIndexJ, -, hJEq, hJSpec, hJPrime, -⟩ := exists_ideal_of_point hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := StepBounds.Divisor2.exists_galois_splitting_factorial M _ J hJEq hJSpec
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := eq_of_exhaustive_quotient_algHoms (I := I) ((postcomp_scalar_tower_injective N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := ultraproduct_transfer L.ring (θ ⟨0, hJPrime⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := exists_section_eq_scaled_ratio j a
        exact hθ _ _ ((hIndexJ _ _ (L.map_eq_up_of_expansion hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, hJPrime⟩ = (Algebra.ofId M N).comp (χ k) := restrict_algHom_injective L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (mem_delta_of_ideal_vanishes hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above hIndexJ (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, hJPrime⟩ b hb
    rw [h3] at h4
    exact (vanishesAt_iff_eq_zero hG (hWitness k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.mem_subsystem_iff hG hj hI (hy k)).2 fun f a hf ha => (vanishesAt_iff_eq_zero hG (hWitness k _ _ (L.map_eq_up_of_expansion hf))).2 ?_
    rw [← restriction_apply, hχ, hk k a ha]

theorem splitting_of_section_reductions : SectionHeightReductions → WeightedCopyFamily.BaseIngredients → WeightedCopyFamily.AuxiliaryParameterEstimates → SplittingProperties2 := fun s hG _ =>
  splitting_of_expansion_base_change hG (s.xi2 hG.toArithmeticPrerequisites (s.nu5 hG.toArithmeticPrerequisites))

end ArithmeticCore.SmoothCurveData.MainAssembly
