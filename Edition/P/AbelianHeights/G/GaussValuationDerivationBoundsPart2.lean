/- Reading edition
Develops properties of Gauss valuations on polynomial evaluations and combines them with
Kähler differential expansions to bound derivatives of integral algebraic elements by the
bound on generator derivatives.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open Neron2 _root_.ArithmeticCore.AbelianHeights2.Dual Semistable2 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

namespace GaussDerivationBounds

theorem valuation_derivation_le_of_kaehler {K N : Type} [Field K] [Field N] [Algebra K N] [Algebra N ℂ] [Algebra K ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (D : Derivation K ℂ ℂ) {β : ℝ≥0} {g : ℕ} (t : Fin g → N)
    (y : N) (a : Fin g → N) (ha : ∀ i, w (algebraMap N ℂ (a i)) ≤ 1)
    (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β)
    (hD : KaehlerDifferential.D K N y = ∑ i, a i • KaehlerDifferential.D K N (t i)) :
    w (D (algebraMap N ℂ y)) ≤ β := by
  have key := congrArg (D.compAlgebraMap N).liftKaehlerDifferential hD
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul,
    Derivation.compAlgebraMap_apply] at key
  rw [key]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← one_mul β]
  exact mul_le_mul' (ha i) (hβ i)

theorem finiteDimensional_of_contains_base {K E N : Type} [Field K] [Field E] [Field N] [Algebra K N] [Algebra E N]
    [FiniteDimensional E N] (F : IntermediateField K N) (h : ∀ z, algebraMap E N z ∈ F) : FiniteDimensional F N := by
  let : Algebra E F := ((algebraMap E N).codRestrict F h).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite E F N

theorem nonempty_lift_int {E N : Type} [Field E] [Field N] [Algebra E N] [Algebra N ℂ] [Algebra E ℂ]
    [IsScalarTower E N ℂ] (w : Valuation ℂ ℝ≥0) (x : N) (q : ℂ[X])
    (hq : ∀ i, q.coeff i ∈ Set.range (algebraMap E ℂ) ∧ w (q.coeff i) ≤ 1)
    (h₀ : w (q.eval (algebraMap N ℂ x)) < 1) (h₁ : w (q.derivative.eval (algebraMap N ℂ x)) = 1) :
    ∃ p : E[X], (∀ i, w (algebraMap N ℂ (algebraMap E N (p.coeff i))) ≤ 1) ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).eval x)) < 1 ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).derivative.eval x)) = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : E[X], p.map (algebraMap E ℂ) = q := (lifts_iff_coeff_lifts q).2 fun i => (hq i).1
  have ev : ∀ r : E[X], algebraMap N ℂ ((r.map (algebraMap E N)).eval x) = (r.map (algebraMap E ℂ)).eval
      (algebraMap N ℂ x) := fun r => by
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply]
  refine ⟨p, fun i => ?_, by rwa [ev], by rwa [derivative_map, ev, ← derivative_map]⟩
  have := (hq i).2
  rwa [coeff_map, IsScalarTower.algebraMap_apply E N ℂ] at this

theorem valuation_subring_valuation_lt_one_iff {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt (x := x) (y := 1)).symm

theorem valuation_subring_valuation_eq_one_iff {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x = 1 ↔ v x = 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).eq_iff (r := x) (s := 1)).symm

variable [Algebra AlgebraicNumbers3 ℂ] {K : Ground2} {J : Type} {s : FinitePlace5} {w : Valuation ℂ ℝ≥0} {T : J → ℂ}

theorem aeval_mem_of_homogeneous (hG : IsGaussValuationAt2 s w T) (P : MvPolynomial J K) : w (MvPolynomial.aeval T P) =
    (P.map (algebraMap K AlgebraicNumbers3)).support.sup fun d => s.v ((P.map (algebraMap K AlgebraicNumbers3)).coeff d) := by
  rw [← hG, MvPolynomial.aeval_map_algebraMap]

theorem gauss_valuation_le_one_iff (hG : IsGaussValuationAt2 s w T) (P : MvPolynomial J K) :
    w (MvPolynomial.aeval T P) ≤ 1 ↔ ∀ d, s.v (algebraMap K AlgebraicNumbers3 (P.coeff d)) ≤ 1 := by
  rw [aeval_mem_of_homogeneous hG, Finset.sup_le_iff]
  refine ⟨fun h d => ?_, fun h d _ => ?_⟩
  · by_cases hd : d ∈ (P.map (algebraMap K AlgebraicNumbers3)).support
    · simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hd
      simp [hd]
  · rw [MvPolynomial.coeff_map]
    exact h d

theorem exists_base_value_eq_valuation_aeval (hG : IsGaussValuationAt2 s w T) (P : MvPolynomial J K) :
    ∃ c : K, w (MvPolynomial.aeval T P) = s.v (algebraMap K AlgebraicNumbers3 c) := by
  rw [aeval_mem_of_homogeneous hG]
  rcases (P.map (algebraMap K AlgebraicNumbers3)).support.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h fun d => s.v ((P.map (algebraMap K AlgebraicNumbers3)).coeff d)
    exact ⟨P.coeff d, by rw [hd, MvPolynomial.coeff_map]⟩

theorem gauss_valuation_attained_on_adjoin (hG : IsGaussValuationAt2 s w T) {z : ℂ} (hz : z ∈ adjoin K (Set.range T)) :
    ∃ c : K, w z = s.v (algebraMap K AlgebraicNumbers3 c) := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_range_iff (F := K) (i := T) (x := z)).1 hz
  obtain ⟨c₁, h₁⟩ := exists_base_value_eq_valuation_aeval hG r
  obtain ⟨c₂, h₂⟩ := exists_base_value_eq_valuation_aeval hG q
  exact ⟨c₁ / c₂, by rw [map_div₀, h₁, h₂, map_div₀, map_div₀]⟩

theorem gauss_valuation_le_one_iff_reindex (hG : IsGaussValuationAt2 s w T) {g : ℕ} (e : J ≃ Fin g) (P : MvPolynomial (Fin g) K) :
    w (MvPolynomial.aeval (T ∘ e.symm) P) ≤ 1 ↔ ∀ d, s.v (algebraMap K AlgebraicNumbers3 (P.coeff d)) ≤ 1 := by
  rw [← MvPolynomial.aeval_rename, gauss_valuation_le_one_iff hG]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · simpa [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] using h (d.mapDomain e.symm)
  · have hd : d = (d.mapDomain e).mapDomain e.symm := by
      rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact h _


theorem algebraic_independent_reindex_over_subfield (hT : AlgebraicIndependent AlgebraicNumbers3 T) {g : ℕ} (e : J ≃ Fin g) :
    AlgebraicIndependent K (T ∘ e.symm) :=
  (hT.comp _ e.symm.injective).restrictScalars (algebraMap K AlgebraicNumbers3).injective

theorem isScalarTower_intermediate {K : Ground2} {E' : IntermediateField K ℂ} (N : IntermediateField E' ℂ) :
    IsScalarTower K N ℂ :=
  .of_algebraMap_eq fun _ => rfl

theorem derivation_bound_on_integral (k : CountingPrerequisites) {K : Ground2} [NumberField K] {N : Type} [Field N] [Algebra K N] [Algebra N ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (wK : HeightOneSpectrum (𝓞 K)) (O : ValuationSubring N)
    (hO : ∀ x, x ∈ O ↔ w (algebraMap N ℂ x) ≤ 1) {g : ℕ} (t : Fin g → N) (hind : AlgebraicIndependent K t)
    (hfin : FiniteDimensional (adjoin K (Set.range t)) N) (hReduction53 : integralAtPlace wK t O)
    (hValEq14 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c))
    (hres : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ adjoin K (Set.range t)) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1)
    (D : Derivation AlgebraicNumbers3 ℂ ℂ) {β : ℝ≥0} (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β) (y : N)
    (hy : w (algebraMap N ℂ y) ≤ 1) : w (D (algebraMap N ℂ y)) ≤ β := by
  obtain ⟨O', hOSub, hRecover⟩ := k.chart_of_gauss_valuation K N g wK O t hind hfin hReduction53 hValEq14 hres
  have mem : ∀ x, x ∈ O' ↔ w (algebraMap N ℂ x) ≤ 1 := fun x => by
    rw [← SetLike.mem_coe, hOSub, SetLike.mem_coe, hO]
  obtain ⟨a, ha, hD⟩ := hRecover.span y ((mem y).2 hy)
  exact valuation_derivation_le_of_kaehler w (D.restrictScalars K) t y a (fun i => (mem _).1 (ha i)) hβ hD

end GaussDerivationBounds

open GaussDerivationBounds in
theorem derivation_bound_on_algebraic : CountingPrerequisites → GaussValuationTheory → DerivationBoundOnAlgebraic := by
  intro k gp _ K _ J _ s w T E M hG hE hEMem hM D β hβ y hyMem hy
  subst hE
  have hGp := (gp s J).2 w T hG
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (J ≃ Fin g) := ⟨Nat.card J, ⟨Finite.equivFin J⟩⟩
  let E' : IntermediateField K ℂ := adjoin K (Set.range T)
  have hyInt : IsIntegral E' y := (hM y hyMem).1.isIntegral
  let N : IntermediateField E' ℂ := E'⟮y⟯
  have : FiniteDimensional E' N := adjoin.finiteDimensional hyInt
  have := isScalarTower_intermediate N
  let f : N →ₐ[K] ℂ := IsScalarTower.toAlgHom K N ℂ
  obtain ⟨wK, hwK⟩ := (k.dual_auxiliary_reduction K (algebraMap K AlgebraicNumbers3)).2.1 s
  let liftedCoords : Fin g → N := fun i => algebraMap E' N ⟨T (e.symm i), subset_adjoin K _ ⟨_, rfl⟩⟩
  have hLifted : ∀ i, algebraMap N ℂ (liftedCoords i) = T (e.symm i) := fun i => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hCompEq : (fun i => f (liftedCoords i)) = T ∘ e.symm := funext hLifted
  let F : IntermediateField K N := adjoin K (Set.range liftedCoords)
  have hMemF : ∀ z : E', algebraMap E' N z ∈ F := by
    intro z
    have hle : E' ≤ F.map f := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨liftedCoords (e j), subset_adjoin K _ ⟨e j, rfl⟩, congrArg T (e.symm_apply_apply j)⟩
    obtain ⟨u, hu, huEq⟩ := hle z.2
    have : u = algebraMap E' N z := Subtype.ext huEq
    exact this ▸ hu
  have hfin : FiniteDimensional F N := finiteDimensional_of_contains_base F hMemF
  let v : Valuation N ℝ≥0 := w.comap (algebraMap N ℂ)
  let O := v.valuationSubring
  have hO : v.IsEquiv O.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have hMemM : ∀ x : N, (x : ℂ) ∈ M := by
    let M' : IntermediateField E' ℂ := { M with algebraMap_mem' := fun z => hEMem z.2 }
    have hNM : N ≤ M' := adjoin_simple_le_iff.2 hyMem
    exact fun x => hNM x.2
  have valuation_level_eq_one : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := (hM _ (hMemM x)).2.1
    obtain ⟨c, hc⟩ := gauss_valuation_attained_on_adjoin hG hz
    refine ⟨c, hO.eq_iff.1 ?_⟩
    change w (x : ℂ) = w (algebraMap K ℂ c)
    rw [hxz, hc, ← hGp.2.1]
    rfl
  have coefficientHom : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hq, hq₀, hq₁⟩ := (hM _ (hMemM x)).2.2 ((Valuation.mem_valuationSubring_iff v x).1 hx)
    obtain ⟨p, hp, hp₀, hp₁⟩ := nonempty_lift_int (E := E') w x q (fun i => ⟨⟨⟨_, (hq i).1⟩, rfl⟩, (hq i).2⟩) hq₀ hq₁
    refine ⟨p.map (algebraMap E' N), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact (Valuation.mem_valuationSubring_iff v _).2 (hp i)
    · rw [coeff_map]
      exact hMemF _
    · exact (valuation_subring_valuation_lt_one_iff v _).2 hp₀
    · exact (valuation_subring_valuation_eq_one_iff v _).2 hp₁
  have hCoordCondition4 : integralAtPlace wK liftedCoords O := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    change w (f (MvPolynomial.aeval liftedCoords P)) ≤ 1 ↔ _
    rw [MvPolynomial.comp_aeval_apply, hCompEq, gauss_valuation_le_one_iff_reindex hG e]
    exact forall_congr' fun d => hwK _
  have hind : AlgebraicIndependent K liftedCoords := by
    have hComp : ⇑f ∘ liftedCoords = T ∘ e.symm := hCompEq
    exact AlgebraicIndependent.of_comp f (hComp ▸ algebraic_independent_reindex_over_subfield hGp.1 e)
  have hGen : algebraMap N ℂ ⟨y, mem_adjoin_simple_self E' y⟩ = y := rfl
  have := derivation_bound_on_integral k w wK O (fun x => Valuation.mem_valuationSubring_iff v x) liftedCoords hind hfin hCoordCondition4 valuation_level_eq_one coefficientHom D
    (fun i => (hLifted i).symm ▸ hβ (e.symm i)) ⟨y, mem_adjoin_simple_self E' y⟩ (hGen.symm ▸ hy)
  rwa [hGen] at this

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
