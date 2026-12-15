/- Reading edition
Extracts square roots of power series and embeds rational function fields into Laurent
series by a shifted variable, giving Laurent embeddings of double covers centered at a
given rational point.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace laurent_point_embedding_holds

theorem exists_sqrt_powerSeries {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (c : PowerSeries k) (b : k)
    (hb : b ≠ 0) (hc : PowerSeries.constantCoeff c = b ^ 2) :
    ∃ s : PowerSeries k, s ^ 2 = c ∧ PowerSeries.constantCoeff s = b := by
  have h1 : Polynomial.eval (PowerSeries.C b) (Polynomial.X ^ 2 - Polynomial.C c) ∈
      Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [hc]
  have h3 : IsUnit ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)}))
      (Polynomial.eval (PowerSeries.C b)
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C c)))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hb]
    rw [one_add_one_eq_two]
    exact h2
  obtain ⟨s, hs, hsSubMem⟩ := HenselianRing.is_henselian
    (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
    (Polynomial.X ^ 2 - Polynomial.C c) (Polynomial.monic_X_pow_sub_C c two_ne_zero)
    (PowerSeries.C b) h1 h3
  refine ⟨s, ?_, ?_⟩
  · have := hs.eq_zero
    simpa [sub_eq_zero] using this
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hsSubMem
    simpa [sub_eq_zero] using hsSubMem

theorem order_and_coeff_zero_of_constant_ne_zero {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have hsSeriesNeZero : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists hsSeriesNeZero).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def polynomialToLaurentSeries3 (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem polynomial_to_laurent_series_eq_coe {k : Type} [Field k] (p : k[X]) :
    polynomialToLaurentSeries3 k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (polynomialToLaurentSeries3 k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [polynomialToLaurentSeries3, LaurentSeries.algebraMap_apply]
    · simp [polynomialToLaurentSeries3]
  exact DFunLike.congr_fun e p

theorem polynomial_to_laurent_series_injective {k : Type} [Field k] : Function.Injective (polynomialToLaurentSeries3 k) := by
  intro p q h
  rw [polynomial_to_laurent_series_eq_coe, polynomial_to_laurent_series_eq_coe] at h
  exact Polynomial.coe_injective k (HahnSeries.ofPowerSeries_injective h)

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (polynomialToLaurentSeries3 k).comp (Polynomial.aeval (X + C a))

theorem shift_injective4 {k : Type} [Field k] (a : k) : Function.Injective (shift a) := by
  intro p q h
  have h' := polynomial_to_laurent_series_injective h
  have e : ∀ r : k[X], (Polynomial.aeval (X + C a) r).comp (X - C a) = r := by
    intro r
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_assoc]
    simp
  rw [← e p, ← e q]
  exact congrArg _ h'

theorem shift_X {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, polynomial_to_laurent_series_eq_coe, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem exists_shifted_laurent_embedding {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (hx : Transcendental k x) (a : k) :
    ∃ φ : k⟮x⟯ →ₐ[k] k⸨X⸩, φ (IntermediateField.AdjoinSimple.gen k x) = shift a X := by
  have hφ : nonZeroDivisors k[X] ≤ (nonZeroDivisors k⸨X⸩).comap (shift a) := by
    intro p hp
    refine mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero hp ?_
    exact shift_injective4 a (h.trans (map_zero _).symm)
  refine ⟨(RatFunc.liftAlgHom (shift a) hφ).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : k⟮x⟯ →ₐ[k] RatFunc k), ?_⟩
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RatFunc.algEquivOfTranscendental_symm_gen,
    RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, map_one, div_one]

end laurent_point_embedding_holds

theorem laurent_point_embedding_holds : PointExpansionFromNormalForm := by
  intro hN k K _ _ _ G x y h2 hsep hRel hH a b hb hab
  have hfin := (hN k K G x y h2 hsep hRel hH).1
  obtain ⟨hx, hy2, htop⟩ := hH
  obtain ⟨φ, hφ⟩ := laurent_point_embedding_holds.exists_shifted_laurent_embedding x hx a
  obtain ⟨s, hsSq, hs0⟩ := laurent_point_embedding_holds.exists_sqrt_powerSeries h2
    ((G.comp (X + C a) : k[X]) : PowerSeries k) b hb (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simp [hab])
  set S := HahnSeries.ofPowerSeries ℤ k s with hS4
  set g : k⟮x⟯ := aeval (IntermediateField.AdjoinSimple.gen k x) G with hgDef
  have hg : algebraMap k⟮x⟯ K g = aeval x G := by
    rw [hgDef, ← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hφg : φ g = laurent_point_embedding_holds.shift a G := by
    rw [hgDef, ← Polynomial.aeval_algHom_apply, hφ, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply]
  have hS : S ^ 2 = laurent_point_embedding_holds.shift a G := by
    rw [hS4, ← map_pow, hsSq, ← laurent_point_embedding_holds.polynomial_to_laurent_series_eq_coe]
    simp [laurent_point_embedding_holds.shift, Polynomial.comp_eq_aeval]
  have hyg : aeval y (X ^ 2 - C g : (k⟮x⟯)[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hg, hy2, sub_self]
  have hyIntegral : IsIntegral k⟮x⟯ y := ⟨X ^ 2 - C g, monic_X_pow_sub_C g two_ne_zero, hyg⟩
  have hadj : IntermediateField.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact htop
  obtain ⟨pb, hgen⟩ : ∃ pb : PowerBasis k⟮x⟯ K, pb.gen = y :=
    ⟨(IntermediateField.adjoin.powerBasis hyIntegral).map
      ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv), rfl⟩
  have hMinpolyY : minpoly k⟮x⟯ y = X ^ 2 - C g := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyIntegral)
      (monic_X_pow_sub_C g two_ne_zero) (minpoly.dvd _ y hyg) ?_).symm
    rw [natDegree_X_pow_sub_C, ← hgen, pb.natDegree_minpoly, ← pb.finrank, hfin]
  let _ : Algebra k⟮x⟯ k⸨X⸩ := φ.toRingHom.toAlgebra
  have hRoot : aeval S (minpoly k⟮x⟯ pb.gen) = 0 := by
    rw [hgen, hMinpolyY, map_sub, map_pow, aeval_X, aeval_C, hS]
    show laurent_point_embedding_holds.shift a G - φ g = 0
    rw [hφg, sub_self]
  have hLiftY : pb.lift S hRoot y = S := by
    have := pb.lift_gen S hRoot
    rwa [hgen] at this
  have hLiftX : pb.lift S hRoot x = φ (IntermediateField.AdjoinSimple.gen k x) := by
    have e := (pb.lift S hRoot).commutes (IntermediateField.AdjoinSimple.gen k x)
    rwa [IntermediateField.AdjoinSimple.algebraMap_gen] at e
  have hsProp := laurent_point_embedding_holds.order_and_coeff_zero_of_constant_ne_zero s (by rw [hs0]; exact hb)
  have hcomm : ∀ r : k, pb.lift S hRoot (algebraMap k K r) = algebraMap k k⸨X⸩ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply k k⟮x⟯ K r, AlgHom.commutes]
    exact φ.commutes r
  refine ⟨{ toRingHom := (pb.lift S hRoot).toRingHom, commutes' := hcomm }, ?_, ?_, ?_, hb⟩
  · show pb.lift S hRoot x = _
    rw [hLiftX, hφ, laurent_point_embedding_holds.shift_X]
  · show (pb.lift S hRoot y).order = 0
    rw [hLiftY]
    exact hsProp.1
  · show (pb.lift S hRoot y).coeff 0 = b
    rw [hLiftY, hsProp.2, hs0]

end ArithmeticCore.MilnorWood2.Algebra3
