/- Reading edition
Counts distinct power classes by adjoining roots, bounding extension degrees and
discriminant support, and controlling how many classes yield the same field.
-/

import P.ExplicitBounds.F.FieldCountingReductionStatements

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions.RootExtensions
open ArithmeticCore ArithmeticCore.Variants2 ArithmeticCore.Variants2.ExplicitConstants2 ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 NumberField Module IntermediateField
  Polynomial CountingFields2

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem isIntegral_of_pow_eq_algebraMap (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem finrank_adjoin_le_of_pow_eq (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (isIntegral_of_pow_eq_algebraMap hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem finiteDimensional_adjoin_root (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (isIntegral_of_pow_eq_algebraMap hl h)

theorem adjoin_simple_gen_eq_top (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have hMapAdjoinGen : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [hMapAdjoinGen]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem number_field_adjoin_of_pow_eq (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := finiteDimensional_adjoin_root hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def restrictScalarsRingEquiv (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem finiteDimensional_restricted_adjoin (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := number_field_adjoin_of_pow_eq hl h
  (NumberField.of_ringEquiv _ _ (restrictScalarsRingEquiv K⟮θ⟯)).to_finiteDimensional

def rootSubfield (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : EmbeddedNumberField :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, finiteDimensional_restricted_adjoin hl h⟩

def rootSubfieldEquiv (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (rootSubfield hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := restrictScalarsRingEquiv K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem discr_root_subfield (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (rootSubfield hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (rootSubfieldEquiv hl h)).symm

theorem prime_dvd_root_discr_imp_dvd_mul (root : FieldCounting.DiscriminantTools.RootExtensionDiscriminantSupport) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : FieldCounting.DiscriminantTools.HasPowerValuationsAwayFrom m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (rootSubfield hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := number_field_adjoin_of_pow_eq hl h
  rw [discr_root_subfield hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (adjoin_simple_gen_eq_top θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem card_radical_subfield_fiber_le (roots : FieldCounting.DiscriminantTools.RadicalClassesPerExtensionBound) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => rootSubfield hl (z i) (hθ i) = rootSubfield hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => rootSubfield hl (z i) (hθ i) = rootSubfield hl (z i₀) (hθ i₀)
  have := finiteDimensional_adjoin_root hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have hThetaNeZero : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => hThetaNeZero i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (hThetaNeZero j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (finrank_adjoin_le_of_pow_eq hl (hθ i₀))

theorem finrank_root_subfield (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (rootSubfield hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := finiteDimensional_adjoin_root hl h
  rw [← (rootSubfieldEquiv hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

theorem rpow_one_div_succ_le_self {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end ArithBounds.CountingFieldsBounds2.FieldCountReductions.RootExtensions

namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions
open ArithmeticCore ArithmeticCore.Variants2 ArithmeticCore.Variants2.ExplicitConstants2 ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 NumberField Module CountingFields2
  RootExtensions

theorem power_classes_of_unramified_outside : PowerClassesFromUnramifiedOutside := by
  intro C root roots hRestrictedRamificationCount d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have hDPos : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → EmbeddedNumberField := fun i => RootExtensions.rootSubfield hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have hFibreCardBound : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact RootExtensions.card_radical_subfield_fiber_le roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ hFibreCardBound
  have hFinrankMultiple : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, RootExtensions.finrank_adjoin_le_of_pow_eq hl (hθ i),
        by rw [RootExtensions.finrank_root_subfield hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : EmbeddedNumberField => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := hRestrictedRamificationCount (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨hFMem, hDegreeQuotientEq⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := hFinrankMultiple F hFMem
      rw [hk, Nat.mul_div_cancel_left _ hDPos] at hDegreeQuotientEq
      rw [hk, hDegreeQuotientEq]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hFMem
      exact RootExtensions.prime_dvd_root_discr_imp_dvd_mul root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set EmbeddedNumberField).MapsTo (fun F : EmbeddedNumberField => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, hFinrankEq⟩ := hFinrankMultiple F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [hFinrankEq, Nat.mul_div_cancel_left _ hDPos]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have hOneLeLReal : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hLPowEpsLe : (l : ℝ) ^ ε ≤ l := RootExtensions.rpow_one_div_succ_le_self hOneLeLReal g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (powerClassCountConstant C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [powerClassCountConstant]

end ArithBounds.CountingFieldsBounds2.FieldCountReductions

end

end
