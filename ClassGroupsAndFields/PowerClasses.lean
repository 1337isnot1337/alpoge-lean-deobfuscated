import ClassGroupsAndFields.Basic

/-!
# Power classes

Reading edition of project 11, `P.M41150` (lines 13–189). Given nonzero elements `z i`
distinct modulo `l`th powers whose valuations away from `m` are `l`th powers, choose an `l`th
root `θ i` in the algebraic closure. The field `K(θ i)` has degree `d * j` over `ℚ` for some
`j ≤ l`, and its discriminant has no prime factors outside `l * m`, so `UnramifiedOutsideCount`
bounds the possible fields. Each field arises from at most `l ^ l` classes, and summing the bounds
over the degrees gives `powerClassConstant`.
-/

noncomputable section

namespace ClassGroupsAndFieldsReading.PowerClasses

open NumberField Module IntermediateField Polynomial

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

-- Project 11 · P.M41150 · lines 13–14
theorem isIntegral_of_pow_eq (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

-- Project 11 · P.M41150 · lines 16–21
theorem finrank_adjoin_le_of_pow_eq (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (isIntegral_of_pow_eq hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

-- Project 11 · P.M41150 · lines 23–25
theorem finiteDimensional_adjoin_of_pow_eq (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (isIntegral_of_pow_eq hl h)

-- Project 11 · P.M41150 · lines 27–36
theorem adjoin_gen_eq_top (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have hmap : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [hmap]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

-- Project 11 · P.M41150 · lines 40–42
theorem numberField_adjoin_of_pow_eq (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    NumberField K⟮θ⟯ :=
  have := finiteDimensional_adjoin_of_pow_eq hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

-- Project 11 · P.M41150 · lines 46–53
def restrictScalarsRingEquiv (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

-- Project 11 · P.M41150 · lines 55–58
theorem finiteDimensional_restrictScalars_adjoin (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := numberField_adjoin_of_pow_eq hl h
  (NumberField.of_ringEquiv _ _ (restrictScalarsRingEquiv K⟮θ⟯)).to_finiteDimensional

-- Project 11 · P.M41150 · lines 60–61
def adjoinRootField (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : EmbeddedField :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, finiteDimensional_restrictScalars_adjoin hl h⟩

-- Project 11 · P.M41150 · lines 63–66
def adjoinRootFieldAlgEquiv (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    K⟮θ⟯ ≃ₐ[ℚ] (adjoinRootField hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := restrictScalarsRingEquiv K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

-- Project 11 · P.M41150 · lines 68–70
theorem discr_adjoinRootField (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (adjoinRootField hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (adjoinRootFieldAlgEquiv hl h)).symm

-- Project 11 · P.M41150 · lines 72–83
theorem adjoinRootField_discr_prime_dvd (root : RootExtensionDiscrSupport) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : HasPowerValuationsAwayFrom m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (adjoinRootField hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := numberField_adjoin_of_pow_eq hl h
  rw [discr_adjoinRootField hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (adjoin_gen_eq_top θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

-- Project 11 · P.M41150 · lines 85–110
open Classical in
theorem card_adjoinRootField_fiber_le_pow (roots : RadicalClassesPerExtension) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => adjoinRootField hl (z i) (hθ i) = adjoinRootField hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => adjoinRootField hl (z i) (hθ i) = adjoinRootField hl (z i₀) (hθ i₀)
  have := finiteDimensional_adjoin_of_pow_eq hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have theta_ne_zero : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => theta_ne_zero i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (theta_ne_zero j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (finrank_adjoin_le_of_pow_eq hl (hθ i₀))

-- Project 11 · P.M41150 · lines 112–115
theorem finrank_adjoinRootField (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (adjoinRootField hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := finiteDimensional_adjoin_of_pow_eq hl h
  rw [← (adjoinRootFieldAlgEquiv hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

-- Project 11 · P.M41150 · lines 117–122
theorem rpow_div_le_self {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end ClassGroupsAndFieldsReading.PowerClasses

namespace ClassGroupsAndFieldsReading

open NumberField Module PowerClasses

-- Project 11 · P.M41150 · lines 130–189
theorem powerClass_of_unramifiedOutside : PowerClassOfUnramifiedOutside := by
  intro C root roots hcount d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → EmbeddedField := fun i => PowerClasses.adjoinRootField hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have fiber_card_le : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact PowerClasses.card_adjoinRootField_fiber_le_pow roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ fiber_card_le
  have finrank_eq : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, PowerClasses.finrank_adjoin_le_of_pow_eq hl (hθ i),
        by rw [PowerClasses.finrank_adjoinRootField hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : EmbeddedField => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := hcount (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨hFT, hdeg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := finrank_eq F hFT
      rw [hk, Nat.mul_div_cancel_left _ hd_pos] at hdeg
      rw [hk, hdeg]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hFT
      exact PowerClasses.adjoinRootField_discr_prime_dvd root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set EmbeddedField).MapsTo (fun F : EmbeddedField => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, hfinrank⟩ := finrank_eq F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [hfinrank, Nat.mul_div_cancel_left _ hd_pos]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have hl_real : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hrpow_le : (l : ℝ) ^ ε ≤ l := PowerClasses.rpow_div_le_self hl_real g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (powerClassConstant C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [powerClassConstant]

end ClassGroupsAndFieldsReading
