/- Reading edition
Establishes finite descent and validity under ring maps for chart pair tables and shows
that the selected small and large factors are mutual inverses.
-/

module
public import P.Arithmetic.S.ScaledTablesAndLineClassDescent
public import P.Arithmetic.A.ArithmeticDataDescentAndValidity

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace ChartPairTables

variable (t : ChartPairTables s ψ φ R) (c : ChartPairSelection s ψ φ)

theorem map_map3 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.filtrationRingMap f).filtrationRingMap g = t.filtrationRingMap (g.comp f) := by
  simp only [filtrationRingMap, ChartBranchData.map_map3, ScaledChartTables.map_map3, RationalEquationData.map_map3,
    RingHom.comp_apply]

theorem small_map (f : R →+* S) (i : φ) : (t.filtrationRingMap f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem large_map (f : R →+* S) (i : φ) : (t.filtrationRingMap f).large c i = f (t.large c i) := by
  unfold large
  split_ifs <;> rfl

theorem constraint_coeffs_finite (i : ψ ⊕ φ) : (t.selectiveStack c i).Finite := by
  rcases i with i | i
  · exact RationalEquationData.constraint_coeffs_finite _ _ _ _
  · exact ((((t.classes.constraint_coeffs_finite _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem constraint_coeffs_map (f : R →+* S) (i : ψ ⊕ φ) : (t.filtrationRingMap f).selectiveStack c i = f '' t.selectiveStack c i := by
  rcases i with i | i
  · exact RationalEquationData.constraint_coeffs_map _ _ _ _ f
  · simp only [selectiveStack, Set.image_insert_eq, Set.image_union, small_map]
    rw [← ScaledChartTables.constraint_coeffs_map, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← ChartBranchData.quadruple_expression_map]
    rfl

theorem distinguished_factor_map (f : R →+* S) (i : ψ ⊕ φ) : (t.filtrationRingMap f).convolveMatrix c i = f (t.convolveMatrix c i) := by
  rcases i with i | i
  · rfl
  · simp only [convolveMatrix, large_map, map_mul, map_pow]
    rfl

theorem exists_finite_subring_data [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : ChartPairTables s ψ φ A, t'.filtrationRingMap A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨AlgebraicIntegers, hFamilyAux, hb⟩ := b.exists_finite_subring_data
  obtain ⟨zSym, hZPowAux, hk⟩ := k.exists_finite_subring_data
  choose ZilberPinkHolds2 hZNonneg2 hP using fun i => (P i).exists_finite_subring_data
  refine ⟨AlgebraicIntegers ∪ zSym ∪ (⋃ i, ZilberPinkHolds2 i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((hFamilyAux.union hZPowAux).union (Set.finite_iUnion hZNonneg2)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [filtrationRingMap, hb', hk', hP']
  rfl

variable {t c}

theorem Valid2.small_mul_large_eq_one (h : t.Valid2 c) (i : φ) : t.small c i * t.large c i = 1 := by
  unfold small large
  split_ifs
  · exact h.base.mulInvU
  · rw [mul_comm]; exact h.base.mulInvU

theorem Valid2.distinguished_factor_is_unit (h : t.Valid2 c) (i : ψ ⊕ φ) : IsUnit (t.convolveMatrix c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.mulInvU)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.small_mul_large_eq_one i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.mulInvQ)).pow _)

theorem Valid2.map (h : t.Valid2 c) (f : R →+* S) : (t.filtrationRingMap f).Valid2 c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  reduce_unit_pivot_row i := by
    change f _ = f _ ^ _
    rw [h.reduce_unit_pivot_row, map_pow]
  weightRange i k hk := by
    change f _ = f _ ^ _
    rw [h.weightRange i k hk, map_pow]
  part i j k hjk := by
    rw [small_map, show (t.filtrationRingMap f).base = t.base.filtrationRingMap f from rfl, ChartBranchData.value_map,
      ChartBranchData.value_map]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  complement2 i j k hjk := by
    rw [small_map]
    change f _ * f _ = _
    rw [← map_mul, h.complement2 i j k hjk]

theorem Valid2.of_jointly_injective_maps {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : JointlyDetectsZero f) (h : ∀ o, (t.filtrationRingMap (f o)).Valid2 c) : t.Valid2 c := by
  have hb : t.base.Valid2 := ChartBranchData.Valid2.of_jointly_injective_maps hf fun o => (h o).base
  refine ⟨hb, ScaledChartTables.Valid2.of_jointly_injective_maps hf hb fun o => (h o).classes,
    fun i => RationalEquationData.Valid2.of_jointly_injective_maps hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).reduce_unit_pivot_row i
    rw [map_pow]
    exact this
  · have := (h o).weightRange i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [small_map, show (t.filtrationRingMap (f o)).base = t.base.filtrationRingMap (f o) from rfl, ChartBranchData.value_map,
      ChartBranchData.value_map] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).complement2 i j k hjk
    rw [small_map] at this
    rw [map_mul]
    exact this

end ChartPairTables

end ArithmeticCore.FrobeniusProjectiveFiltration
