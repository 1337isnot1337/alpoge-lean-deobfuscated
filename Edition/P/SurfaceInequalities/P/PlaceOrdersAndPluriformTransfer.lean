/- Reading edition
Develops order and upper-tail properties of places on function fields, including sums,
units and derivatives, and proves that pluriform conditions transfer to membership in the
frame filtration.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace pluriform_transfer_reduction_proof

open ArithmeticCore.ValuedFunctionFields

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem valuation_order_zero (P : Place5 k F) : P.order3 0 = 0 := by
  have h : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [Place5.order3, h, P.R.zero_mem]

theorem order_one13 (hL : FunctionFieldInputs) (P : Place5 k F) : P.order3 1 = 0 := by
  simpa using hL.valZero k F P 1 one_ne_zero

theorem valuation_order_inv (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : a ≠ 0) :
    P.order3 a⁻¹ = -P.order3 a := by
  have h := hL.existence3 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one13 hL] at h
  omega

theorem order_pow18 (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.order3 (a ^ n) = n * P.order3 a := by
  induction n with
  | zero => simp [order_one13 hL]
  | succ n ih =>
    rw [pow_succ, hL.existence3 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem mem_valuation_ring_iff_order_ge_zero (hL : FunctionFieldInputs) (P : Place5 k F) (a : F) : a ∈ P.R ↔ P.OrderAtLeast3 0 a :=
  hL.hMemIff k F P a

theorem bounded_mul67 (hL : FunctionFieldInputs) (P : Place5 k F) {m n : ℤ} {a b : F} (ha : P.OrderAtLeast3 m a)
    (hb : P.OrderAtLeast3 n b) : P.OrderAtLeast3 (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases hcNe9 : b = 0
  · left; simp [hcNe9]
  right
  rw [hL.existence3 k F P a b ha0 hcNe9]
  omega

theorem order_ge_add (hL : FunctionFieldInputs) (P : Place5 k F) {n : ℤ} {a b : F} (ha : P.OrderAtLeast3 n a)
    (hb : P.OrderAtLeast3 n b) : P.OrderAtLeast3 n (a + b) :=
  hL.dualSpan k F P n a b ha hb

omit [IsCurveFunctionField k F] in
theorem bounded_mono232 (P : Place5 k F) {m n : ℤ} {a : F} (ha : P.OrderAtLeast3 m a) (h : n ≤ m) : P.OrderAtLeast3 n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem ordGe_zero_algebraMap (hL : FunctionFieldInputs) (P : Place5 k F) (c : k) : P.OrderAtLeast3 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.valZero k F P c hc]

theorem order_ge_algebra_map_mul (hL : FunctionFieldInputs) (P : Place5 k F) {n : ℤ} (c : k) {a : F}
    (ha : P.OrderAtLeast3 n a) : P.OrderAtLeast3 n (algebraMap k F c * a) := by
  simpa using bounded_mul67 hL P (ordGe_zero_algebraMap hL P c) ha

theorem bounded_neg7 (hL : FunctionFieldInputs) (P : Place5 k F) {n : ℤ} {a : F} (ha : P.OrderAtLeast3 n a) :
    P.OrderAtLeast3 n (-a) := by
  have h := order_ge_algebra_map_mul hL P (-1) ha
  simpa using h

theorem bounded_sub8 (hL : FunctionFieldInputs) (P : Place5 k F) {n : ℤ} {a b : F} (ha : P.OrderAtLeast3 n a)
    (hb : P.OrderAtLeast3 n b) : P.OrderAtLeast3 n (a - b) := by
  rw [sub_eq_add_neg]
  exact order_ge_add hL P ha (bounded_neg7 hL P hb)

theorem bounded_sum27 (hL : FunctionFieldInputs) (P : Place5 k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.OrderAtLeast3 n (f i)) : P.OrderAtLeast3 n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.OrderAtLeast3 n) (fun _ _ ha hb => order_ge_add hL P ha hb) (Or.inl rfl) h

theorem one_add_ne_zero_order_zero (hL : FunctionFieldInputs) (P : Place5 k F) {t : F} (ht : P.OrderAtLeast3 1 t) :
    1 + t ≠ 0 ∧ P.order3 (1 + t) = 0 := by
  have h1 : P.OrderAtLeast3 0 (1 : F) := by simpa using ordGe_zero_algebraMap hL P (1 : k)
  have hNonzero : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.valZero k F P (-1) (by simp)] at ht
      omega
  refine ⟨hNonzero, ?_⟩
  have h0 : P.OrderAtLeast3 0 (1 + t) := order_ge_add hL P h1 (bounded_mono232 P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 hNonzero
  by_contra hc
  have h2 : P.OrderAtLeast3 1 (1 + t) := Or.inr (by omega)
  have h3 : P.OrderAtLeast3 1 ((1 + t) - t) := bounded_sub8 hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [order_one13 hL] at h3; omega

theorem inv_mem_of_ord_eq_zero (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : a ≠ 0) (h : P.order3 a = 0) :
    a⁻¹ ∈ P.R := by
  rw [mem_valuation_ring_iff_order_ge_zero hL]
  right
  rw [valuation_order_inv hL P ha, h]
  simp

theorem uniformizer_ne_algebra_map (hL : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuation_order_zero] at hz; omega
  · rw [hL.valZero k F P c hc] at hz; omega

theorem deriv_mem_of_uniformizer_deriv_eq_one (hL : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.latticeFrame k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem deriv_upperTail_one_of_two (hL : FunctionFieldInputs) (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.OrderAtLeast3 2 g) : P.OrderAtLeast3 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have hzNeZero6 : z ≠ 0 := by rintro rfl; rw [valuation_order_zero] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have hMemR : h ∈ P.R := by
    rw [mem_valuation_ring_iff_order_ge_zero hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.existence3 k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ hzNeZero6)),
      valuation_order_inv hL P (pow_ne_zero _ hzNeZero6), order_pow18 hL P hzNeZero6, hz]
    push_cast
    omega
  have hEhMem : E h ∈ P.R := deriv_mem_of_uniformizer_deriv_eq_one hL P hz E hE h hMemR
  have hzTail : P.OrderAtLeast3 1 z := Or.inr (le_of_eq hz.symm)
  have hEExpand2 : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [hEExpand2]
  have h1 : P.OrderAtLeast3 0 (algebraMap k F 2 * h + z * E h) := by
    refine order_ge_add hL P (order_ge_algebra_map_mul hL P 2 ((mem_valuation_ring_iff_order_ge_zero hL P h).mp hMemR)) ?_
    simpa using bounded_mul67 hL P (bounded_mono232 P hzTail (by norm_num)) ((mem_valuation_ring_iff_order_ge_zero hL P _).mp hEhMem)
  simpa using bounded_mul67 hL P hzTail h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F Qbar K]

theorem algebraicClosure_isAlgebraic : Algebra.IsAlgebraic F Qbar := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem mem_span_of (hS : SchemeInputs) (hFunctionField4 : SmoothCurveData.IsFunctionField2 F K₀)
    (hadj : IntermediateField.adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span Qbar (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F Qbar := algebraicClosure_isAlgebraic
  have hP := (hS.familyData F K₀ Qbar K hFunctionField4 inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F Qbar K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem exists_place_comap_eq (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (hNonzero : W ≠ ⊤) : ∃ P : Place5 Qbar K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F Qbar := algebraicClosure_isAlgebraic
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hImageMem : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have hImageMemB : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (hImageMem a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => hImageMemB a ha⟩
    by_contra haNotMem3
    have ha0 : a ≠ 0 := by rintro rfl; exact haNotMem3 W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left haNotMem3
    have hu : IsUnit (Subring.inclusion hle ⟨_, hImageMem _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, hWitness⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val hWitness
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have hvMem : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp hvMem
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact haNotMem3 hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact hImageMemB _ (hW c)
  have hQ : ∀ c : Qbar, algebraMap Qbar K c ∈ B := by
    intro c
    obtain ⟨p, hpMonic, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap Qbar K c) := by
      refine ⟨p.map g, hpMonic.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap Qbar K).comp (algebraMap F Qbar) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, algebraMapMem := hQ, ne_top := fun h => hNonzero ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section LocalParameters

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F Qbar K]

theorem basis_coefficients_regular_of_regular [Algebra.IsPushout F K₀ Qbar K] (P : Place5 Qbar K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : Place5 Qbar K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F Qbar) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap Qbar K (b i : Qbar) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F Qbar := algebraicClosure_isAlgebraic
  have : IsAlgClosure F Qbar := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F Qbar := IsAlgClosure.normal F Qbar
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] Qbar) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F Qbar K).comp (τ.liftNormal Qbar)) (fun _ _ => mul_comm _ _)
  have hFixBase : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have hLiftNormal : ∀ τ (c : Qbar),
      ψ τ (algebraMap Qbar K c) = algebraMap Qbar K (τ.liftNormal Qbar c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have hFixL : ∀ τ (c : L), ψ τ (algebraMap Qbar K (c : Qbar)) = algebraMap Qbar K (τ c) := by
    intro τ c
    rw [hLiftNormal]
    congr 1
    have := τ.liftNormal_commutes Qbar c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact hFixBase τ a
    let Q : Place5 Qbar K :=
      { R := P.R.comap (ψ τ : K →+* K)
        algebraMapMem := fun c => by
          rw [ValuationSubring.mem_comap]
          have := hLiftNormal τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.algebraMapMem _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap Qbar K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hFixL, hFixBase]
  have hcard : Fintype.card (L →ₐ[F] Qbar) = n := by
    rw [AlgHom.card F L Qbar, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] Qbar) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F Qbar (⇑b) e
  have hDetUnit : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F Qbar (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F Qbar).injective).mp h)
  let f := algebraMap Qbar K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have hWitness : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hDetUnit,
      Matrix.map_one f (map_zero f) (map_one f)]
  have hvEq : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [hvEq, hWitness]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.algebraMapMem _)

theorem exists_regular_base_expansion [Algebra.IsPushout F K₀ Qbar K] (P : Place5 Qbar K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span Qbar (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : Place5 Qbar K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → Qbar) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap Qbar K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F Qbar := algebraicClosure_isAlgebraic
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set Qbar)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hcMem : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, hcMem j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : Qbar) := by
    intro j
    have := congrArg (fun x : L => (x : Qbar)) (b.sum_repr ⟨c j, hcMem j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap Qbar K (b i : Qbar) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F Qbar K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : Qbar), k', basis_coefficients_regular_of_regular P hW y hy L b k' hrep, hrep⟩

variable [IsCurveFunctionField Qbar K]

theorem exists_place_different_restriction (hL : FunctionFieldInputs) (X : Frame Qbar K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : Place5 Qbar K) :
    ∃ Q : Place5 Qbar K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : Qbar, X.x ≠ algebraMap Qbar K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, hgZeroMem, hgZeroSpec⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : Qbar, algebraMap K₀ K g₀ ≠ algebraMap Qbar K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : Place5 Qbar K, Q.OrderAtLeast3 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.liftBound2 Qbar K _ h
    exact hgZeroSpec c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← mem_valuation_ring_iff_order_ge_zero hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := hgZeroMem
  rw [← h] at hg
  exact hg

theorem exists_regular_base_element_deriv_unit [Algebra.IsPushout F K₀ Qbar K] (hL : FunctionFieldInputs)
    (hSpanAll2 : ∀ y : K, y ∈ Submodule.span Qbar (Set.range (algebraMap K₀ K)))
    (X : Frame Qbar K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : Place5 Qbar K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.order3 z = 1)
    (E : Derivation Qbar K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.order3 (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, hQ0Prop⟩ := exists_place_different_restriction hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (Place5 Qbar K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact hQ0Prop rfl
  obtain ⟨y, hyProp, hyApprox⟩ := hL.weightEnergy Qbar K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.OrderAtLeast3 2 (y - z) := hyProp P (Finset.mem_singleton_self P)
  have hzMemR : z ∈ P.R := by rw [mem_valuation_ring_iff_order_ge_zero hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : Place5 Qbar K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases hQRel : Q = P
    · rw [hQRel]
      have hySplit : y = z + (y - z) := by ring
      rw [hySplit]
      exact add_mem hzMemR ((mem_valuation_ring_iff_order_ge_zero hL _ _).mpr (bounded_mono232 P hyz (by norm_num)))
    · rw [mem_valuation_ring_iff_order_ge_zero hL]
      refine hyApprox Q (by simpa using hQRel) ?_
      rintro rfl
      exact hQ0Prop hQ
  obtain ⟨n, β, k', hk', hrep⟩ := exists_regular_base_expansion (F := F) P hW y (hSpanAll2 y) hy
  have hEy : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨hNonzero, hValProp⟩ := one_add_ne_zero_order_zero hL P (deriv_upperTail_one_of_two hL P hz E hE hyz)
  rw [← hEy] at hNonzero hValProp
  by_contra hcon
  push Not at hcon
  have hTermTail : ∀ i, P.OrderAtLeast3 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.OrderAtLeast3 0 (E (algebraMap K₀ K (k' i))) :=
      (mem_valuation_ring_iff_order_ge_zero hL _ _).mp (deriv_mem_of_uniformizer_deriv_eq_one hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases hzNeZero6 : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl hzNeZero6
      · right
        have := hcon (k' i) (hk' i) hzNeZero6
        omega
  have hEyTail : P.OrderAtLeast3 1 (E y) := by
    rw [hrep, map_sum]
    refine bounded_sum27 hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact order_ge_algebra_map_mul hL P _ (hTermTail i)
  rcases hEyTail with h | h
  · exact hNonzero h
  · omega

theorem mem_weight_space_iff_map_mem (hL : FunctionFieldInputs) (hS : SchemeInputs) (hFunctionField4 : SmoothCurveData.IsFunctionField2 F K₀)
    (X : Frame Qbar K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    IsRegular3 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F Qbar := algebraicClosure_isAlgebraic
  have hP := (hS.familyData F K₀ Qbar K hFunctionField4 inferInstance hadj).1
  have hSpanAll2 := mem_span_of hS hFunctionField4 hadj
  have hMemIff13 : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : Place5 Qbar K, ∀ z : K, P.order3 z = 1 →
      P.OrderAtLeast3 ((w : ℤ) * P.order3 (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.spaceMono Qbar K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.valSub2 Qbar K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.valNeZero Qbar K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.valSub2 Qbar K X P z hz]
      simpa using this
  rw [hMemIff13]
  have hExistsDeriv : ∀ (P : Place5 Qbar K) (z : K), P.order3 z = 1 → ∃ E : Derivation Qbar K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.valMul2 Qbar K z (uniformizer_ne_algebra_map hL P hz)
    have h1 := hL.valInv Qbar K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := hExistsDeriv P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F Qbar K]
      exact P.algebraMapMem _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have hEExpand2 : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [hEExpand2]
    have h2 : P.OrderAtLeast3 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (mem_valuation_ring_iff_order_ge_zero hL _ _).mp (mul_mem hc (P.R.pow_mem (deriv_mem_of_uniformizer_deriv_eq_one hL P hz E hE _ hz₁) _))
    have h1 : P.OrderAtLeast3 ((w : ℤ) * P.order3 (X.D z)) (X.D z ^ w) := Or.inr (by rw [order_pow18 hL P hDz])
    simpa using bounded_mul67 hL P h1 h2
  · intro h W hW
    by_cases hWTop3 : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have hdOne : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [hWTop3]; exact ValuationSubring.mem_top _, φ,
        by rw [hWTop3]; exact ValuationSubring.mem_top _, by rw [hdOne]; simp⟩
    obtain ⟨P, hPProp⟩ := exists_place_comap_eq (K := K) W hW hWTop3
    obtain ⟨z, hz⟩ := hL.valNeZero Qbar K P
    obtain ⟨E, hE, hDE, hDz⟩ := hExistsDeriv P z hz
    obtain ⟨z₁, hz₁, hz1Prop, hz1Deriv⟩ :=
      exists_regular_base_element_deriv_unit (F := F) hL hSpanAll2 X hx P (by rw [hPProp]; exact hWTop3) hz E hE
    have hdEq : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have hdNeZero : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdEq
      exact mul_ne_zero hDz hz1Prop hdEq.symm
    refine ⟨z₁, by rw [← hPProp]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w hdNeZero)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [mem_valuation_ring_iff_order_ge_zero hL]
      by_cases hPhiZero13 : algebraMap K₀ K φ = 0
      · left; rw [hPhiZero13, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 hPhiZero13
      right
      rw [div_eq_mul_inv, hL.existence3 Qbar K P _ _ hPhiZero13 (inv_ne_zero (pow_ne_zero _ hDz)),
        valuation_order_inv hL P (pow_ne_zero _ hDz), order_pow18 hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (inv_mem_of_ord_eq_zero hL P hz1Prop hz1Deriv) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, hdEq, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← hPProp, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end LocalParameters

end pluriform_transfer_reduction_proof

theorem pluriform_transfer_reduction_proof : PluriformTransferReduction := by
  intro hL hS F K₀ _ _ _ _ hFunctionField4 K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact pluriform_transfer_reduction_proof.mem_weight_space_iff_map_mem hL hS hFunctionField4 X d hadj hx hD w φ

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
