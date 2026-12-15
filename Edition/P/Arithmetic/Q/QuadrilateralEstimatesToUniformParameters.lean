/- Reading edition
Develops valuation and dimension inequalities, coordinate symmetries, and approximation
arguments to combine quadrilateral estimates into a conditional uniform parameter theorem.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace UniformParameterProof

theorem dim_le_of_le5 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold size2
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem le_of_dim_le_of_order_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : secondaryOrder x = 0)
    (hy0 : secondaryOrder y = 0) (h : size2 x ≤ size2 y) : x ≤ y := by
  unfold size2 at h
  unfold secondaryOrder at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem coordinate_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.projectedUnitValuation g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem coordinate_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.real2 g) (S.real2 h)
  rw [← S.size d g, ← S.size d h]
  exact dim_le_of_le5 hgd hgh

theorem coordinate_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.projectedUnitValuation g = S.projectedUnitValuation h :=
  le_antisymm (coordinate_order_bound S d hgh.le) (coordinate_order_bound S d hgh.ge)

namespace estimates_imply_dimension_bound

theorem eq_of_dim_eq_of_order_zero2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : secondaryOrder x = 0)
    (hy0 : secondaryOrder y = 0) (h : size2 x = size2 y) : x = y :=
  le_antisymm (le_of_dim_le_of_order_zero hx hy hx0 hy0 h.le)
    (le_of_dim_le_of_order_zero hy hx hy0 hx0 h.ge)

theorem estimates_imply_coordinate_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u = ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u ∧
      ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u ≠ 0 := by
  intro G DescentData K F _ _ _ _ _ D u hSolution hApprox B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have hMapEq12 : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← hMapEq12]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have hOff2 : (C.S y).projectedUnitValuation 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have hWeightAux4 : (C.S y).w d 2 = (C.S y).projectedUnitValuation 2 := by
    refine eq_of_dim_eq_of_order_zero2 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).real2 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [hMapEq12] at this
  have hValTwoLtOne : (C.S y).w d 2 < 1 := hWeightAux4 ▸ hOff2
  obtain ⟨t, hBt, -⟩ := C.localSpec y
  obtain ⟨q0, hqPos2⟩ := G.1.1.1 K F D u hSolution (C.S y).projectedUnitValuation (C.S y).δ0 t hOff2 (C.S y).alpha_grade_zero_projection hBt.1
  have hRBound := (G.1.2.1 K F D u hSolution (C.S y).projectedUnitValuation (C.S y).δ0 q0 hOff2 (C.S y).alpha_grade_zero_projection hqPos2).1
  have hRAux := (G.1.2.1 K F D u hSolution ((C.S y).w d) ((C.S y).δ d) (C.q y d) hValTwoLtOne ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u hSolution (C.S y) q0 (C.q y) ⟨t, hBt⟩ hqPos2 (C.frob y) d
  have hodd : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (DescentData K F D u hSolution hApprox B hB C).1.2 y |>.1 d
  have exists_period_representation2 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u hSolution (C.S y).projectedUnitValuation (C.S y).projectedUnitValuation (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).real2 g
  exact ⟨eq_of_dim_eq_of_order_zero2 hRAux hRBound hodd exists_period_representation2 hlg, hRBound⟩

theorem local_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem dim_mul7 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b ∧ secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold size2 secondaryOrder
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem exists_coordinate_over_closed_field {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {t : F} (ht : IsApproximateSquareBasis S.projectedUnitValuation t) : Nonempty S.Dir := by
  by_contra hNonzero
  rw [not_nonempty_iff] at hNonzero
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => hNonzero.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have hWeightLeFour : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.projectedUnitValuation (algebraMap K F c) * S.projectedUnitValuation (t / algebraMap K F c - algebraMap K F c') <
      S.projectedUnitValuation (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 hWeightLeFour) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem valuation_vector_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : nu2 w v (a + b) ≤ max (nu2 w v a) (nu2 w v b) := by
  have key : ∀ x y : F, w x ≤ w y → nu2 w v x ≤ nu2 w v y := by
    intro x y h
    unfold nu2
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem coordinate_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {R : Γ} (hR : secondaryOrder R = 0) (hRBound : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have hhNonneg2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hHAux6 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := dim_mul7 hHAux6 hRBound
  obtain ⟨relativeMass, hUnitPoint⟩ := dim_mul7 hhNonneg2 hRBound
  apply le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero hhNonneg2 hRBound) (S.real2 g)
    (by rw [hUnitPoint, S.real2 h, hR, add_zero])
  rw [relativeMass, ← S.size d g, ← S.size d h, ← l1]
  exact dim_le_of_le5 hgd hgh

theorem estimates_imply_valuation_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, QuadraticCorrectionBounds (C.S y).projectedUnitValuation (C.S y).δ0 q0) ∧ ∀ q0 : F → F, QuadraticCorrectionBounds (C.S y).projectedUnitValuation (C.S y).δ0 q0 →
      ActiveKeysBounded D (C.S y).projectedUnitValuation (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D (C.S y).projectedUnitValuation (C.S y).δ0 q0 (u ∘ σ) E →
        nu2 (C.S y).projectedUnitValuation (u ∘ σ) E ≤ (C.S y).projectedUnitValuation 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C y
  obtain ⟨t, ht, -, -⟩ := C.localSpec y
  have hUpper : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u hCompat6 (C.S y).projectedUnitValuation (C.S y).δ0 t hUpper (C.S y).alpha_grade_zero_projection ht.1, ?_⟩
  intro q0 hqPos2
  have hExistsT3 : ∃ t, IsDerivativeControlParameter2 (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := exists_coordinate_over_closed_field (C.S y) ht.1
  obtain ⟨hRAux, hRBound⟩ := estimates_imply_coordinate_bound hG hQ K F D u hCompat6 hApprox B hB C y d
  obtain ⟨hySpec3, hQAux⟩ := hQ K F D u hCompat6 hApprox B hB C
  have hFlat3 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u) = 0 := by
    have h := (hySpec3.2 y).1 d
    unfold ArithmeticCore.DiophantineExamples.directionalRadiusOrder at h
    rwa [hRAux] at h
  have hLeftNeZero : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hOrderOne2 : secondaryOrder (1 : Γ) = 0 := by
    unfold secondaryOrder
    rw [dif_neg one_ne_zero]
    rfl
  have hTwoPow : (C.S y).w d 2 < 1 := by
    have reduction_main2 : secondaryOrder ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := dim_le_of_le5 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (le_of_dim_le_of_order_zero one_ne_zero ((Valuation.ne_zero_iff _).2 hLeftNeZero) hOrderOne2
      ((C.S y).real2 2) h) (not_le.2 hUpper)
  have hsymm := hG.1.2.1 K F D u hCompat6 (C.S y).projectedUnitValuation (C.S y).δ0 q0 hUpper (C.S y).alpha_grade_zero_projection hqPos2
  have hbound : ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D (C.S y).projectedUnitValuation (C.S y).δ0 q0 (u ∘ σ) E →
      nu2 (C.S y).projectedUnitValuation (u ∘ σ) E ≤ (C.S y).projectedUnitValuation 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', hEPrime⟩ := (hG.1.2.2.2.1 K F D u hCompat6 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hTwoPow ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', hEPrime⟩
    have hNormV : to_absolute_value_apply D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        nu2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold to_absolute_value_apply
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at hNormV hc
    obtain ⟨hc0, hcBound3⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (local_coordinate_estimate hCompat6 σ) (C.S y) q0 (C.q y)
      hExistsT3 hqPos2 (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact hcBound3)
    rw [hsymm.2.1 σ] at hA
    have hUnit : nu2 (C.S y).projectedUnitValuation (u ∘ σ) c.2 = nu2 (C.S y).projectedUnitValuation (u ∘ c.1) c.2 := by
      unfold nu2
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : nu2 (C.S y).projectedUnitValuation (u ∘ c.1) c.2 ≤
        (C.S y).projectedUnitValuation 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
      have hq := hQAux y d (σ 0)
      rw [hNormV, hRAux] at hq
      unfold nu2 at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact coordinate_valuation_bound (C.S y) d hFlat3 hRBound hq
    have hsum := valuation_vector_bound (C.S y).projectedUnitValuation (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, hUnit] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have hWeightAux4 : (C.S y).projectedUnitValuation 2 ^ 49 < 1 := pow_lt_one₀ zero_le hUpper (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 hRBound) hWeightAux4)

theorem coordinate_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.projectedUnitValuation 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have reduction_main2 : secondaryOrder (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (le_of_dim_le_of_order_zero hd hw0 reduction_main2 (S.real2 2) (by rw [S.size d 2])) h0

theorem valuation_vector_max_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : nu2 w v E ≤ max (nu2 w v (E - E')) (nu2 w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold nu2
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem coordinate_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem estimates_imply_product_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, ActiveKeysBounded D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        nu2 ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C y d
  have hBA := estimates_imply_coordinate_bound hG hQ K F D u hCompat6 hApprox B hB C y d
  have hQ' := hQ K F D u hCompat6 hApprox B hB C
  obtain ⟨⟨hAlg, hLocal4, hFoundation3, hFoundationAux, hGlobalAux2, hGlobalEstimate2⟩, -⟩ := hG
  have h2 := coordinate_difference_bound (C.S y) d
  have hAMem := (C.S y).ap d
  have hFApplied := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → nu2 ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u)
        (to_absolute_value_apply D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have hNormV : to_absolute_value_apply D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        nu2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold to_absolute_value_apply; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((hFoundationAux K F D (u ∘ σ) (coordinate_product_bound hCompat6 σ) _ _ _ h2 hAMem hFApplied).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(hLocal4 K F D u hCompat6 _ _ _ h2 hAMem hFApplied).2.1 σ] at hN
    have hAgreement : nu2 ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        nu2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold nu2
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [hNormV, ← hAgreement]
    exact le_trans (valuation_vector_max_bound _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, hYBound, hYAux⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt hYBound hYAux

theorem local_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem local_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  have h1 : logDeriv2 D (g / h * h) = logDeriv2 D (g / h) + logDeriv2 D h :=
    local_product_estimate D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem local_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    logDeriv2 D (a / c) = logDeriv2 D (a / b) + logDeriv2 D (b / c) := by
  rw [local_difference_estimate D ha hc, local_difference_estimate D ha hb,
    local_difference_estimate D hb hc]; ring

theorem local_height_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_coordinate_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem coordinate_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [valuation_coordinate_max]; rfl

theorem coordinate_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : logDeriv2 D (u j / u i) = -logDeriv2 D (u i / u j) := by
    rw [local_difference_estimate D (hu j) (hu i), local_difference_estimate D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem coordinate_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.f670928 D w u := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  simp only [coordinate_max_bound]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem coordinate_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) (hL : ActiveKeysBounded D w δ q u)
    (τ : Perm (Fin 4)) : ActiveKeysBounded D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem swap_pairs_eq_comp_perm2 {F : Type} (u : Fin 4 → F) :
    swapPairs3 u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem valuation_swap_pairs_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem swap_pairs_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    ArithmeticCore.DiophantineExamples.o153732 D w (swapPairs3 u) = ArithmeticCore.DiophantineExamples.o153732 D w u := by
  rw [swap_pairs_eq_comp_perm2]
  unfold ArithmeticCore.DiophantineExamples.o153732
  rw [coordinate_max_bound, coordinate_max_bound]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem swap_pairs_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    ArithmeticCore.DiophantineExamples.o153732 D w (reindex_eq_ordered_or_swapped w u) = ArithmeticCore.DiophantineExamples.o153732 D w u := by
  rw [valuation_swap_pairs_bound]
  unfold ArithmeticCore.DiophantineExamples.o153732
  rw [coordinate_max_bound, coordinate_max_bound]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, coordinate_ratio_bound D w hu 1 0,
    coordinate_ratio_bound D w hu 3 2]

theorem valuation_swap_pairs_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem swap_pairs_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp logDeriv2
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem swap_pairs_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : logDeriv2 D (u 2 / u 3) = -logDeriv2 D (u 3 / u 2) := by
    rw [local_difference_estimate D (hu 2) (hu 3), local_difference_estimate D (hu 3) (hu 2)]; ring
  unfold pp
  rw [local_max_estimate D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (logDeriv2 D (u 3 / u 2))) (w (logDeriv2 D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (logDeriv2 D (u i * (u 3)⁻¹) + logDeriv2 D (u 3 * (u 2)⁻¹)) ≤ w (logDeriv2 D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (logDeriv2 D (u i * (u 3)⁻¹) + logDeriv2 D (u 3 * (u 2)⁻¹)) ≤ w (logDeriv2 D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem bound_of_theta_le_lt_one {s Θ t : Γ} (ht : t < 1) (hThetaSq : Θ ≤ t) (hThetaLe8 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have hThetaOne : Θ ≤ 1 := hThetaSq.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le hThetaOne)
  have hAuxBound2 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 hAuxBound2), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) hThetaOne
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le hThetaLe8 3

theorem small_theta_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hPair2 : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (finiteness_branch_of_auxiliary_results : w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : logDeriv2 D (b 0 / b 3) = lam D b * (normalizedLogDerivRatio D b + 1) := by
    rw [local_max_estimate D (hb 0) (hb 1) (hb 3)]
    have hl' : logDeriv2 D (b 1 / b 3) ≠ 0 := hl
    unfold normalizedLogDerivRatio lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (normalizedLogDerivRatio D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (normalizedLogDerivRatio D b)) 1 with h | h
    · have : w (normalizedLogDerivRatio D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (normalizedLogDerivRatio D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact hPair2
    · have e : w (normalizedLogDerivRatio D b + 1) = w (normalizedLogDerivRatio D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (normalizedLogDerivRatio D b) ^ 7 = w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have hLamBound2 : lam D b = logDeriv2 D (b 1 / b 3) := rfl
  rw [hz, ← hLamBound2, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (normalizedLogDerivRatio D b + 1) ^ 7)
      = (w (b 0) * w (normalizedLogDerivRatio D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem valuation_bound_of_small_b {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = n746359 w b)
    (hs : w (b 0 + b 1) < n746359 w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem small_parameter_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hPair2 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hL : w (lam D b) ≠ 0)
    (finiteness_branch_of_auxiliary_results : w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ 1) (hnn : ArithmeticCore.DiophantineExamples.o153732 D w b < ArithmeticCore.DiophantineExamples.f670928 D w b) :
    ArithmeticCore.DiophantineExamples.f670928 D w b = pp D w b 1 3 := by
  have hPP23Eq := valuation_bound_of_small_b w hsum h23 h3 hs
  have error_zero_three_decomposition := small_theta_coordinate_bound D w hb hPair2 hL finiteness_branch_of_auxiliary_results
  have hLt03 : w (b 0) ≤ w (b 3) := hPair2.trans (h3 ▸ valuation_swap_pairs_max w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ valuation_swap_pairs_max w b 1
  have hPP02Le := swap_pairs_difference_bound D w hb 0 hLt03 hPP23Eq
  have kernel_inf_preserves_components := swap_pairs_difference_bound D w hb 1 h13 hPP23Eq
  have hyPolar := coordinate_ratio_bound D w hb
  have hPair01_2 : pp D w b 0 1 ≤ ArithmeticCore.DiophantineExamples.o153732 D w b := le_max_left _ _
  have hPair23_3 : pp D w b 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (ArithmeticCore.DiophantineExamples.o153732 D w b) := by
    intro i j
    have A := le_trans hPair01_2 (le_max_right X (ArithmeticCore.DiophantineExamples.o153732 D w b))
    have B := le_trans hPair23_3 (le_max_right X (ArithmeticCore.DiophantineExamples.o153732 D w b))
    have C := le_trans error_zero_three_decomposition (le_max_left X (ArithmeticCore.DiophantineExamples.o153732 D w b))
    have E := hPP02Le.trans (max_le_max error_zero_three_decomposition hPair23_3)
    have G := kernel_inf_preserves_components.trans (max_le_max (le_refl X) hPair23_3)
    have H := le_max_left X (ArithmeticCore.DiophantineExamples.o153732 D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, swap_pairs_product_bound D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [hyPolar]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [hyPolar]; exact E
    · rw [hyPolar]; exact G
    · exact zero_le
    · exact B
    · rw [hyPolar]; exact C
    · rw [hyPolar]; exact H
    · rw [hyPolar]; exact B
    · exact zero_le
  have hle : ArithmeticCore.DiophantineExamples.f670928 D w b ≤ max X (ArithmeticCore.DiophantineExamples.o153732 D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have hControl4 : X ≤ ArithmeticCore.DiophantineExamples.f670928 D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ hControl4
  rcases le_total X (ArithmeticCore.DiophantineExamples.o153732 D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem valuation_bound_of_large_b {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hPair2 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = n746359 w b) :
    pairMaxRatio w b = w (b 1 / b 3) := by
  unfold pairMaxRatio
  rw [max_eq_right hPair2, max_eq_right h23,
    min_eq_left (h3 ▸ valuation_swap_pairs_max w b 1), ← h3, Valuation.map_div]

theorem large_parameter_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = n746359 w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem parameter_cases_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hPair2 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hL : w (lam D b) ≠ 0)
    (finiteness_branch_of_auxiliary_results : w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ 1) (hnn : ArithmeticCore.DiophantineExamples.o153732 D w b < ArithmeticCore.DiophantineExamples.f670928 D w b)
    (hT1 : ¬ LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.f670928 D w b) ^ 14)
    (hUpperBound : LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.f670928 D w b) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : ArithmeticCore.DiophantineExamples.f670928 D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [small_parameter_estimate D w hb hsum hPair2 h23 h3 hs hL finiteness_branch_of_auxiliary_results hnn,
      large_parameter_estimate D w hb h3]
  have hFourK := valuation_bound_of_large_b w hPair2 h23 h3
  have hApprox4 : LocalConfiguration D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hUpperBound (hApprox4.2 hc), hFourK, hep]
    have hEntry01 : w (b 0) = w (b 1) := by
      refine le_antisymm hPair2 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have hPP23Eq := valuation_bound_of_small_b w hsum h23 h3 hs
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b = w (b 1 * b 1 * b 3 * b 3 * scaledPairSumHalfSymbol D δ b ^ 7 * b 3 ^ 3) := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
      rw [if_pos (hApprox4.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hEntry01, hPP23Eq]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ LocalConfiguration D w b := fun h => hc (hApprox4.1 h)
    rw [hT1 hn, hFourK, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem valuation_coordinate_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w u 0) ≤ w (reindex_eq_ordered_or_swapped w u 1) ∧ w (reindex_eq_ordered_or_swapped w u 2) ≤ w (reindex_eq_ordered_or_swapped w u 3) := by
  unfold reindex_eq_ordered_or_swapped
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem valuation_coordinate_difference {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1 = u 0 + u 1 := by
  unfold reindex_eq_ordered_or_swapped
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem coordinate_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (swapPairs3 b) = -lam D b := by
  show logDeriv2 D (b 3 / b 1) = -logDeriv2 D (b 1 / b 3)
  rw [local_difference_estimate D (hb 3) (hb 1), local_difference_estimate D (hb 1) (hb 3)]; ring

theorem approximable_family_of_coordinate_est : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → ActiveKeysBounded D w δ q u → ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u →
    w (u 0 + u 1) < n746359 w u → w (lam D (reindex_eq_ordered_or_swapped w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b →
      if w (b 0 + b 1) < w (b 1) then
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap hFrob2 hLow4 hnn hs hLBound _ hThetaSq hClosed4 b hSizeEq2 h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap hFrob2).2.1
  have hNonzero := hu.ne
  obtain ⟨c1, -, finiteness_branch_of_auxiliary_results⟩ := hClosed4 b hSizeEq2 h3
  have hOrderCases : b = reindex_eq_ordered_or_swapped w u ∨ b = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by simpa using hSizeEq2
  obtain ⟨σ, hSigmaLower, hPair2, h23, hsb, hLUpper, hOLe⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < n746359 w u ∧ w (lam D b) ≠ 0 ∧
      ArithmeticCore.DiophantineExamples.o153732 D w b = ArithmeticCore.DiophantineExamples.o153732 D w u := by
    have hsAux7 := valuation_coordinate_product w u
    rcases hOrderCases with h | h <;> rw [h]
    · exact ⟨_, valuation_swap_pairs_bound w u, hsAux7.1, hsAux7.2, by rw [valuation_coordinate_difference]; exact hs,
        hLBound, swap_pairs_height_bound D w hNonzero⟩
    · have hsn : ∀ i, reindex_eq_ordered_or_swapped w u i ≠ 0 := by
        rw [valuation_swap_pairs_bound]; exact fun i => hNonzero _
      have hss : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (reindex_eq_ordered_or_swapped w u) := by
        rw [valuation_swap_pairs_bound]; exact local_height_estimate2 hu _
      have e : swapPairs3 (reindex_eq_ordered_or_swapped w u) 0 + swapPairs3 (reindex_eq_ordered_or_swapped w u) 1 = -(reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), reindex_eq_ordered_or_swapped w u = u ∘ π := ⟨_, valuation_swap_pairs_bound w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [swap_pairs_eq_comp_perm2, hπ]; rfl, hsAux7.2, hsAux7.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, valuation_coordinate_difference]; exact hs
      · rw [coordinate_approximation_bound D hsn, Valuation.map_neg]; exact hLBound
      · rw [swap_pairs_coordinate_bound, swap_pairs_height_bound D w hNonzero]
  subst hSigmaLower
  have hbs : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := local_height_estimate2 hu σ
  have hb := hbs.ne
  have hPermAux2 : ActiveKeysBounded D w δ q (u ∘ σ) := coordinate_pair_bound hsy hLow4 σ
  have hnn' : ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) := by
    rw [hOLe, coordinate_scale_bound]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap hFrob2 hPermAux2 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have hPowerMap := finiteness_branch_of_auxiliary_results.trans (bound_of_theta_le_lt_one h2 hThetaSq c1 hs0)
  have := parameter_cases_bound D w δ hb hbs.eq hPair2 h23 h3
    (by rw [valuation_coordinate_max]; exact hsb) hLUpper hPowerMap hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def projectDimension : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem project_dimension_coe (a : Multiplicative (ℝ ×ₗ ℤ)) :
    projectDimension (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem project_dimension_ne_zero_and_dim (x : Γ) (hx : x ≠ 0) :
    projectDimension x ≠ 0 ∧ size2 (projectDimension x) = size2 x ∧
      secondaryOrder (projectDimension x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [project_dimension_coe]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold size2
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold secondaryOrder
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem project_dimension_of_order_zero (x : Γ) (hx : secondaryOrder x = 0) : projectDimension x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold secondaryOrder at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [project_dimension_coe]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem project_dimension_monotone : Monotone projectDimension := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := project_dimension_ne_zero_and_dim x hx
  obtain ⟨hy1, hy2, hCubeBound3⟩ := project_dimension_ne_zero_and_dim y hy
  exact le_of_dim_le_of_order_zero hx1 hy1 hx3 hCubeBound3 (by rw [hx2, hy2]; exact dim_le_of_le5 hx h)

theorem projected_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    projectDimension (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, reduction_main2⟩ := project_dimension_ne_zero_and_dim _ h1
  apply le_antisymm
  · exact le_of_dim_le_of_order_zero hr h0 reduction_main2 (S.real2 g) (by rw [hlg, S.size])
  · exact le_of_dim_le_of_order_zero h0 hr (S.real2 g) reduction_main2 (by rw [hlg, S.size])

theorem projected_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  by_cases hg : g = 0
  · simp [logDeriv2, hg]
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem projected_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * logDeriv2 D (g / h) ^ 7) = v (h * g * logDeriv2 D (h / g) ^ 7) := by
  rw [← inv_div g h, projected_coordinate_bound, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem valuation_scalar_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hPair2 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    n746359 w b = max (w (b 1)) (w (b 3)) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left hPair2
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem projected_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, reindex_eq_ordered_or_swapped w u i = u j) ∧
    (reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1 = u 0 + u 1 ∧ reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (reindex_eq_ordered_or_swapped w u 0 * reindex_eq_ordered_or_swapped w u 1 * logDeriv2 D (reindex_eq_ordered_or_swapped w u 0 / reindex_eq_ordered_or_swapped w u 1) ^ 7) =
        v (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7) ∧
      v (reindex_eq_ordered_or_swapped w u 2 * reindex_eq_ordered_or_swapped w u 3 * logDeriv2 D (reindex_eq_ordered_or_swapped w u 2 / reindex_eq_ordered_or_swapped w u 3) ^ 7) =
        v (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7)) ∧
    w (reindex_eq_ordered_or_swapped w u 0) ≤ w (reindex_eq_ordered_or_swapped w u 1) ∧ w (reindex_eq_ordered_or_swapped w u 2) ≤ w (reindex_eq_ordered_or_swapped w u 3) := by
  unfold reindex_eq_ordered_or_swapped
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using projected_height_bound D v (u 1) (u 0),
      by simpa using projected_height_bound D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using projected_height_bound D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using projected_height_bound D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem pow_succ_lt_one {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem small_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (hPair2 : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (hThetaSq : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (finiteness_branch_of_auxiliary_results : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * logDeriv2 D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * logDeriv2 D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
  have hLogTwo3 : logDeriv2 D (b 1 / b 3) ≠ 0 := hl
  have hVal : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have hThetaPos3 : 0 < Θ := zero_lt_iff.mpr hΘ
  have hThetaOne : Θ < 1 := lt_of_le_of_lt hThetaSq h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
        (Right.pow_le_one_of_le hThetaOne.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left hThetaPos3 this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left hThetaPos3 (pow_succ_lt_one hThetaOne 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans hThetaOne))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left hVal he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ hVal).mpr h13
  have hPos3 : 0 < v (b 1 / b 3) := lt_of_lt_of_le hThetaPos3 c1
  have hrX : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp finiteness_branch_of_auxiliary_results with hr | hr
    · have hCubeMono : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hPos3.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hPos3.ne')
      have k1_2 : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ hCubeMono).mp hr
      have k2 : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
          (Right.pow_le_one_of_le hThetaOne.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have hLower8 : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt k1_2 k2
      exact lt_of_mul_lt_mul_right' hLower8
    · calc v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact pow_succ_lt_one hThetaOne 6
  have hCombo13Eq : 0 < v (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ hLogTwo3)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * logDeriv2 D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
      unfold normalizedLogDerivRatio lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left hCombo13Eq hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have hVSpec3 : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have hLeftNeZero : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hVSpec3
    exact h3 ((Valuation.zero_iff v).1 hVSpec3.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * logDeriv2 D (b 0 / b 1) + (b 0 + b 1) / b 3 * logDeriv2 D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold logDeriv2
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have hXLambda : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero hPos3.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have hDLt : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * logDeriv2 D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * logDeriv2 D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * logDeriv2 D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold normalizedLogDerivRatio
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr hPair2
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left hXLambda
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * logDeriv2 D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold logDeriv2
    field_simp
  have e3 : b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, hVSpec3, div_self hVal.ne']
  rw [e2, e3, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) hDLt

theorem valuation_coordinate_power_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem coordinate_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (i j : Fin 4)
    (hPair2 : w (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7) < w (u i * u j * logDeriv2 D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7) < w (u i * u j * logDeriv2 D (u i / u j) ^ 7)) :
    ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u := by
  have hA : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (hNonzero 0)))
    (valuation_coordinate_power_bound w u 0)
  have hinv : 0 < (n746359 w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold ArithmeticCore.DiophantineExamples.o153732 ArithmeticCore.DiophantineExamples.f670928
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (n746359 w u ^ 2), div_eq_mul_inv _ (n746359 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv hPair2
  · simp only [pp]
    rw [div_eq_mul_inv _ (n746359 w u ^ 2), div_eq_mul_inv _ (n746359 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem projected_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hNonzero : ∀ i, u i ≠ 0) (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (hTheta5 : secondaryOrder Θ = 0) (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.projectedUnitValuation (u 0 + u 1) < n746359 S.projectedUnitValuation u ∧ ArithmeticCore.DiophantineExamples.o153732 D S.projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D S.projectedUnitValuation u := by
  obtain ⟨hLamBound, -, hOneLeH, hEntropyLe⟩ := h1
  obtain ⟨hBounds2, ⟨hQuad, hSum23Lt⟩, hP, hLe01, hLe23⟩ := projected_product_bound D (S.w d) u
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have hLamBound2 : lam D (reindex_eq_ordered_or_swapped (S.w d) u) ≠ 0 := fun h => hL (by rw [← hLamBound, h, Valuation.map_zero])
  have hLogTwo3 : lam D (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) ≠ 0 := by
    have e : lam D (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) = -lam D (reindex_eq_ordered_or_swapped (S.w d) u) := by
      unfold lam
      rw [← projected_coordinate_bound, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr hLamBound2
  have hsum' : reindex_eq_ordered_or_swapped (S.w d) u 0 + reindex_eq_ordered_or_swapped (S.w d) u 1 + reindex_eq_ordered_or_swapped (S.w d) u 2 + reindex_eq_ordered_or_swapped (S.w d) u 3 = 0 := by
    rw [add_assoc (reindex_eq_ordered_or_swapped (S.w d) u 0 + reindex_eq_ordered_or_swapped (S.w d) u 1), hQuad, hSum23Lt, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = n746359 (S.w d) b →
      LocalRadiusBounds D (S.w d) (S.δ d) b Θ →
      S.projectedUnitValuation (b 0 + b 1) < S.projectedUnitValuation (b 3) ∧
      S.projectedUnitValuation (b 0 * b 1 * logDeriv2 D (b 0 / b 1) ^ 7) < S.projectedUnitValuation (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) ∧
      S.projectedUnitValuation (b 2 * b 3 * logDeriv2 D (b 2 / b 3) ^ 7) < S.projectedUnitValuation (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs hPair2 h3 hH
    obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, -, -⟩ := hH h3
    have hbNeZero : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact hNonzero j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ valuation_coordinate_power_bound (S.w d) b 1
    have hNondegAll := project_dimension_monotone c1
    have hDeltaPow := project_dimension_monotone c2
    have hPowerMap := project_dimension_monotone finiteness_branch_of_auxiliary_results
    simp only [map_pow, map_mul, map_div₀, project_dimension_monotone.map_max,
      project_dimension_of_order_zero Θ hTheta5, projected_valuation_bound] at hNondegAll hDeltaPow hPowerMap
    exact small_power_estimate D S.projectedUnitValuation b Θ hbs (hbNeZero 0) (hbNeZero 1) (hbNeZero 3) hl
      (coordinate_order_bound S d hPair2) (coordinate_order_bound S d h13) hWeightAux4 hΘ h2
      (by simpa only [map_div₀] using hNondegAll) (by simpa only [map_pow, map_mul, map_div₀] using hDeltaPow)
      (by simpa only [map_pow, map_mul, map_div₀] using hPowerMap)
  rcases le_total (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 1)) (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 3)) with hc | hc
  · obtain ⟨k1_2, k2, hLower8⟩ := key (reindex_eq_ordered_or_swapped (S.w d) u) hBounds2 hLamBound2 hsum' hLe01
      (by rw [valuation_scalar_bound (S.w d) _ hLe01 hLe23, max_eq_right hc]) (hOneLeH)
    obtain ⟨i, hi⟩ := hBounds2 1
    obtain ⟨j, hj⟩ := hBounds2 3
    refine ⟨?_, ?_⟩
    · rw [← hQuad]
      exact lt_of_lt_of_le k1_2 (hj ▸ valuation_coordinate_power_bound S.projectedUnitValuation u j)
    · apply coordinate_power_estimate D S.projectedUnitValuation u hNonzero i j
      · rw [← (hP S.projectedUnitValuation).1, ← hi, ← hj]
        exact k2
      · rw [← (hP S.projectedUnitValuation).2, ← hi, ← hj]
        exact hLower8
  · have hnA : n746359 (S.w d) (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) =
        max (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 3)) (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 1)) :=
      valuation_scalar_bound (S.w d) (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) hLe23 hLe01
    have hbu : ∀ i, ∃ j, swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact hBounds2 2
      · exact hBounds2 3
      · exact hBounds2 0
      · exact hBounds2 1
    obtain ⟨k1_2, k2, hLower8⟩ := key (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) hbu hLogTwo3
      (by
        change reindex_eq_ordered_or_swapped (S.w d) u 2 + reindex_eq_ordered_or_swapped (S.w d) u 3 + reindex_eq_ordered_or_swapped (S.w d) u 0 + reindex_eq_ordered_or_swapped (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      hLe23 (by rw [hnA, max_eq_right hc]; rfl) hEntropyLe
    change S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 2 + reindex_eq_ordered_or_swapped (S.w d) u 3) < S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 1) at k1_2
    change S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 2 * reindex_eq_ordered_or_swapped (S.w d) u 3 * logDeriv2 D (reindex_eq_ordered_or_swapped (S.w d) u 2 / reindex_eq_ordered_or_swapped (S.w d) u 3) ^ 7) <
      S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 3 * reindex_eq_ordered_or_swapped (S.w d) u 1 * logDeriv2 D (reindex_eq_ordered_or_swapped (S.w d) u 3 / reindex_eq_ordered_or_swapped (S.w d) u 1) ^ 7) at k2
    change S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 0 * reindex_eq_ordered_or_swapped (S.w d) u 1 * logDeriv2 D (reindex_eq_ordered_or_swapped (S.w d) u 0 / reindex_eq_ordered_or_swapped (S.w d) u 1) ^ 7) <
      S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 3 * reindex_eq_ordered_or_swapped (S.w d) u 1 * logDeriv2 D (reindex_eq_ordered_or_swapped (S.w d) u 3 / reindex_eq_ordered_or_swapped (S.w d) u 1) ^ 7) at hLower8
    obtain ⟨i, hi⟩ := hBounds2 3
    obtain ⟨j, hj⟩ := hBounds2 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(reindex_eq_ordered_or_swapped (S.w d) u 2 + reindex_eq_ordered_or_swapped (S.w d) u 3) := by
        rw [hSum23Lt]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le k1_2 (hj ▸ valuation_coordinate_power_bound S.projectedUnitValuation u j)
    · apply coordinate_power_estimate D S.projectedUnitValuation u hNonzero i j
      · rw [← (hP S.projectedUnitValuation).1, ← hi, ← hj]
        exact hLower8
      · rw [← (hP S.projectedUnitValuation).2, ← hi, ← hj]
        exact k2

theorem estimates_imply_power_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).projectedUnitValuation (u 0 + u 1) < n746359 (C.S y).projectedUnitValuation u ∧ ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hCompat6.eq
    rwa [Fin.sum_univ_four] at this
  exact projected_power_estimate u hsum hCompat6.ne (C.S y) d L Θ hL hΘ hTheta5 h2 h1

theorem valuation_order_coe7 (c : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem valuation_order_mul_eq_zero4 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, valuation_order_coe7]
  rw [valuation_order_coe7] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem valuation_order_pow_eq_zero3 {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, valuation_order_coe7]; simp
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_eq_zero4 ih hx

theorem valuation_order_div_eq_zero4 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem coordinate_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) : S.projectedUnitValuation 2 < 1 := by
  have := S.small
  simpa using this

theorem coordinate_product_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : secondaryOrder M = 0)
    (h : S.w d g ≤ M) : S.projectedUnitValuation g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hMBound : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hg) hMBound (S.real2 g) hM
  rw [← S.size d g]
  exact dim_le_of_le5 hgd h

theorem coordinate_ratio_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : secondaryOrder M = 0)
    (h : M ≤ S.w d g) : M ≤ S.projectedUnitValuation g := by
  by_cases hMBound : M = 0
  · rw [hMBound]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    hMBound (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply le_of_dim_le_of_order_zero hMBound ((Valuation.ne_zero_iff _).2 hg) hM (S.real2 g)
  rw [← S.size d g]
  exact dim_le_of_le5 hMBound h

theorem coordinate_power_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : secondaryOrder M = 0)
    (h : S.w d g = M) : S.projectedUnitValuation g = M :=
  le_antisymm (coordinate_product_order_zero S d hM h.le) (coordinate_ratio_order_zero S d hM h.ge)

theorem coordinate_max_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (coordinate_power_order_zero S d h rfl).symm

theorem valuation_element_order_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [n746359, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem valuation_tuple_order_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    reindex_eq_ordered_or_swapped w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    reindex_eq_ordered_or_swapped w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    reindex_eq_ordered_or_swapped w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold reindex_eq_ordered_or_swapped
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem swap_pairs_apply_zero {F : Type} (a : Fin 4 → F) :
    swapPairs3 a 0 = a 2 ∧ swapPairs3 a 1 = a 3 ∧ swapPairs3 a 2 = a 0 ∧ swapPairs3 a 3 = a 1 := by
  simp [swapPairs3]

theorem valuation_swap_pairs_left {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(valuation_tuple_order_bound w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem valuation_swap_pairs_right {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(valuation_tuple_order_bound w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem valuation_swap_pairs_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w u 0) ≤ w (reindex_eq_ordered_or_swapped w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := valuation_tuple_order_bound w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem valuation_swap_pairs_difference {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w u 2) ≤ w (reindex_eq_ordered_or_swapped w u 3) := by
  obtain ⟨-, -, e2, e3⟩ := valuation_tuple_order_bound w u
  rw [e2, e3]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem valuation_swap_pairs_ratio {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1 = u 0 + u 1 ∧ reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, e3⟩ := valuation_tuple_order_bound w u
  rw [e0, e1, e2, e3]
  constructor <;> split_ifs <;> ring

theorem valuation_swap_pairs_power {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNonzero : ∀ i, u i ≠ 0) (i : Fin 4) : reindex_eq_ordered_or_swapped w u i ≠ 0 := by
  simp only [reindex_eq_ordered_or_swapped, Function.comp]
  exact hNonzero _

theorem valuation_swap_pairs_height {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w (reindex_eq_ordered_or_swapped w u) = max (w (reindex_eq_ordered_or_swapped w u 1)) (w (reindex_eq_ordered_or_swapped w u 3)) ∧
    n746359 w (swapPairs3 (reindex_eq_ordered_or_swapped w u)) = max (w (reindex_eq_ordered_or_swapped w u 3)) (w (reindex_eq_ordered_or_swapped w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := swap_pairs_apply_zero (reindex_eq_ordered_or_swapped w u)
  rw [valuation_element_order_bound, valuation_element_order_bound, a0, a1, a2, a3,
    max_eq_right (valuation_swap_pairs_product w u), max_eq_right (valuation_swap_pairs_difference w u)]
  exact ⟨rfl, rfl⟩

theorem swapped_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 1) = max (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) ∧
    S.projectedUnitValuation (reindex_eq_ordered_or_swapped (S.w d) u 3) = max (S.projectedUnitValuation (u 2)) (S.projectedUnitValuation (u 3)) := by
  obtain ⟨-, e1, -, e3⟩ := valuation_tuple_order_bound (S.w d) u
  rw [e1, e3]
  constructor
  · split_ifs with h
    · exact (max_eq_left (coordinate_order_bound S d h.le)).symm
    · exact (max_eq_right (coordinate_order_bound S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (coordinate_order_bound S d h.le)).symm
    · exact (max_eq_right (coordinate_order_bound S d (not_lt.1 h))).symm

theorem swapped_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem swapped_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, a i ≠ 0) (hL : L ≠ 0) (hPointwise3 : secondaryOrder L = 0) (h2 : Θ ≤ S.projectedUnitValuation 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < n746359 (S.w d) a)
    (hH : LocalRadiusBounds D (S.w d) (S.δ d) a Θ) (hLamBound : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (hValEq24 : S.projectedUnitValuation (a 0) = S.projectedUnitValuation (a 1)) :
    S.projectedUnitValuation (logDeriv2 D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have hDistBound : S.w d (a 3) = n746359 (S.w d) a := by
    rw [valuation_element_order_bound] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, finiteness_branch_of_auxiliary_results, -⟩ := hH hDistBound
  have hOff2 := coordinate_order_zero S
  have hThetaOne : Θ ≤ 1 := h2.trans hOff2.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hNonzero 1) (hNonzero 3))
  have hb : S.w d (a 0 / a 1 * normalizedLogDerivRatio D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine finiteness_branch_of_auxiliary_results.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right hThetaOne _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, coordinate_max_order_zero]
      exact pow_le_pow_left' h2 7
  have h0 := coordinate_order_bound S d hb
  have hLamNonneg : S.projectedUnitValuation (lam D a) = L := coordinate_power_order_zero S d hPointwise3 hLamBound
  have hq : S.projectedUnitValuation (a 0 / a 1) = 1 := by
    rw [map_div₀, hValEq24, div_self ((Valuation.ne_zero_iff _).2 (hNonzero 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, normalizedLogDerivRatio, map_div₀, hLamNonneg] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.projectedUnitValuation (logDeriv2 D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 hOff2)

theorem swapped_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = -logDeriv2 D (h / g) := by
  rw [swapped_pair_estimate hg hh, swapped_pair_estimate hh hg]
  ring

theorem swapped_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (hPointwise3 : secondaryOrder L = 0)
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.projectedUnitValuation (logDeriv2 D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1 / reindex_eq_ordered_or_swapped (S.w d) u 1)) < L ∧
      S.projectedUnitValuation (logDeriv2 D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3 / reindex_eq_ordered_or_swapped (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, hErrorBound, hHLocal⟩ := h1
  have hbNeZero := valuation_swap_pairs_power (S.w d) u hNonzero
  obtain ⟨hb01, hVal23Eq⟩ := valuation_swap_pairs_ratio (S.w d) u
  obtain ⟨hnb, hna⟩ := valuation_swap_pairs_height (S.w d) u
  have hUnit : n746359 (S.w d) u = max (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 1)) (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 3)) := by
    rw [valuation_element_order_bound, valuation_swap_pairs_left, valuation_swap_pairs_right]
  obtain ⟨c0, c1, c2, finiteness_branch_of_auxiliary_results⟩ := valuation_tuple_order_bound S.projectedUnitValuation u
  obtain ⟨e0, e1, e2, e3⟩ := valuation_tuple_order_bound (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := swap_pairs_apply_zero (reindex_eq_ordered_or_swapped (S.w d) u)
  have hom1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (hNonzero 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (coordinate_order_bound S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := swapped_ratio_estimate S d (reindex_eq_ordered_or_swapped (S.w d) u) L Θ hbNeZero hL hPointwise3 h2
        (valuation_swap_pairs_difference (S.w d) u) (by rw [hb01, hnb, ← hUnit]; exact hs) hErrorBound hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (coordinate_order_bound S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hNonzero 1), hom1, Valuation.map_zero]; exact hpos
  · rw [finiteness_branch_of_auxiliary_results, e3]
    by_cases h0 : S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (hNonzero 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (coordinate_order_bound S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ hbNeZero 2
        · exact a1 ▸ hbNeZero 3
        · exact a2 ▸ hbNeZero 0
        · exact a3 ▸ hbNeZero 1
      have hLamBound : S.w d (lam D (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, swapped_scale_estimate (hbNeZero 3) (hbNeZero 1), Valuation.map_neg]
      have ht := swapped_ratio_estimate S d (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) L Θ hane hL hPointwise3 h2
        (by rw [a2, a3]; exact valuation_swap_pairs_product (S.w d) u)
        (by rw [a0, a1, hVal23Eq, hsum, Valuation.map_neg, hna, max_comm, ← hUnit]; exact hs) hHLocal hLamBound
        (by rw [a0, a1, e2, e3, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, e3, if_pos hd, if_pos hd]
            exact le_antisymm (coordinate_order_bound S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, e3, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hNonzero 3), hom1, Valuation.map_zero]; exact hpos

theorem swapped_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (hPointwise3 : secondaryOrder L = 0)
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) = L := by
  obtain ⟨hx, hy⟩ := swapped_max_estimate S d u L Θ hNonzero hsum hL hPointwise3 h2 h1
  have hlb : S.projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (S.w d) u)) = L := coordinate_power_order_zero S d hPointwise3 h1.1
  have hbNeZero := valuation_swap_pairs_power (S.w d) u hNonzero
  have hcNeZero := valuation_swap_pairs_power S.projectedUnitValuation u hNonzero
  have key : lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u) = lam D (reindex_eq_ordered_or_swapped (S.w d) u) +
      (logDeriv2 D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1 / reindex_eq_ordered_or_swapped (S.w d) u 1) - logDeriv2 D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3 / reindex_eq_ordered_or_swapped (S.w d) u 3)) := by
    simp only [lam]
    rw [swapped_pair_estimate (hcNeZero 1) (hcNeZero 3), swapped_pair_estimate (hbNeZero 1) (hbNeZero 3),
      swapped_pair_estimate (hcNeZero 1) (hbNeZero 1), swapped_pair_estimate (hcNeZero 3) (hbNeZero 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem swapped_order_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (x1 cubic_constant_bound_le_n one_le_y hCubeAux : F) (Θ : Γ)
    (hTheta5 : secondaryOrder Θ = 0) (h2 : Θ ≤ S.projectedUnitValuation 2) (hx3 : cubic_constant_bound_le_n ≠ 0) (e1 : S.projectedUnitValuation x1 = S.projectedUnitValuation one_le_y)
    (e3 : S.projectedUnitValuation cubic_constant_bound_le_n = S.projectedUnitValuation hCubeAux) (hd : S.w d hCubeAux = max (S.w d one_le_y) (S.w d hCubeAux) → Θ ≤ S.w d (one_le_y / hCubeAux))
    (hc : S.projectedUnitValuation cubic_constant_bound_le_n = max (S.projectedUnitValuation x1) (S.projectedUnitValuation cubic_constant_bound_le_n)) : Θ ≤ S.projectedUnitValuation (x1 / cubic_constant_bound_le_n) := by
  rcases lt_or_ge (S.w d hCubeAux) (S.w d one_le_y) with h | h
  · have h' := coordinate_order_bound S d h.le
    have heq : S.projectedUnitValuation x1 = S.projectedUnitValuation cubic_constant_bound_le_n :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, e3]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (coordinate_order_zero S).le
  · have := coordinate_ratio_order_zero S d hTheta5 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, e3, ← map_div₀]
    exact this

theorem swapped_dimension_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : secondaryOrder M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.projectedUnitValuation t = S.projectedUnitValuation s) (hr : S.projectedUnitValuation x = S.projectedUnitValuation r) :
    S.projectedUnitValuation (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact coordinate_product_order_zero S d hM (by rw [map_pow]; exact hd)

theorem swapped_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hTheta5 : secondaryOrder Θ = 0)
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [reindex_eq_ordered_or_swapped S.projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)], S.projectedUnitValuation (b 3) = n746359 S.projectedUnitValuation b →
      Θ ≤ S.projectedUnitValuation (b 1 / b 3) ∧ S.projectedUnitValuation ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, hErrorBound, hHLocal⟩ := h1
  have hcNeZero := valuation_swap_pairs_power S.projectedUnitValuation u hNonzero
  obtain ⟨hCZeroLeOne, hcAux12⟩ := valuation_swap_pairs_ratio S.projectedUnitValuation u
  obtain ⟨hb01, hVal23Eq⟩ := valuation_swap_pairs_ratio (S.w d) u
  obtain ⟨hnb, hna⟩ := valuation_swap_pairs_height (S.w d) u
  obtain ⟨hnc, hnca⟩ := valuation_swap_pairs_height S.projectedUnitValuation u
  obtain ⟨a0, a1, a2, a3⟩ := swap_pairs_apply_zero (reindex_eq_ordered_or_swapped (S.w d) u)
  obtain ⟨hAtZero3, f1, f2, hCombined3⟩ := swap_pairs_apply_zero (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)
  obtain ⟨g1, hComp10⟩ := swapped_coordinate_estimate S d u
  have k1_2 := valuation_swap_pairs_left S.projectedUnitValuation u
  have hLower8 := valuation_swap_pairs_right S.projectedUnitValuation u
  have hM : secondaryOrder (max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    valuation_order_div_eq_zero4 (valuation_order_mul_eq_zero4 (valuation_order_pow_eq_zero3 (S.real2 2) 7)
      (valuation_order_pow_eq_zero3 hTheta5 4)) (valuation_order_pow_eq_zero3 hTheta5 7)
  have h23 : S.projectedUnitValuation (u 2 + u 3) = S.projectedUnitValuation (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have hUnit : n746359 S.projectedUnitValuation u = max (S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1)) (S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3)) := by
    rw [valuation_element_order_bound, k1_2, hLower8]
  have hD : ∃ s r : F, S.projectedUnitValuation s = S.projectedUnitValuation (u 0 + u 1) ∧ S.projectedUnitValuation r = n746359 S.projectedUnitValuation u ∧
      S.w d (s / r) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← coordinate_max_order_zero S d]
    rcases le_total (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 1)) (S.w d (reindex_eq_ordered_or_swapped (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (hErrorBound (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := coordinate_order_bound S d h
      rw [hUnit, k1_2, hLower8, ← g1, ← hComp10, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, hVal23Eq, h23], ?_, (hHLocal (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := coordinate_order_bound S d h
      rw [a3, hUnit, k1_2, hLower8, ← g1, ← hComp10, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb hBBound
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, swapped_dimension_estimate S d s r _ _ _ hM hsr (by rw [hCZeroLeOne, hs])
      (by rw [hBBound, hr, hnc, hUnit])⟩
    refine swapped_order_estimate S d _ _ (reindex_eq_ordered_or_swapped (S.w d) u 1) (reindex_eq_ordered_or_swapped (S.w d) u 3) Θ hTheta5 h2 (hcNeZero 3)
      (by rw [k1_2, g1]) (by rw [hLower8, hComp10]) (fun h => (hErrorBound (by rw [hnb]; exact h)).1) (hBBound.trans hnc)
  · refine ⟨?_, swapped_dimension_estimate S d s r _ _ _ hM hsr (by rw [hAtZero3, f1, hcAux12, h23, hs])
      (by rw [hBBound, hr, hnca, hUnit]; exact max_comm _ _)⟩
    rw [f1, hCombined3]
    refine swapped_order_estimate S d _ _ (reindex_eq_ordered_or_swapped (S.w d) u 3) (reindex_eq_ordered_or_swapped (S.w d) u 1) Θ hTheta5 h2 (hcNeZero 1)
      (by rw [hLower8, hComp10]) (by rw [k1_2, g1])
      (fun h => by have := (hHLocal (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := hBBound.trans hnca; rwa [hCombined3] at h)

theorem estimates_imply_swapped_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = L ∧
      ∀ b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = n746359 (C.S y).projectedUnitValuation b →
        Θ ≤ (C.S y).projectedUnitValuation (b 1 / b 3) ∧ (C.S y).projectedUnitValuation ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hCompat6.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨swapped_power_estimate (C.S y) d u L Θ hCompat6.ne hsum hL hPointwise3 h2 h1,
    swapped_approximation_estimate (C.S y) d u L Θ hCompat6.ne hsum hTheta5 h2 h1⟩

def eraseValuationOrder3 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem erase_valuation_order_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    eraseValuationOrder3 γ =
      ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold eraseValuationOrder3 size2
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem erase_valuation_order_monotone2 : Monotone eraseValuationOrder3 := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := dim_le_of_le5 ha hab
  rw [erase_valuation_order_of_ne_zero ha, erase_valuation_order_of_ne_zero hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem erase_valuation_order_of_zero_order {γ : Γ} (h : secondaryOrder γ = 0) : eraseValuationOrder3 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [erase_valuation_order_of_ne_zero h0]
  unfold size2
  unfold secondaryOrder at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem erase_valuation_order_max (a b : Γ) :
    eraseValuationOrder3 (max a b) = max (eraseValuationOrder3 a) (eraseValuationOrder3 b) :=
  erase_valuation_order_monotone2.map_max

theorem erased_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    eraseValuationOrder3 (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← erase_valuation_order_of_zero_order (S.real2 g), erase_valuation_order_of_ne_zero h1,
    erase_valuation_order_of_ne_zero h2, S.size]

theorem erased_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem erased_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
  rw [erased_coordinate_estimate D hb ha, erased_coordinate_estimate D ha hb]
  field_simp
  ring

theorem erased_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (swapPairs3 x) = -lam D x := by
  unfold lam
  exact erased_height_estimate D h1 h3

theorem swap_pairs_involutive3 {F : Type} (x : Fin 4 → F) : swapPairs3 (swapPairs3 x) = x := by
  funext i
  fin_cases i <;> rfl

theorem valuation_swap_pairs_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w (swapPairs3 u) = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [reindex_eq_ordered_or_swapped, swapPairs3, h1, h2, swap_apply_def]

theorem valuation_vector_dim_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ n746359 w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem valuation_vector_order_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem valuation_vector_comparison {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (reindex_eq_ordered_or_swapped w' v) = n746359 w v := by
  unfold reindex_eq_ordered_or_swapped
  rw [← Equiv.Perm.coe_mul]
  exact valuation_vector_order_bound w v _

theorem valuation_vector_product_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (swapPairs3 v) = n746359 w v := by
  rw [valuation_vector_dim_bound, valuation_vector_dim_bound]
  exact max_comm _ _

theorem valuation_vector_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : reindex_eq_ordered_or_swapped w v i ≠ 0 := by
  unfold reindex_eq_ordered_or_swapped
  exact h _

theorem valuation_pair_comparison2 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem valuation_comparison_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (coordinate_order_bound S d (not_lt.1 hc)) (not_le.2 hgh)

theorem coordinate_comparison_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = n746359 (S.w d) v) : S.projectedUnitValuation (v i) = n746359 S.projectedUnitValuation v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.projectedUnitValuation (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => coordinate_order_bound S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem bound_of_theta_le_a_sq {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (hThetaSq : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have hThetaBound17 : 0 < Θ := zero_lt_iff.2 hΘ
  have hThetaOne : Θ < 1 := lt_of_le_of_lt hThetaSq h2
  have hPowAux2 : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le hThetaBound17 hX) 3
  apply max_lt
  · rw [div_lt_one₀ hPowAux2]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos hThetaBound17 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) hThetaOne)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le hThetaOne (by norm_num)

theorem theta_coordinate_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (hTheta5 : secondaryOrder Θ = 0) (hH : LocalRadiusBounds D (S.w d) (S.δ d) b Θ) (hBBound : S.w d (b 3) = n746359 (S.w d) b) :
    Θ ≤ S.projectedUnitValuation (b 1 / b 3) ∧ S.projectedUnitValuation ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.projectedUnitValuation (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH hBBound
  have hw := erased_valuation_estimate S d
  have hLogQ3 := erase_valuation_order_of_zero_order hTheta5
  refine ⟨?_, ?_, ?_⟩
  · have := erase_valuation_order_monotone2 h1
    rwa [hLogQ3, hw] at this
  · have := erase_valuation_order_monotone2 h2
    simp only [erase_valuation_order_max, map_div₀, map_mul, map_pow, hw, hLogQ3] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := erase_valuation_order_monotone2 h3
    simp only [erase_valuation_order_max, map_div₀, map_mul, map_pow, hw, hLogQ3] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem theta_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (hValEq24 : w (b 0) = w (b 1))
    (hLamBound : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ M := by
  unfold normalizedLogDerivRatio lam at *
  simp only [h0, h1, h3] at h hLamBound
  have hx : logDeriv2 D (b 1 / b 0) = -logDeriv2 D (b 0 / b 1) := erased_height_estimate D (hb 0) (hb 1)
  have hxy : logDeriv2 D (b 0 / b 3) = logDeriv2 D (b 0 / b 1) + logDeriv2 D (b 1 / b 3) := by
    rw [erased_coordinate_estimate D (hb 0) (hb 3), erased_coordinate_estimate D (hb 0) (hb 1),
      erased_coordinate_estimate D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at hLamBound
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, hValEq24, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have hBVal : w (b 1 / b 0) = 1 := by
    rw [map_div₀, hValEq24, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, hBVal, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize logDeriv2 D (b 0 / b 1) = x at h hLamBound ⊢
  generalize logDeriv2 D (b 1 / b 3) = y at h hLamBound ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hLamBound)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem theta_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (hDerivAux2 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem theta_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (hWitness : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * normalizedLogDerivRatio D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (swapPairs3 v 0 / swapPairs3 v 1 * normalizedLogDerivRatio D (swapPairs3 v) ^ 7) ≤ M := by
  have e0 : swapPairs3 v 0 = v 2 := rfl
  have e1 : swapPairs3 v 1 = v 3 := rfl
  have e3 : swapPairs3 v 3 = v 1 := rfl
  have hPowBound : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hWitness 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self hPowBound]
  have hRatio03Unit : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self hPowBound]
  have hValEq23_2 : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self hPowBound]
  unfold normalizedLogDerivRatio lam at hA ⊢
  rw [e0, e1, e3]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, hValEq23_2, one_mul, map_pow]
  by_cases hl : logDeriv2 D (v 1 / v 3) = 0
  · rw [erased_height_estimate D (hWitness 1) (hWitness 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : logDeriv2 D (v 2 / v 3) / logDeriv2 D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 1 / v 3)) := by
    have := hWitness 0
    have := hWitness 1
    have := hWitness 3
    have hVSpec3 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [hVSpec3]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have hLt03 : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (hWitness 2) (hWitness 3)
    have hDerivAux2 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold logDeriv2; rw [h, zero_div])
    rw [erased_height_estimate D (hWitness 1) (hWitness 3), he, hLt03]
    unfold logDeriv2
    rw [hr]
    exact theta_ratio_estimate D _ _ (div_ne_zero (hWitness 0) (hWitness 1)) (div_ne_zero (hWitness 1) (hWitness 3)) hr0 hDerivAux2
  have hT : w (logDeriv2 D (v 2 / v 3) / logDeriv2 D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, hValEq23_2, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, hRatio03Unit, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem theta_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hNonzero : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (hTheta5 : secondaryOrder Θ = 0)
    (hThetaSq : Θ ≤ S.projectedUnitValuation 2) (hc : S.projectedUnitValuation (u 0 + u 1) < n746359 S.projectedUnitValuation u)
    (hd : S.w d (u 0 + u 1) < n746359 (S.w d) u) (hLamBound : lam D (reindex_eq_ordered_or_swapped (S.w d) u) ≠ 0)
    (hOneLeH : LocalRadiusBounds D (S.w d) (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) u) Θ)
    (hEntropyLe : LocalRadiusBounds D (S.w d) (S.δ d) (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) Θ)
    (h3 : S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3) = n746359 S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) :
    S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 0 / reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u) ^ 7) ≤
      max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1 / reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  have hSwap : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hSum23Eq : S.projectedUnitValuation (u 2 + u 3) < n746359 S.projectedUnitValuation u := by rw [hSwap, Valuation.map_neg]; exact hc
  have hU2EqU3 : S.w d (u 2 + u 3) < n746359 (S.w d) u := by rw [hSwap, Valuation.map_neg]; exact hd
  rw [valuation_vector_comparison] at h3
  have hn3 : ¬ S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) := by
    intro hlt
    have hs : reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3 = u 2 := by
      unfold reindex_eq_ordered_or_swapped
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.projectedUnitValuation (u 2 + u 3) = S.projectedUnitValuation (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at hSum23Eq
    exact lt_irrefl _ hSum23Eq
  have hOrderedThree : reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3 = u 3 := by
    unfold reindex_eq_ordered_or_swapped
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [hOrderedThree] at h3
  have hVal23Eq2 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) :=
    valuation_pair_comparison2 _ (by rw [add_comm, h3]; exact hSum23Eq)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  by_cases hCubeLe2 : S.w d (u 3) = n746359 (S.w d) u
  · have hNLeMax23 : S.w d (u 2) = S.w d (u 3) :=
      valuation_pair_comparison2 _ (by rw [add_comm, hCubeLe2]; exact hU2EqU3)
    have hNotLt32 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [hNLeMax23]; exact lt_irrefl _
    rcases lt_trichotomy (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) with hPair2 | hPair2 | hPair2
    · have hn : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := not_lt.2 hPair2.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (valuation_comparison_estimate S d hPair2).le
      have hsA : reindex_eq_ordered_or_swapped S.projectedUnitValuation u = u := by unfold reindex_eq_ordered_or_swapped; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : reindex_eq_ordered_or_swapped (S.w d) u = u := by unfold reindex_eq_ordered_or_swapped; rw [if_neg hnd, if_neg hNotLt32]; rfl
      rw [hsB] at hOneLeH
      rw [hsA]
      exact (theta_coordinate_estimate2 S d u Θ hTheta5 hOneLeH hCubeLe2).2.2
    · have hn : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by rw [hPair2]; exact lt_irrefl _
      have hsA : reindex_eq_ordered_or_swapped S.projectedUnitValuation u = u := by unfold reindex_eq_ordered_or_swapped; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : reindex_eq_ordered_or_swapped (S.w d) u = u ∘ swap 0 1 :=     by unfold reindex_eq_ordered_or_swapped; rw [if_pos hb, if_neg hNotLt32]; rfl
        rw [hsB] at hOneLeH hLamBound
        have hBBound : S.w d ((u ∘ swap 0 1) 3) = n746359  (S.w d) (u ∘ swap 0 1) := by
          rw [valuation_vector_order_bound]
          simpa [swap_apply_def] using hCubeLe2
        obtain ⟨c1, -, finiteness_branch_of_auxiliary_results⟩ := theta_coordinate_estimate2                 S d _ Θ hTheta5 hOneLeH hBBound
        have hX : S.projectedUnitValuation ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.projectedUnitValuation (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, hPair2]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 finiteness_branch_of_auxiliary_results
        exact theta_product_estimate D S.projectedUnitValuation u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) hNonzero hPair2 hLamBound (bound_of_theta_le_a_sq hΘ hThetaSq h2 c1) finiteness_branch_of_auxiliary_results
      · have hsB : reindex_eq_ordered_or_swapped (S.w d) u = u := by unfold      reindex_eq_ordered_or_swapped; rw [if_neg hb, if_neg hNotLt32]; rfl
        rw [hsB] at hOneLeH
        exact (theta_coordinate_estimate2 S d u Θ hTheta5          hOneLeH             hCubeLe2).2.2
    · have hEqCoord : S.w d (u 1) < S.w d (u 0) := valuation_comparison_estimate S d hPair2
      have hsA : reindex_eq_ordered_or_swapped S.projectedUnitValuation u = u ∘ swap 0 1 := by unfold reindex_eq_ordered_or_swapped; rw [if_pos hPair2, if_neg hn3]; rfl
      have hsB : reindex_eq_ordered_or_swapped (S.w d) u = u ∘ swap 0 1 := by unfold reindex_eq_ordered_or_swapped; rw [if_pos hEqCoord, if_neg hNotLt32]; rfl
      rw [hsB] at hOneLeH
      rw [hsA]
      have hBBound : S.w d ((u ∘ swap 0 1) 3) = n746359 (S.w d) (u ∘ swap 0 1) := by
        rw [valuation_vector_order_bound]
        simpa [swap_apply_def] using hCubeLe2
      exact (theta_coordinate_estimate2 S d _ Θ hTheta5 hOneLeH hBBound).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = n746359 (S.w d) u := hi.symm
    have hLe01B : S.w d (u 0) = n746359 (S.w d) u ∧ S.w d (u 1) = n746359 (S.w d) u := by
      fin_cases i
      · have h1 := valuation_pair_comparison2 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := valuation_pair_comparison2 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := valuation_pair_comparison2 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact hU2EqU3)
        exact absurd (h1.trans hi') hCubeLe2
      · exact absurd hi' hCubeLe2
    have hNonneg : S.projectedUnitValuation (u 0) = n746359 S.projectedUnitValuation u := coordinate_comparison_estimate S d u 0 hLe01B.1
    have hA1 : S.projectedUnitValuation (u 1) = n746359 S.projectedUnitValuation u := coordinate_comparison_estimate S d u 1 hLe01B.2
    have hn : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by rw [hNonneg, hA1]; exact lt_irrefl _
    have hsA : reindex_eq_ordered_or_swapped S.projectedUnitValuation u = u := by unfold reindex_eq_ordered_or_swapped; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : n746359 S.projectedUnitValuation u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have hRatio31Unit : S.projectedUnitValuation (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hVal13 : S.projectedUnitValuation (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hTwoLe11 : S.projectedUnitValuation (u 2 / u 1) = 1 := by rw [map_div₀, hVal23Eq2, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [hLe01B.1, hLe01B.2]; exact lt_irrefl _
    have key : S.projectedUnitValuation (swapPairs3 u 0 / swapPairs3 u 1 * normalizedLogDerivRatio D (swapPairs3 u) ^ 7) ≤
        max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.projectedUnitValuation ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : reindex_eq_ordered_or_swapped (S.w d) u = u ∘ swap 2 3 := by unfold reindex_eq_ordered_or_swapped; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at hEntropyLe hLamBound
        have hBBound : S.w d (swapPairs3 (u ∘ swap 2 3) 3) = n746359 (S.w d) (swapPairs3 (u ∘ swap 2 3)) := by
          rw [valuation_vector_product_bound, valuation_vector_order_bound]
          simpa [swapPairs3, swap_apply_def] using hLe01B.2
        obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := theta_coordinate_estimate2 S d            _ Θ hTheta5 hEntropyLe hBBound
        have e0 : swapPairs3 (u ∘ swap 2 3) 0 = u 3 := by simp [swapPairs3, swap_apply_def]
        have e1 : swapPairs3 (u ∘ swap 2 3) 1 = u 2 := by simp [swapPairs3, swap_apply_def]
        have e3 : swapPairs3 (u ∘ swap 2 3) 3 = u 1 := by simp [swapPairs3, swap_apply_def]
        rw [e0, e1, e3, hTwoLe11, one_pow, div_one] at finiteness_branch_of_auxiliary_results
        rw [e0, e1, e3, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (swapPairs3 (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [erased_product_estimate D _ (by simpa                        [swap_apply_def] using hNonzero 1)
            (by simpa [swap_apply_def] using hNonzero 2)]
          exact neg_ne_zero.2 hLamBound
        have hM : max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := bound_of_theta_le_a_sq (X := 1) hΘ hThetaSq              h2 (le_trans hThetaSq h2.le)
          rwa [one_pow, div_one] at this
        exact theta_product_estimate D S.projectedUnitValuation (swapPairs3 u) (swapPairs3     (u ∘ swap 2 3))
          (by simp [swapPairs3, swap_apply_def]) (by simp [swapPairs3, swap_apply_def])
          (by simp [swapPairs3, swap_apply_def]) (fun j =>    by fin_cases j <;> exact hNonzero _)
          (by simpa [swapPairs3] using hVal23Eq2) hl' hM finiteness_branch_of_auxiliary_results
      · have hsB : reindex_eq_ordered_or_swapped (S.w d) u = u := by unfold reindex_eq_ordered_or_swapped; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at hEntropyLe
        have hBBound : S.w d (swapPairs3 u 3) = n746359 (S.w d) (swapPairs3 u) := by
          rw [valuation_vector_product_bound]
          exact hLe01B.2
        obtain ⟨-, c2, finiteness_branch_of_auxiliary_results⟩ := theta_coordinate_estimate2      S d _ Θ hTheta5 hEntropyLe hBBound
        have e1 : swapPairs3 u 1 = u 3 := rfl
        have e3 : swapPairs3 u 3 = u 1 := rfl
        have e0 : swapPairs3 u 0 = u 2 := rfl
        rw [e1, e3, hRatio31Unit, one_pow, div_one] at finiteness_branch_of_auxiliary_results
        rw [e0, e1, e3] at c2
        exact ⟨finiteness_branch_of_auxiliary_results, c2⟩
    have hWitness := theta_power_estimate D S.projectedUnitValuation (swapPairs3 u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hNonzero _)
      (show S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 1) by rw [hVal23Eq2, h3, hA1])
      (show S.projectedUnitValuation (u 3) = S.projectedUnitValuation (u 1) by rw [h3, hA1])
      (show S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) by rw [hNonneg, hA1]) key.1 key.2
    rw [swap_pairs_involutive3] at hWitness
    rw [hVal13, one_pow, div_one]
    exact hWitness

theorem estimates_imply_theta_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = n746359 (C.S y).projectedUnitValuation b →
        (C.S y).projectedUnitValuation (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max ((C.S y).projectedUnitValuation 2 ^ 7 * Θ ^ 4 / (C.S y).projectedUnitValuation (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hE := estimates_imply_power_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  obtain ⟨hLocal, hDegreeLe, hOneLeH, hEntropyLe⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hCompat6.eq
    rwa [Fin.sum_univ_four] at this
  have hNonzero := hCompat6.ne
  have hLamBound : lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← hLocal, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact theta_height_estimate (C.S y) d u Θ hsum hNonzero hΘ hTheta5 h2 hE.1 hDegreeLe hLamBound hOneLeH hEntropyLe h3
  · have hSwap : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := theta_height_estimate (C.S y) d                   (swapPairs3 u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hNonzero _) hΘ hTheta5 h2
      (by
        show (C.S y).projectedUnitValuation (u 2 + u 3) < _
        rw [hSwap, Valuation.map_neg, valuation_vector_product_bound]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [hSwap, Valuation.map_neg, valuation_vector_product_bound]
        exact hDegreeLe)
      (by
        rw [valuation_swap_pairs_invariant, erased_product_estimate                       D _
          (valuation_vector_difference_bound _ u hNonzero 1) (valuation_vector_difference_bound         _ u hNonzero 3)]
        exact neg_ne_zero.2 hLamBound)
      (by rw [valuation_swap_pairs_invariant]; exact                      hEntropyLe)
      (by rw [valuation_swap_pairs_invariant, swap_pairs_involutive3];                   exact hOneLeH)
      (by rw [valuation_swap_pairs_invariant]; exact                      h3)
    rw [valuation_swap_pairs_invariant] at hm
    exact hm

theorem valuation_delta_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem valuation_delta_product_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem valuation_delta_difference_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have e3 := h2 _ _ hx hy
  have hEstimate12 := valuation_delta_product_bound h
  rw [hs, valuation_delta_bound h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) e3) hEstimate12
  rw [Valuation.map_neg]; exact e1

theorem delta_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem delta_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (logDeriv2 D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * logDeriv2 D k := by
    unfold symbol logDeriv2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem delta_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (logDeriv2 D k) := by
  have e : symbol D δ 1 k = δ 1 * logDeriv2 D k := by
    unfold symbol logDeriv2
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (valuation_delta_product_bound h) le_rfl

theorem delta_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem delta_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem delta_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hWeightAux4 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ' g k - halfSymbol D δ g k) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => hWeightAux4 (by rw [h, map_zero])
  have e : halfSymbol D δ' g k - halfSymbol D δ g k = ((δ' g - δ g - φ * D g) / g * logDeriv2 D k -
      (δ' k - δ k - φ * D k) / k * logDeriv2 D g) / 2 := by
    unfold halfSymbol symbol logDeriv2; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem delta_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hWeightAux4 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) :
    w (normalizedHalfSymbol D δ' v - normalizedHalfSymbol D δ v) ≤ max 1 (w (normalizedLogDerivRatio D v)) := by
  unfold normalizedHalfSymbol normalizedLogDerivRatio lam
  by_cases hl : logDeriv2 D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (logDeriv2 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (delta_scale_estimate D φ hWeightAux4 hc (div_ne_zero (hWitness 0) (hWitness 1))
    (div_ne_zero (hWitness 1) (hWitness 3))).trans (max_le ?_ ?_)
  · calc w (logDeriv2 D (v 0 / v 1)) = w (logDeriv2 D (v 0 / v 1)) / w (logDeriv2 D (v 1 / v 3)) *
          w (logDeriv2 D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (logDeriv2 D (v 1 / v 3)) = 1 * w (logDeriv2 D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem delta_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    (v v' : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (normalizedLogDerivRatio D v) < 1) : w (normalizedHalfSymbol D δ v) ≤ max 1 (w (normalizedHalfSymbol D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => hWeightAux4 (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have hRewrite7 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (hWitness 1)]
  unfold normalizedHalfSymbol lam at ⊢
  unfold normalizedLogDerivRatio lam at ht
  rw [eg, hRewrite7]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : logDeriv2 D k = 0
  · simp [hl]
  have hp : 0 < w (logDeriv2 D k) := (Valuation.pos_iff w).2 hl
  have hgk := delta_coordinate_estimate D hg hk
  have hTagSpec : w (logDeriv2 D g) < w (logDeriv2 D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have hBlockMulVal : w (logDeriv2 D (g * k)) = w (logDeriv2 D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right hTagSpec
  have hBlockMulNe : logDeriv2 D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at hBlockMulVal; exact hl ((Valuation.zero_iff w).1 hBlockMulVal.symm)
  have A1 := delta_pair_estimate D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := delta_product_estimate D h (g * k)
  have hHost := delta_pair_estimate D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [delta_ratio_estimate, delta_difference_estimate D δ k g] at hHost
  have hE5 : halfSymbol D δ g k + halfSymbol D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold halfSymbol
    rw [delta_difference_estimate D δ g (g * k)]
    ring
  have hE : w (halfSymbol D δ g k + halfSymbol D δ g⁻¹ (g * k)) ≤ w (logDeriv2 D k) := by
    rw [hE5, map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (logDeriv2 D (g * k)) ≤ w 2 * w (logDeriv2 D k) := by rw [hBlockMulVal]
    have hc : w 2 * w (logDeriv2 D g) ≤ w 2 * w (logDeriv2 D k) := mul_le_mul' le_rfl hTagSpec.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (hHost.trans hc)
  have eq : halfSymbol D δ g k / logDeriv2 D k = (halfSymbol D δ g k + halfSymbol D δ g⁻¹ (g * k)) / logDeriv2 D k -
      halfSymbol D δ g⁻¹ (g * k) / logDeriv2 D (g * k) * (logDeriv2 D (g * k) / logDeriv2 D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (logDeriv2 D (g * k)), hBlockMulVal, div_self hp.ne', mul_one]

theorem delta_order_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (normalizedLogDerivRatio D v) ≤ 1) :
    w (normalizedHalfSymbol D δ v) ≤ max 1 (w (normalizedHalfSymbol D δ (swapPairs3 v))) ∧
      w (normalizedHalfSymbol D δ (swapPairs3 v)) ≤ max 1 (w (normalizedHalfSymbol D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => hWeightAux4 (by rw [h, map_zero])
  have hFactorEq2 : normalizedHalfSymbol D δ (swapPairs3 v) = halfSymbol D δ (v 2 / v 3) (v 3 / v 1) / logDeriv2 D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (hWitness 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [hWitness 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (hWitness 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have hZero : v 2 / v 3 ≠ 0 := div_ne_zero (hWitness 2) (hWitness 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have hLt := hw 2
  unfold normalizedLogDerivRatio lam at ht
  rw [hFactorEq2]
  unfold normalizedHalfSymbol lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at hZero hLt hs' ht ⊢
  have hOpenImmersion : logDeriv2 D y⁻¹ = -logDeriv2 D y := by
    have := delta_coordinate_estimate D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [hOpenImmersion]
  by_cases hl : logDeriv2 D y = 0
  · simp [hl]
  have hp : 0 < w (logDeriv2 D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := delta_coordinate_estimate D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (logDeriv2 D x) ≤ w (logDeriv2 D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (logDeriv2 D z) ≤ w (logDeriv2 D y) := by
    have hSplit5 : logDeriv2 D z = -(x * logDeriv2 D x + y * logDeriv2 D y) / z := by
      unfold logDeriv2; field_simp; linear_combination hD
    rw [hSplit5, map_div₀, hLt, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have hBOne := delta_pair_estimate D h hx0 (inv_ne_zero hy0) hy0
  have hMonoParams := delta_pair_estimate D h hy0 (inv_ne_zero hy0) hy0
  have hInitialBound3 := delta_pair_estimate D h hy0 (inv_ne_zero hy0) hZero
  rw [mul_inv_cancel₀ hy0, delta_ratio_estimate] at hMonoParams
  rw [mul_inv_cancel₀ hy0] at hInitialBound3
  have S1 := delta_product_estimate D h y
  have WeightedMaximum := delta_product_estimate D h z
  have SubstitutionDerivativeSystem : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * logDeriv2 D y := by
    have hCoeff2 : D x = -D y - D z := by linear_combination hD
    unfold symbol logDeriv2
    rw [hCoeff2]
    field_simp
    ring
  have hBSq : w ((δ x + δ y + δ z) * logDeriv2 D y) ≤ w 2 * w (logDeriv2 D y) := by
    rw [map_mul]
    exact mul_le_mul' (valuation_delta_difference_bound h hs' hx1.le hy1.le hLt.le) le_rfl
  have inverseStageScale : x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) + z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y) =
      ((δ x + δ y + δ z) * logDeriv2 D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * logDeriv2 D y) := by
    rw [← SubstitutionDerivativeSystem]
    unfold halfSymbol
    rw [delta_difference_estimate D δ z y⁻¹, delta_difference_estimate D δ y z]
    field_simp
    ring
  have hR : w (x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) + z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) ≤ 1 := by
    rw [inverseStageScale, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 hWeightAux4) hp),
      map_mul]
    have hb : w 2 * w (logDeriv2 D z) ≤ w 2 * w (logDeriv2 D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (logDeriv2 D y) → w (x * t) ≤ w 2 * w (logDeriv2 D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have hFirstMoment : ∀ t, w t ≤ w 2 * w (logDeriv2 D y) → w (z * t) ≤ w 2 * w (logDeriv2 D y) := fun t ht' => by
      rw [map_mul, hLt, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le hBSq
      (hxm _ hBOne)) (hxm _ S1)) (hxm _ hMonoParams)) (hFirstMoment _ (WeightedMaximum.trans hb))) (hFirstMoment _ (hInitialBound3.trans hb))
  constructor
  · have ex : halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y = x⁻¹ * ((x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) +
        z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) - z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hLt, one_mul]
  · have hSplit5 : halfSymbol D δ z y⁻¹ / -logDeriv2 D y = z⁻¹ * ((x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) +
        z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) - x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y)) := by
      field_simp; ring
    rw [hSplit5, map_mul, map_inv₀, hLt, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem delta_dimension_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  have := delta_coordinate_estimate D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem delta_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hWeightAux4 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (ht : w (normalizedLogDerivRatio D v) ≤ 1) (hd : w (normalizedHalfSymbol D δ' v) ≤ 1) : w (normalizedHalfSymbol D δ v) ≤ 1 := by
  have h1 := delta_max_estimate D φ hWeightAux4 hc v hWitness
  rw [max_eq_left ht] at h1
  have e : normalizedHalfSymbol D δ v = normalizedHalfSymbol D δ' v - (normalizedHalfSymbol D δ' v - normalizedHalfSymbol D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem delta_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : IsApproximateDerivation2 2 w δ) (φ : F)
    (hWeightAux4 : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (hWitness : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (normalizedLogDerivRatio D v) < 1) (hd : w (normalizedHalfSymbol D δ' v') ≤ 1) : w (normalizedHalfSymbol D δ v) ≤ 1 := by
  by_cases hl : logDeriv2 D (v 1 / v 3) = 0
  · unfold normalizedHalfSymbol lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (logDeriv2 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have hTagSpec : w (logDeriv2 D (v 0 / v 1)) < w (logDeriv2 D (v 1 / v 3)) := by
    unfold normalizedLogDerivRatio lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (normalizedLogDerivRatio D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have hRewrite7 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (hWitness 1)]
    unfold normalizedLogDerivRatio lam
    rw [eg, hRewrite7, delta_dimension_estimate D hg, delta_coordinate_estimate D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right hTagSpec]
    exact (div_le_one₀ hp).2 hTagSpec.le
  have hj' := delta_height_estimate D φ hWeightAux4 hc v' hv' ht' hd
  exact (delta_power_estimate D h hWeightAux4 v v' hWitness h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem bound_of_j_le_nested_max {a j integratedStepDimension t c : Γ} (hj : j ≤ max integratedStepDimension (max 1 t))
    (hA : a ^ 2 * integratedStepDimension ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem bound_of_x_le_theta_power_max {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have hThetaOne : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) hThetaOne
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have hPowSeven3 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans hPowSeven3)
    _ = two ^ 7 := mul_one _

theorem nested_max_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.projectedUnitValuation ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (S.projectedUnitValuation 2 ^ 7) (S.projectedUnitValuation (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact coordinate_order_bound S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact coordinate_order_bound S d h)

theorem nested_max_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1)) (h21 : S.projectedUnitValuation 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.projectedUnitValuation (normalizedHalfSymbol D δ v) ≤ 1 := by
  have h' := nested_max_coordinate_bound S d δ v h
  have e1 : S.projectedUnitValuation (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem nested_max_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * normalizedLogDerivRatio D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (normalizedLogDerivRatio D v) < 1 := by
  have h := bound_of_x_le_theta_power_max hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (normalizedLogDerivRatio D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem nested_max_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    {Θ : Γ} (hWeightAux4 : S.projectedUnitValuation 2 ≠ 0) (h21 : S.projectedUnitValuation 2 < 1) (h1 : Θ ≤ S.projectedUnitValuation (v 1 / v 3))
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h0 : Θ ≠ 0)
    (hG : S.projectedUnitValuation (v 0 / v 1 * normalizedLogDerivRatio D v ^ 7) ≤
      max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.projectedUnitValuation ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D S.δ0 v ^ 14) ≤ max (S.projectedUnitValuation 2 ^ 7) (S.projectedUnitValuation (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := nested_max_coordinate_bound S d (S.δ d) v hd
  have hT := bound_of_x_le_theta_power_max hG h1 h2 h0 h21
  have hj := delta_max_estimate D φ hWeightAux4 hc v hWitness
  have hj' : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 v) ≤ max (S.projectedUnitValuation (normalizedHalfSymbol D (S.δ d) v)) (max 1 (S.projectedUnitValuation (normalizedLogDerivRatio D v))) := by
    have e : normalizedHalfSymbol D S.δ0 v = normalizedHalfSymbol D (S.δ d) v - (normalizedHalfSymbol D (S.δ d) v - normalizedHalfSymbol D S.δ0 v) := by ring
    rw [e]
    exact (S.projectedUnitValuation.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact bound_of_j_le_nested_max hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem valuation_algebra_estimate {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (normalizedHalfSymbol D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem valuation_vector_permutation_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : n746359 w (v ∘ f) = n746359 w v := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem swap_pairs_eq_comp_vector {F : Type} (v : Fin 4 → F) :
    swapPairs3 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem valuation_vector_swap_left {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (swapPairs3 v) = n746359 w v := by
  rw [swap_pairs_eq_comp_vector]
  exact valuation_vector_permutation_bound w v _ (by decide)

theorem valuation_vector_swap_right {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ n746359 w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem valuation_pair_max_bound {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem pair_max_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (coordinate_order_bound S d (not_lt.1 hc)) (not_le.2 hgh)

theorem valuation_tuple_left_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hPair2 : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : reindex_eq_ordered_or_swapped w u = u := by
  unfold reindex_eq_ordered_or_swapped; rw [if_neg hPair2, if_neg h23]; rfl

theorem valuation_tuple_right_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hPair2 : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : reindex_eq_ordered_or_swapped w u = u ∘ swap 0 1 := by
  unfold reindex_eq_ordered_or_swapped; rw [if_pos hPair2, if_neg h23]; rfl

theorem valuation_tuple_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hPair2 : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : reindex_eq_ordered_or_swapped w u = u ∘ swap 2 3 := by
  unfold reindex_eq_ordered_or_swapped; rw [if_neg hPair2, if_pos h23]; rfl

theorem valuation_tuple_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : reindex_eq_ordered_or_swapped w u 3 = u 3 := by
  unfold reindex_eq_ordered_or_swapped; rw [if_neg h23]; split_ifs <;> rfl

theorem valuation_tuple_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : reindex_eq_ordered_or_swapped w u 3 = u 2 := by
  unfold reindex_eq_ordered_or_swapped; rw [if_pos h23]; split_ifs <;> rfl

theorem valuation_tuple_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w (swapPairs3 u) = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by
  have e0 : swapPairs3 u 0 = u 2 := rfl
  have e1 : swapPairs3 u 1 = u 3 := rfl
  have e2 : swapPairs3 u 2 = u 0 := rfl
  have e3 : swapPairs3 u 3 = u 1 := rfl
  unfold reindex_eq_ordered_or_swapped
  rw [e0, e1, e2, e3]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem swap_pairs_swap_pairs2 {F : Type} (v : Fin 4 → F) : swapPairs3 (swapPairs3 v) = v := by
  funext i; fin_cases i <;> rfl

theorem pair_symmetry_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (hWeightAux4 : S.projectedUnitValuation 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (hThetaSq : Θ ≤ S.projectedUnitValuation 2) (hc0 : S.projectedUnitValuation (u 2 + u 3) < n746359 S.projectedUnitValuation u)
    (hEqCoord : S.w d (u 0 + u 1) < n746359 (S.w d) u) (hC23LtC02 : S.w d (u 2 + u 3) < n746359 (S.w d) u)
    (hHAux : LocalRadiusBounds D (S.w d) (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) u) Θ)
    (hCoeffEq27 : LocalRadiusBounds D (S.w d) (S.δ d) (swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)) Θ)
    (hG : ∀ b ∈ [reindex_eq_ordered_or_swapped S.projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)], S.projectedUnitValuation (b 3) = n746359 S.projectedUnitValuation b →
      S.projectedUnitValuation (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [reindex_eq_ordered_or_swapped S.projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)], S.projectedUnitValuation (b 3) = n746359 S.projectedUnitValuation b →
      Θ ≤ S.projectedUnitValuation (b 1 / b 3))
    (hDistBound : S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3) = n746359 S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) :
    S.projectedUnitValuation ((reindex_eq_ordered_or_swapped S.projectedUnitValuation u 0 / reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1) ^ 2 * normalizedHalfSymbol D S.δ0 (reindex_eq_ordered_or_swapped S.projectedUnitValuation u) ^ 14) ≤
      max (S.projectedUnitValuation 2 ^ 7) (S.projectedUnitValuation (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 0 / reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1) ^ 2) := by
  have h21 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.alpha_grade_zero_projection
  have hGAux := hG _ (by simp) hDistBound
  have hFc := hF _ (by simp) hDistBound
  have hAux7 := hG (swapPairs3 (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) (by simp)
  have hFa := hF (swapPairs3 (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) (by simp)
  have hSwapSurj : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have hBaseBound32 : ¬ S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) := by
    intro hP
    rw [valuation_tuple_product_bound _ _ hP, reindex_eq_ordered_or_swapped, valuation_vector_permutation_bound _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at hDistBound
    rw [S.projectedUnitValuation.map_add_eq_of_lt_left hP, hDistBound] at hc0
    exact lt_irrefl _ hc0
  have hPowLe7 : S.projectedUnitValuation (u 3) = n746359 S.projectedUnitValuation u := by
    have := hDistBound
    rw [valuation_tuple_max_bound _ _ hBaseBound32, reindex_eq_ordered_or_swapped, valuation_vector_permutation_bound _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have hTwoPow3 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) := by
    apply valuation_pair_max_bound S.projectedUnitValuation (a := u 3)
    rw [add_comm, hPowLe7]; exact hc0
  by_cases hfd : S.w d (u 3) = n746359 (S.w d) u
  ·
    have hTwoPow : S.w d (u 2) = S.w d (u 3) := by
      apply valuation_pair_max_bound (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact hC23LtC02
    have hNotLt32Aux : ¬ S.w d (u 3) < S.w d (u 2) := by rw [hTwoPow]; exact lt_irrefl _
    by_cases hZeroOne : S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0)
    · have hLowerBound25 := pair_max_coordinate_estimate S d hZeroOne
      rw [valuation_tuple_right_bound _ _ hZeroOne hBaseBound32] at hGAux hFc ⊢
      rw [valuation_tuple_right_bound _ _ hLowerBound25 hNotLt32Aux] at hHAux
      have hd := (hHAux (by
        rw [valuation_vector_permutation_bound _ _ _ (hSwapSurj 0 1)]; exact hfd)).2.2.2.1
      exact nested_max_power_bound S d _ (fun i => hu _) hWeightAux4 h21 hFc hThetaSq hΘ hGAux hd
    · rw [valuation_tuple_left_bound _ _ hZeroOne hBaseBound32] at hGAux hFc ⊢
      by_cases hLowerBound25 : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := by
          rcases lt_trichotomy (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) with hl | he | hg
          · exact absurd (pair_max_coordinate_estimate S d hl) (not_lt.2 hLowerBound25.le)
          · exact he
          · exact absurd hg hZeroOne
        rw [valuation_tuple_right_bound _ _ hLowerBound25 hNotLt32Aux] at hHAux
        have hd := (hHAux (by
          rw [valuation_vector_permutation_bound _ _ _ (hSwapSurj 0 1)]; exact hfd)).2.2.2.1
        have hj := nested_max_product_bound S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 0) from he.symm) h21 hd
        have ht := nested_max_height_bound u (hu 1) he h21 hFc hThetaSq hΘ hGAux
        exact valuation_algebra_estimate u (delta_approximation_estimate D hap φ hWeightAux4 hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [valuation_tuple_left_bound _ _ hLowerBound25 hNotLt32Aux] at hHAux
        have hd := (hHAux hfd).2.2.2.1
        exact nested_max_power_bound S d _ hu hWeightAux4 h21 hFc hThetaSq hΘ hGAux hd
  ·
    have hCombo01Lt : S.w d (u 0) = n746359 (S.w d) u ∧ S.w d (u 1) = n746359 (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : n746359 (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := valuation_pair_max_bound (S.w d) (a := u 0) (b := u 1)
          (by rw [← show n746359 (S.w d) u = S.w d (u 0) from hi']; exact hEqCoord)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := valuation_pair_max_bound (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show n746359 (S.w d) u = S.w d (u 1) from hi']; exact hEqCoord)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := valuation_pair_max_bound (S.w d) (a := u 2) (b := u 3)
          (by rw [← show n746359 (S.w d) u = S.w d (u 2) from hi']; exact hC23LtC02)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have hInvariant3 : ∀ i, S.projectedUnitValuation (u i) = S.projectedUnitValuation (u 3) := by
      have hValThree : ∀ j, S.projectedUnitValuation (u j) ≤ S.projectedUnitValuation (u 3) := fun j => hPowLe7 ▸ valuation_vector_swap_right _ _ j
      have hControl4 : ∀ j, S.w d (u j) = n746359 (S.w d) u → S.projectedUnitValuation (u j) = S.projectedUnitValuation (u 3) := fun j hj =>
        le_antisymm (hValThree j) (coordinate_order_bound S d
          (hj ▸ valuation_vector_swap_right (S.w d) u 3))
      intro i; fin_cases i
      · exact hControl4 0 hCombo01Lt.1
      · exact hControl4 1 hCombo01Lt.2
      · exact hTwoPow3
      · rfl
    have hZeroOne : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by
      rw [hInvariant3 0, hInvariant3 1]; exact lt_irrefl _
    have hLowerBound25 : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [hCombo01Lt.1, hCombo01Lt.2]; exact lt_irrefl _
    rw [valuation_tuple_left_bound _ _ hZeroOne hBaseBound32] at hGAux hFc hAux7 hFa ⊢
    have hfa2 : S.projectedUnitValuation (swapPairs3 u 3) = n746359 S.projectedUnitValuation (swapPairs3 u) := by
      rw [valuation_vector_swap_left, ← hPowLe7]; exact hInvariant3 1
    have hGEval2 := hAux7 hfa2
    have hFAuxiliary2 := hFa hfa2
    have hVal01Eq : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := (hInvariant3 0).trans (hInvariant3 1).symm
    have hPowAux4 := nested_max_height_bound (swapPairs3 u) (hu 3) hTwoPow3 h21 hFAuxiliary2 hThetaSq hΘ hGEval2
    have htu := nested_max_height_bound u (hu 1) hVal01Eq h21 hFc hThetaSq hΘ hGAux
    suffices hajNe : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 (swapPairs3 u)) ≤ 1 by
      refine valuation_algebra_estimate u ?_
      exact ((delta_order_estimate D hap hWeightAux4 u hu hs hInvariant3 htu.le).1).trans (max_le le_rfl hajNe)
    by_cases hNotLt32Aux : S.w d (u 3) < S.w d (u 2)
    · rw [valuation_tuple_pair_bound _ _ hLowerBound25 hNotLt32Aux] at hCoeffEq27
      have hd := (hCoeffEq27 (by
        rw [valuation_vector_swap_left, valuation_vector_permutation_bound _ _ _ (hSwapSurj 2 3)]
        exact hCombo01Lt.2)).2.2.2.1
      have hj := nested_max_product_bound S d (S.δ d) (swapPairs3 (u ∘ swap 2 3)) (hu _)
        (show S.projectedUnitValuation (u 3) = S.projectedUnitValuation (u 2) from hTwoPow3.symm) h21 hd
      exact delta_approximation_estimate D hap φ hWeightAux4 hc (swapPairs3 u) (swapPairs3 (u ∘ swap 2 3))
        (fun i => by
        rw [swap_pairs_eq_comp_vector]; exact hu _) (fun i => by
        rw [swap_pairs_eq_comp_vector]; exact hu _) rfl rfl rfl hPowAux4 hj
    · rw [valuation_tuple_left_bound _ _ hLowerBound25 hNotLt32Aux] at hCoeffEq27
      have hd := (hCoeffEq27 (by rw [valuation_vector_swap_left]; exact hCombo01Lt.2)).2.2.2.1
      have hj := nested_max_product_bound S d (S.δ d) (swapPairs3 u) (hu _)
        (show S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) from hTwoPow3) h21 hd
      exact delta_height_estimate D φ hWeightAux4 hc (swapPairs3 u) (fun i => by
        rw [swap_pairs_eq_comp_vector]; exact hu _) hPowAux4.le hj

theorem estimates_imply_pair_symmetry_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = n746359 (C.S y).projectedUnitValuation b →
        (C.S y).projectedUnitValuation ((b 0 / b 1) ^ 2 * normalizedHalfSymbol D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).projectedUnitValuation 2 ^ 7) ((C.S y).projectedUnitValuation (b 0 / b 1) ^ 2) := by
  intro hGAux7 hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1 b hb h3
  have hE := estimates_imply_power_bound hGAux7 hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hF3 := estimates_imply_swapped_bound hGAux7 hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hGLePow := estimates_imply_theta_bound hGAux7 hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  obtain ⟨-, hEqCoord, hOneLeH, hEntropyLe⟩ := h1
  have hu := hCompat6.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := hCompat6.eq; rwa [Fin.sum_univ_four] at this
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hWeightAux4 : (C.S y).projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hPP23Eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).projectedUnitValuation (u 2 + u 3) < n746359 (C.S y).projectedUnitValuation u := by
    rw [hPP23Eq, Valuation.map_neg]; exact hE.1
  have hC23LtC02 : (C.S y).w d (u 2 + u 3) < n746359 ((C.S y).w d) u := by
    rw [hPP23Eq, Valuation.map_neg]; exact hEqCoord
  have hF' := fun b hb h => (hF3.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact pair_symmetry_estimate (C.S y) d u hu hsum hWeightAux4 hΘ h2 hc0 hEqCoord hC23LtC02 hOneLeH hEntropyLe hGLePow hF' h3
  · have hua : ∀ i, swapPairs3 u i ≠ 0 := fun i => by rw [swap_pairs_eq_comp_vector]; exact hu _
    have hsa : swapPairs3 u 0 + swapPairs3 u 1 + swapPairs3 u 2 + swapPairs3 u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have hSwapBaseSum23Lt : (C.S y).projectedUnitValuation (swapPairs3 u 2 + swapPairs3 u 3) < n746359 (C.S y).projectedUnitValuation (swapPairs3 u) := by
      rw [valuation_vector_swap_left]; exact hE.1
    have hSwapSum01Lt : (C.S y).w d (swapPairs3 u 0 + swapPairs3 u 1) < n746359 ((C.S y).w d) (swapPairs3 u) := by
      rw [valuation_vector_swap_left]; exact hC23LtC02
    have hSwapSum23Lt : (C.S y).w d (swapPairs3 u 2 + swapPairs3 u 3) < n746359 ((C.S y).w d) (swapPairs3 u) := by
      rw [valuation_vector_swap_left]; exact hEqCoord
    have hmem : ∀ b, b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation (swapPairs3 u), swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation (swapPairs3 u))] →
        b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)] := by
      intro b hb
      rw [valuation_tuple_ratio_bound, swap_pairs_swap_pairs2] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := pair_symmetry_estimate (C.S y) d (swapPairs3 u) hua hsa hWeightAux4 hΘ h2 hSwapBaseSum23Lt hSwapSum01Lt hSwapSum23Lt
      (by rw [valuation_tuple_ratio_bound]; exact hEntropyLe)
      (by rw [valuation_tuple_ratio_bound, swap_pairs_swap_pairs2]; exact hOneLeH)
      (fun b hb => hGLePow b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [valuation_tuple_ratio_bound]; exact h3)
    rwa [valuation_tuple_ratio_bound] at this

theorem coordinate_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) (h : secondaryOrder (S.w d g) = 0) :
    S.w d g = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.projectedUnitValuation).2 hg
  exact le_antisymm (le_of_dim_le_of_order_zero h1 h0 h (S.real2 g) (S.size d g).le)
    (le_of_dim_le_of_order_zero h0 h1 (S.real2 g) h (S.size d g).ge)

theorem coordinate_strict_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  apply coordinate_dim_comparison
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem lt_of_dim_lt10 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  by_contra hc
  exact absurd (dim_le_of_le5 hy (not_lt.1 hc)) (not_le.2 h)

theorem strict_dim_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply lt_of_dim_lt10 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.real2 h) (S.real2 g) (not_lt.1 hc)) (not_le.2 hgh)

theorem div_le_div_right3 {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem le_of_div_le_div_right {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem coordinate_division_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : ArithmeticCore.DiophantineExamples.o153732 D S.projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D S.projectedUnitValuation u) :
    ArithmeticCore.DiophantineExamples.o153732 D (S.w d) u < ArithmeticCore.DiophantineExamples.f670928 D (S.w d) u := by
  unfold ArithmeticCore.DiophantineExamples.f670928 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : n746359 (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u i j < ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2 →
      ArithmeticCore.DiophantineExamples.pp D (S.w d) u i j < ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold ArithmeticCore.DiophantineExamples.pp at hij ⊢
    have h1 : S.projectedUnitValuation (u i * u j * logDeriv2 D (u i / u j) ^ 7) <
        S.projectedUnitValuation (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (div_le_div_right3 (n746359 S.projectedUnitValuation u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := strict_dim_coordinate_estimate S d h1
    by_contra hle
    exact absurd (le_of_div_le_div_right hn (not_lt.1 hle)) (not_le.2 h2)
  unfold ArithmeticCore.DiophantineExamples.o153732 at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem height_division_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (swapPairs3 b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : swapPairs3 b 1 / swapPairs3 b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [swapPairs3]
  simp only [lam, logDeriv2]
  rw [e, key, Valuation.map_neg]

theorem valuation_tuple_division_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem valuation_tuple_scale_bound {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b := by
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have e3 : w (reindex_eq_ordered_or_swapped w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold reindex_eq_ordered_or_swapped
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (reindex_eq_ordered_or_swapped w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold reindex_eq_ordered_or_swapped
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (u i0) ≤ w (b 3) → w (b 3) = n746359 w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := valuation_tuple_division_bound w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← hiBound3]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨swapPairs3 (reindex_eq_ordered_or_swapped w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (reindex_eq_ordered_or_swapped w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨swapPairs3 (reindex_eq_ordered_or_swapped w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (reindex_eq_ordered_or_swapped w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨reindex_eq_ordered_or_swapped w u, by simp, full (reindex_eq_ordered_or_swapped w u) (by simp) (by
      show w (u 2) ≤ w (reindex_eq_ordered_or_swapped w u 3)
      rw [e3]; exact le_max_left _ _)⟩
  · exact ⟨reindex_eq_ordered_or_swapped w u, by simp, full (reindex_eq_ordered_or_swapped w u) (by simp) (by
      show w (u 3) ≤ w (reindex_eq_ordered_or_swapped w u 3)
      rw [e3]; exact le_max_right _ _)⟩

theorem estimates_imply_division_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = n746359 (C.S y).projectedUnitValuation b →
        if (C.S y).projectedUnitValuation (b 0 + b 1) < (C.S y).projectedUnitValuation (b 1) then
          (C.S y).projectedUnitValuation (b 1 * scaledPairSumHalfSymbol D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).projectedUnitValuation (b 1 / b 3)
        else (C.S y).projectedUnitValuation (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1 b hb h3
  have hE := estimates_imply_power_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hF := estimates_imply_swapped_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hGCube := estimates_imply_theta_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  obtain ⟨⟨q0, hqPos2⟩, hB0⟩ := estimates_imply_valuation_bound hG hQ K F D u hCompat6 hApprox B hB C y
  have hC := (estimates_imply_product_bound hG hQ K F D u hCompat6 hApprox B hB C y d).1
  have hA := estimates_imply_coordinate_bound hG hQ K F D u hCompat6 hApprox B hB C y d
  have hWeightAux4 := coordinate_strict_dim_bound (C.S y) d
  obtain ⟨hLocal, hU0EqU1, hHs, hHLocal⟩ := h1
  have hRAux : ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have hMinLtMax := coordinate_division_bound (C.S y) d u (hCompat6.ne 0) hE.2
    have hApproxAtD := approximable_family_of_coordinate_est hG K F D u hCompat6 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (hWeightAux4 ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC hMinLtMax hU0EqU1 (hLocal ▸ hL) hΘ (hWeightAux4 ▸ h2)
      (by
        intro b' hb' hTLe
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs hTLe).1, (hHs hTLe).2.1, (hHs hTLe).2.2.1⟩
        · exact ⟨(hHLocal hTLe).1, (hHLocal hTLe).2.1, (hHLocal hTLe).2.2.1⟩)
    obtain ⟨b', hb', hTLe⟩ := valuation_tuple_scale_bound ((C.S y).w d) u
    have hH : LocalRadiusBounds D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, hLocal⟩
      · exact ⟨hHLocal, (height_division_bound D _ _).trans hLocal⟩
    have hr := hApproxAtD b' hb' hTLe
    have h5 := (hH.1 hTLe).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 hTLe).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have hApproxBase3 := approximable_family_of_coordinate_est hG K F D u hCompat6 (C.S y).projectedUnitValuation (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).alpha_grade_zero_projection hqPos2 (hB0 q0 hqPos2).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hGCube b hb h3⟩)
  have hLamBound : (C.S y).projectedUnitValuation (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (height_division_bound D _ _).trans hF.1
  have hr := hApproxBase3 b hb h3
  rw [← hA.1, hRAux, hLamBound] at hr
  have hLPow98Ne : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have hPowLePow : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).projectedUnitValuation (b 0 + b 1) < (C.S y).projectedUnitValuation (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hPowLePow).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hPowLePow).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← hr]

end estimates_imply_dimension_bound

theorem estimates_imply_dimension_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).projectedUnitValuation (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hE := estimates_imply_dimension_bound.estimates_imply_power_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hF := estimates_imply_dimension_bound.estimates_imply_swapped_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hGCube := estimates_imply_dimension_bound.estimates_imply_theta_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hH := estimates_imply_dimension_bound.estimates_imply_pair_symmetry_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have hI := estimates_imply_dimension_bound.estimates_imply_division_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d h2 h1
  have imported_bound_spec : ∀ b ∈ [reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u, swapPairs3 (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)], LocalRadiusBounds D (C.S y).projectedUnitValuation (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hGCube b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, imported_bound_spec _ (by simp), imported_bound_spec _ (by simp)⟩
theorem compare_of_dim_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (ho : secondaryOrder a = secondaryOrder b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def ValuationsAgreeOn {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, secondaryOrder (w' g) = -secondaryOrder (w g) ∧ size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem valuations_agree_on_apply {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : ValuationsAgreeOn w w' T len) {g : F} (hg : g ∈ T) (ho : secondaryOrder (w g) = 0) :
    w' g = w g := by
  by_cases hStepAux5 : g = 0
  · simp [hStepAux5]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact compare_of_dim_le (by simpa using hStepAux5) (by simpa using hStepAux5) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem valuations_agree_on_mono {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : ValuationsAgreeOn w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem valuations_agree_on_subset {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : ValuationsAgreeOn w w' T len) {A hBOne hMonoParams : F} (h1 : hBOne ≠ 0) (h2 : hMonoParams ≠ 0)
    (hm : A ≠ 0 → A / hBOne ∈ T ∧ A / hMonoParams ∈ T) (h : w A ≤ max (w hBOne) (w hMonoParams)) :
    w' A ≤ max (w' hBOne) (w' hMonoParams) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, rho_inv_mul_rho⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((valuations_agree_on_mono hT h1 m1).mp h)
  · exact le_max_of_le_right ((valuations_agree_on_mono hT h2 rho_inv_mul_rho).mp h)

theorem list_member_expression_bound {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ boundedLaurentProducts 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem list_expression_bound_mono {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) : a = 0 ∨ a ∈ boundedLaurentProducts M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem list_expression_mul_bound {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) (hb : b = 0 ∨ b ∈ boundedLaurentProducts M L) :
    a * b = 0 ∨ a * b ∈ boundedLaurentProducts (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases prodB : b = 0
  · simp [prodB]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left prodB
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have hAtZero3 : f i = 0 := by
      by_contra hc
      exact prodB (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, hAtZero3]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem list_expression_inv_bound {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ boundedLaurentProducts N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem list_expression_add_bound {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) (hb : b = 0 ∨ b ∈ boundedLaurentProducts M L) :
    a / b = 0 ∨ a / b ∈ boundedLaurentProducts (N + M) L := by
  rw [div_eq_mul_inv]; exact list_expression_mul_bound ha (list_expression_inv_bound hb)

theorem list_expression_neg_bound {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ boundedLaurentProducts (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact list_expression_mul_bound ih ha

theorem coordinate_list_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ boundedLaurentProducts N (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ extendedComparisonSet D δ q u :=
  ((list_expression_bound_mono hN hx).resolve_left x0)

theorem coordinate_expression_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u) :
    x = 0 ∨ x ∈ boundedLaurentProducts 1 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) :=
  list_member_expression_bound _ (List.mem_append_left _ hx)

theorem height_expression_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧ u i ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧ u i + u j ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧
    logDeriv2 D (u i / u j) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧ halfSymbol D δ (u i / u k) (u j / u k) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧
    scaledPairSumHalfSymbol D δ u ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => logDeriv2 D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => halfSymbol D δ (u i / u k) (u j / u k)) → x ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [permutePairing]

def coordinateTestSet {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)

theorem coordinate_test_set_finite {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (hStepAux5 : g ≠ 0) (hK6 : k ≠ 0) :
    halfSymbol D δ (g * k) k - halfSymbol D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [halfSymbol, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem coordinate_mem_test_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (normalizedHalfSymbol D δ b - halfSymbol D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have hStepAux5 : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hK6 : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [normalizedHalfSymbol, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, coordinate_test_set_finite D δ hStepAux5 hK6, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have two_mul_dist_le_of_geodesics : w 2 ≠ 0 := by simpa using h2
  have real_weight_iff_rat_weight : w g ≠ 0 := by simpa using hStepAux5
  have theta_transport_of_fixes_level_eight : w k ≠ 0 := by simpa using hK6
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero two_mul_dist_le_of_geodesics (mul_ne_zero real_weight_iff_rat_weight theta_transport_of_fixes_level_eight)))]
  exact auxiliary_bound_of_function_estimate.mul g k

theorem valuation_difference_comparison {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem valuation_scalar_comparison {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = n746359 v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem test_set_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    reindex_eq_ordered_or_swapped w' u = reindex_eq_ordered_or_swapped w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, valuations_agree_on_mono hT (hu i) (coordinate_list_bound
      (list_expression_add_bound (coordinate_expression_bound (height_expression_bound D δ u j 0 0).2.1)
        (coordinate_expression_bound (height_expression_bound D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [reindex_eq_ordered_or_swapped, key]

theorem test_set_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hPow20 : (2 : F) ≠ 0)
    (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (exists_rational_approx : IsApproximateDerivation2 2 w' δ) (hTheta5 : secondaryOrder Θ = 0)
    (hX : w (u (π 3)) = n746359 w (u ∘ π) → LocalRadiusBounds D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ boundedLaurentProducts 8 (coordinateTestSet D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * scaledPairSumHalfSymbol D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : LocalRadiusBounds D w δ (u ∘ π) Θ) : LocalRadiusBounds D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => hCompat6.ne _
  have blockTest : ∀ i, u (π i) = 0 ∨ u (π i) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u (π i) 0 0).2.1
  have MatrixSubspaceSizeProperties : (2 : F) = 0 ∨ (2 : F) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 0 0 0).1
  have scaledOrbitSet : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u (π 0) (π 1) 0).2.2.1
  have hPermBlockCases : ∀ i j, logDeriv2 D (u (π i) / u (π j)) = 0 ∨
      logDeriv2 D (u (π i) / u (π j)) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i j =>
    coordinate_expression_bound (height_expression_bound D δ u (π i) (π j) 0).2.2.2.1
  have hPermRankCases : halfSymbol D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      halfSymbol D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [LocalRadiusBounds, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = n746359 w (u ∘ π) := by
    have e := (valuation_scalar_comparison w' (u ∘ π) 3).mp hP'
    refine (valuation_scalar_comparison w (u ∘ π) 3).mpr fun i => ?_
    exact (valuations_agree_on_mono hT (hb 3) (coordinate_list_bound (list_expression_add_bound (blockTest i) (blockTest 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, hNonneg7, hwX, hFiveFactor⟩ := hX hP (by simpa only [LocalRadiusBounds, Function.comp_apply] using h)
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, -⟩ := h hP
  have SideFactorFamily : X ∈ extendedComparisonSet D δ q u := coordinate_list_bound hXm (by norm_num) hNonneg7
  have hXBound13 : w' X = Θ := (valuations_agree_on_apply hT SideFactorFamily (hwX ▸ hTheta5)).trans hwX
  have topRightBlock : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have HeightBudgetEstimates := list_expression_add_bound (blockTest 1) (blockTest 3)
  refine ⟨?_, ?_, ?_, ?_, hFiveFactor hXBound13⟩
  · rw [← hXBound13]
    refine (valuations_agree_on_mono hT topRightBlock (coordinate_list_bound (list_expression_add_bound hXm HeightBudgetEstimates) (by norm_num)
      (div_ne_zero hNonneg7 topRightBlock))).mp ?_
    rw [hwX]; exact c1
  · have hBOne : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hPow20) (pow_ne_zero _ hNonneg7)
    have hMonoParams : X ^ 7 ≠ 0 := pow_ne_zero _ hNonneg7
    have MulGroupRing := list_expression_neg_bound (list_expression_add_bound scaledOrbitSet (blockTest 3)) 7
    have := valuations_agree_on_subset hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) hBOne hMonoParams
      (fun hA => ⟨coordinate_list_bound (list_expression_add_bound MulGroupRing (list_expression_mul_bound
        (list_expression_neg_bound MatrixSubspaceSizeProperties 7) (list_expression_neg_bound hXm 4))) (by norm_num) (div_ne_zero hA hBOne),
        coordinate_list_bound (list_expression_add_bound MulGroupRing (list_expression_neg_bound hXm 7)) (by norm_num)
          (div_ne_zero hA hMonoParams)⟩)
      (by simpa only [map_pow, map_mul, hwX] using c2)
    simpa only [map_pow, map_mul, hXBound13] using this
  · have hBOne : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hPow20) (pow_ne_zero _ hNonneg7)) (pow_ne_zero _ topRightBlock)
    have hMonoParams : X ^ 7 ≠ 0 := pow_ne_zero _ hNonneg7
    have hPermTestCases : normalizedLogDerivRatio D (u ∘ π) = 0 ∨ normalizedLogDerivRatio D (u ∘ π) ∈ boundedLaurentProducts 2 (coordinateTestSet D δ q u) :=
      list_expression_add_bound (hPermBlockCases 0 1) (hPermBlockCases 1 3)
    have MulGroupRing := list_expression_mul_bound (list_expression_add_bound (blockTest 0) (blockTest 1)) (list_expression_neg_bound hPermTestCases 7)
    have := valuations_agree_on_subset hT (A := u (π 0) / u (π 1) * normalizedLogDerivRatio D (u ∘ π) ^ 7) hBOne hMonoParams
      (fun hA => ⟨coordinate_list_bound (list_expression_add_bound MulGroupRing (list_expression_add_bound (list_expression_mul_bound
        (list_expression_neg_bound MatrixSubspaceSizeProperties 7) (list_expression_neg_bound hXm 4)) (list_expression_neg_bound HeightBudgetEstimates 3)))
          (by norm_num) (div_ne_zero hA hBOne),
        coordinate_list_bound (list_expression_add_bound MulGroupRing (list_expression_neg_bound hXm 7)) (by norm_num)
          (div_ne_zero hA hMonoParams)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, hwX] using finiteness_branch_of_auxiliary_results)
    simpa only [map_pow, map_mul, map_div₀, hXBound13] using this
  · have e1 := coordinate_mem_test_set D auxiliary_bound_of_function_estimate hPow20 (u ∘ π) hb
    have e1_2 := coordinate_mem_test_set D exists_rational_approx hPow20 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 e1_2
    set M := halfSymbol D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have EntrywiseBound : M = 0 ∨ M ∈ boundedLaurentProducts 2 (coordinateTestSet D δ q u) := list_expression_add_bound hPermRankCases (hPermBlockCases 1 3)
    have hEqAux6 := valuation_difference_comparison e1 slotLabels
    have hBOne : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ hPow20
    have hMonoParams : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have hPairAtTwo := list_expression_neg_bound (list_expression_add_bound (blockTest 0) (blockTest 1)) 2
    have MulGroupRing := list_expression_mul_bound hPairAtTwo (list_expression_neg_bound EntrywiseBound 14)
    have := valuations_agree_on_subset hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) hBOne hMonoParams
      (fun hA => ⟨coordinate_list_bound (list_expression_add_bound MulGroupRing (list_expression_neg_bound MatrixSubspaceSizeProperties 7)) (by norm_num)
          (div_ne_zero hA hBOne),
        coordinate_list_bound (list_expression_add_bound MulGroupRing hPairAtTwo) (by norm_num) (div_ne_zero hA hMonoParams)⟩)
      (by simpa only [map_pow] using hEqAux6)
    refine valuation_difference_comparison (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact e1_2

theorem valuation_sum_max_bound {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra hNonzero
  rw [w.map_add_of_distinct_val hNonzero] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem test_set_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (hc : w (reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1) < w (reindex_eq_ordered_or_swapped w u 1)) (hP : ∀ i, w (reindex_eq_ordered_or_swapped w u i) ≤ w (reindex_eq_ordered_or_swapped w u 3)) :
    reindex_eq_ordered_or_swapped w u = u := by
  have hPP23Eq : u 2 + u 3 = -(u 0 + u 1) := by
    have := hCompat6.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases hPair2 : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [reindex_eq_ordered_or_swapped, hPair2, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_sum_max_bound w hc') (ne_of_lt hPair2)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [reindex_eq_ordered_or_swapped, hPair2, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [reindex_eq_ordered_or_swapped, hPair2, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [hPP23Eq, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [reindex_eq_ordered_or_swapped, hPair2, h23]

theorem test_set_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (hc : w (reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3) < w (reindex_eq_ordered_or_swapped w u 3)) (hP : ∀ i, w (reindex_eq_ordered_or_swapped w u i) ≤ w (reindex_eq_ordered_or_swapped w u 1)) :
    reindex_eq_ordered_or_swapped w u = u := by
  have hPP23Eq : u 2 + u 3 = -(u 0 + u 1) := by
    have := hCompat6.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases hPair2 : w (u 1) < w (u 0) <;> simpa [reindex_eq_ordered_or_swapped, hPair2, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_sum_max_bound w hc') (ne_of_lt h23)
  by_cases hPair2 : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [reindex_eq_ordered_or_swapped, hPair2, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [reindex_eq_ordered_or_swapped, hPair2, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left hPair2
    rw [← neg_neg (u 0 + u 1), ← hPP23Eq, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [reindex_eq_ordered_or_swapped, hPair2, h23]

theorem test_set_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ boundedLaurentProducts 8 (coordinateTestSet D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * scaledPairSumHalfSymbol D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => hCompat6.ne _
  have blockTest : ∀ i, u (π i) = 0 ∨ u (π i) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u (π i) 0 0).2.1
  have scaledOrbitSet : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), list_expression_bound_mono (by norm_num) (list_expression_add_bound (blockTest 1) (blockTest 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := hCompat6.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (valuations_agree_on_mono hT s0 (coordinate_list_bound (list_expression_add_bound (blockTest 1) scaledOrbitSet) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem test_set_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ boundedLaurentProducts 8 (coordinateTestSet D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := hCompat6.ne
  have blockTest : ∀ i, u i = 0 ∨ u i ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u i 0 0).2.1
  have scaledOrbitSet : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 0 1 0).2.2.1
  have hPairSymbolCases : scaledPairSumHalfSymbol D δ u = 0 ∨ scaledPairSumHalfSymbol D δ u ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 0 0 0).2.2.2.2.2
  have lowPair : lam D u = 0 ∨ lam D u ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 1 3 0).2.2.2.1
  have topRightBlock : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hRatio13Ne2 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hwAux2 : w ((u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self topRightBlock, mul_one]
  refine ⟨(u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 / (u 1 / u 3), list_expression_add_bound (list_expression_neg_bound
    (list_expression_add_bound (list_expression_mul_bound (blockTest 1) hPairSymbolCases) lowPair) 2) (list_expression_add_bound (blockTest 1) (blockTest 3)),
    fun h0 => hΘ (by rw [← hwAux2, h0, map_zero]), hwAux2, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := hCompat6.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← valuations_agree_on_mono hT s0 (coordinate_list_bound (list_expression_add_bound (blockTest 1) scaledOrbitSet) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ hRatio13Ne2]

theorem test_set_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hPow20 : (2 : F) ≠ 0)
    (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (exists_rational_approx : IsApproximateDerivation2 2 w' δ) (hL : L ≠ 0) (hPointwise3 : secondaryOrder L = 0) (hΘ : Θ ≠ 0)
    (hTheta5 : secondaryOrder Θ = 0)
    (hopen : reindex_eq_ordered_or_swapped w u = u → w (u 1) = n746359 w u → w (u 2 + u 3) < w (u 3) →
      LocalRadiusBounds D w' δ (swapPairs3 u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := hCompat6.ne
  unfold ArithmeticCore.DiophantineExamples.One at h ⊢
  obtain ⟨hLBound2, hs, hOneLeH, hEntropyLe⟩ := h
  have hRangeAux6 := test_set_valuation_bound hT hu
  rw [hRangeAux6]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with hPermDef
  have hπ : reindex_eq_ordered_or_swapped w u = u ∘ π := by simp only [reindex_eq_ordered_or_swapped, hPermDef, Perm.coe_mul]
  have blockTest : ∀ i, u i = 0 ∨ u i ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at hLBound2 ⊢
    have relativeMass : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← hLBound2, h0, map_zero])
    have hPermLamMem : lam D (u ∘ π) ∈ extendedComparisonSet D δ q u := coordinate_list_bound (x := lam D (u ∘ π))
      (coordinate_expression_bound (height_expression_bound D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) relativeMass
    exact (valuations_agree_on_apply hT hPermLamMem (by rw [hLBound2]; exact hPointwise3)).trans hLBound2
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold n746359 at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := hCompat6.off 0 1 (by decide)
    have scaledOrbitSet : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
      coordinate_expression_bound (height_expression_bound D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← valuations_agree_on_mono hT s0 (coordinate_list_bound (list_expression_add_bound (blockTest k) scaledOrbitSet)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at hOneLeH ⊢
    refine test_set_coordinate_bound π hT hCompat6 hPow20 auxiliary_bound_of_function_estimate exists_rational_approx hTheta5 (fun hP hh => ?_) hOneLeH
    obtain ⟨-, -, -, -, widthFactor⟩ := hh hP
    simp only [Function.comp_apply] at widthFactor
    by_cases hCompare : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos hCompare] at widthFactor
      have e : reindex_eq_ordered_or_swapped w u = u := test_set_product_bound hCompat6 w (by rw [hπ]; exact hCompare)
        (by rw [hπ]; exact (valuation_scalar_comparison w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have chartData4 : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [chartData4, hu'] at hCompare widthFactor ⊢
      exact test_set_power_bound hT hCompat6 hΘ hCompare widthFactor
    · rw [if_neg hCompare] at widthFactor
      exact test_set_ratio_bound π hT hCompat6 hCompare widthFactor
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hcEq
    have hc0 : (π * c) 0 = π 2 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hcBound3 : (π * c) 2 = π 0 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : swapPairs3 (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [swapPairs3, hcEq, swap_apply_of_ne_of_ne]
    by_cases hO : w (reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3) < w (reindex_eq_ordered_or_swapped w u 3) ∧
        ∀ i, w (reindex_eq_ordered_or_swapped w u i) ≤ w (reindex_eq_ordered_or_swapped w u 1)
    · have e := test_set_difference_bound hCompat6 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((valuation_scalar_comparison w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at hEntropyLe ⊢
      refine test_set_coordinate_bound (π * c) hT hCompat6 hPow20 auxiliary_bound_of_function_estimate exists_rational_approx hTheta5 (fun hP hh => ?_) hEntropyLe
      obtain ⟨-, -, -, -, widthFactor⟩ := hh hP
      simp only [Function.comp_apply] at widthFactor
      have hP' := (valuation_scalar_comparison w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' widthFactor ⊢
      have hCompare : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro hCompare
        apply hO
        rw [hπ]
        refine ⟨hCompare, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg hCompare] at widthFactor
      have := test_set_ratio_bound (Θ := Θ) (w' := w') (π * c) hT hCompat6
        (by simpa only [hc0, hc1] using hCompare) (by simpa only [hc1, hc3] using widthFactor)
      simpa only [hc0, hc1, hc3] using this

namespace estimates_imply_approximation_bound

theorem test_set_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (hThetaSq : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = n746359 w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : LocalRadiusBounds D w δ (swapPairs3 u) Θ) :
    ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u := by
  have hu : ∀ i, u i ≠ 0 := hCompat6.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hCompat6.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (valuation_scalar_comparison w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := valuation_sum_max_bound w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hPair2 : w (u 0) = w (u 1) := by
    apply valuation_sum_max_bound w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (swapPairs3 u 3) = n746359 w (swapPairs3 u) := by
    refine (valuation_scalar_comparison w (swapPairs3 u) 3).mpr fun i => ?_
    fin_cases i <;> simp [swapPairs3, hle]
  obtain ⟨c1, -, finiteness_branch_of_auxiliary_results, -, -⟩ := h hPa
  have hNondegAll : Θ ≤ w (u 3 / u 1) := c1
  have hPowerMap : w (u 2 / u 3 * (logDeriv2 D (u 2 / u 3) / logDeriv2 D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := finiteness_branch_of_auxiliary_results
  set hScaledBound := logDeriv2 D (u 2 / u 3) / logDeriv2 D (u 3 / u 1) with htc
  have hLamBound : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have hD13Aux : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply hLamBound; simp [lam, logDeriv2, h0]
  have hBlock31Eq : logDeriv2 D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, logDeriv2]
    field_simp
    field_simp at e2
    linear_combination e2
  have hBlock23Eq : logDeriv2 D (u 2 / u 3) = -(hScaledBound * lam D u) := by
    rw [htc, hBlock31Eq]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have hKey : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * logDeriv2 D (u 3 / u 1) := by simp only [logDeriv2]; field_simp
    rw [hBlock31Eq] at e
    linear_combination e
  have hDEstimate : D (u 2 / u 3) = -(u 2 / u 3 * (hScaledBound * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * logDeriv2 D (u 2 / u 3) := by simp only [logDeriv2]; field_simp
    rw [hBlock23Eq] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * hScaledBound with hDataZ
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have hD01Eq : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, hKey, hDEstimate, hDataZ]
    field_simp; ring
  have hBlock01 : logDeriv2 D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [logDeriv2]; rw [hD01Eq]; field_simp
  have hRhoPos : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have hRhoIneq : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have hPowSevenLtOne : w hScaledBound ^ 7 < 1 := by
    have e : w (u 2 / u 3 * hScaledBound ^ 7) = w hScaledBound ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at hPowerMap
    refine lt_of_le_of_lt hPowerMap (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos hRhoPos 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le hNondegAll 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left hRhoIneq zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hThetaSq 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hStrictAux2 : w hScaledBound < 1 := by
    by_contra hh
    exact absurd hPowSevenLtOne (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have hProdPos : 0 < w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) / n746359 w u ^ 2 := by
    have hn : n746359 w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : logDeriv2 D (u 1 / u 3) ≠ 0 := hLamBound
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have hPP23Eq : u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * hScaledBound ^ 7) := by
    rw [hBlock23Eq]; simp only [lam]; field_simp
  have hRatio23 : w (-(u 2 / u 1) * hScaledBound ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w hScaledBound ^ 7 ≤ 1 * w hScaledBound ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact hRhoIneq) zero_le
      _ = w hScaledBound ^ 7 := one_mul _
      _ < 1 := hPowSevenLtOne
  have hPP23Le : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [hPP23Eq, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hProdPos hRatio23
  have hEntry01 : u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [hBlock01]; simp only [lam]; field_simp
  have coneImage : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * hScaledBound)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact hStrictAux2
  have hValZeroOne : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, hPair2, ← map_div₀]; exact hRhoIneq
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le coneImage (by norm_num)
  have hInvBounds : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [hEntry01, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hProdPos hValZeroOne
  unfold ArithmeticCore.DiophantineExamples.o153732 ArithmeticCore.DiophantineExamples.f670928
  exact lt_of_lt_of_le (max_lt hInvBounds hPP23Le)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem char_zero_coordinate_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hPow20 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.projectedUnitValuation 2 := by
    apply compare_of_dim_le ((Valuation.ne_zero_iff _).mpr hPow20)
      ((Valuation.ne_zero_iff _).mpr hPow20) (S.size d 2)
    rw [S.real2]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem coordinate_test_set_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem valuation_vector_test_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    ArithmeticCore.DiophantineExamples.nu2 w v E ≤ max (ArithmeticCore.DiophantineExamples.nu2 w v E') (ArithmeticCore.DiophantineExamples.nu2 w v (E - E')) := by
  have key : ∀ X, ArithmeticCore.DiophantineExamples.nu2 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold ArithmeticCore.DiophantineExamples.nu2
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem estimates_imply_test_set_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      ActiveKeysBounded D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C y d σ τ E hE
  have h2 := char_zero_coordinate_estimate (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u hCompat6 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      ArithmeticCore.DiophantineExamples.IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have hNormV := (hQ K F D u hCompat6 hApprox B hB C).2 y d ((σ * τ) 0)
  unfold ArithmeticCore.DiophantineExamples.to_absolute_value_apply at hNormV
  rw [dif_pos hex] at hNormV
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (coordinate_test_set_estimate hCompat6 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [ArithmeticCore.DiophantineExamples.nu2, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        valuation_vector_test_bound _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ hNormV) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem permuted_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := by
  obtain ⟨heq, hNonzero, hoff, i, j, hij⟩ := hCompat6
  refine ⟨?_, fun k => hNonzero (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem fin_four_sup_comp_perm (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem fin_four_double_sup_comp_perm (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem valuation_tuple_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u :=
  fin_four_sup_comp_perm (fun i => w (u i)) σ

theorem permuted_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w (u ∘ σ) i j = ArithmeticCore.DiophantineExamples.pp D w u (σ i) (σ j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [valuation_tuple_perm_invariant]
  rfl

theorem permuted_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.f670928 D w u := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  simp only [permuted_height_bound]
  exact fin_four_double_sup_comp_perm (fun i j => ArithmeticCore.DiophantineExamples.pp D w u i j) σ

theorem approximable_family_of_permutation : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → ActiveKeysBounded D w δ q u → ActiveKeysBounded D w δ q (swapPairs3 u) →
    ArithmeticCore.DiophantineExamples.LocalConfiguration D w u → w (scaledPairSumHalfSymbol D δ (swapPairs3 u)) = w (scaledPairSumHalfSymbol D δ u) := by
  intro hG K F _ _ _ _ _ D u hCompat6 w δ q h2 hA hF hPointwise3 hNondeg17 hN
  have hGlobalEstimate2 := hG.1.2.2.2.2.2
  have hLocal4 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hcEq
  have hac : swapPairs3 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [swapPairs3, hcEq, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hcBound3 : c 2 = 0 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at hNondeg17 ⊢
  have hCompatPerm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ c) := permuted_coordinate_bound hCompat6 c
  have hPP23Eq : u 2 + u 3 = -(u 0 + u 1) := by
    have := hCompat6.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : n746359 w (u ∘ c) = n746359 w u := valuation_tuple_perm_invariant w u c
  have hep : ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ c) = ArithmeticCore.DiophantineExamples.f670928 D w u := permuted_approximation_bound D w u c
  have hnn : ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ c) = ArithmeticCore.DiophantineExamples.o153732 D w u := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    rw [permuted_height_bound, permuted_height_bound, hc0, hc1, hcBound3, hc3]
    exact max_comm _ _
  have hFourK : pairMaxRatio w (u ∘ c) = pairMaxRatio w u := by
    unfold pairMaxRatio
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, hcBound3, hc3]
    rw [min_comm]
  have hControl : ArithmeticCore.DiophantineExamples.LocalConfiguration D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [hPP23Eq, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [hPP23Eq, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (hGlobalEstimate2 K F D u hCompat6 w δ q h2 hA hF hPointwise3 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (hGlobalEstimate2 K F D (u ∘ c) hCompatPerm w δ q h2 hA hF hNondeg17
    (by rw [hnn, hep]; exact hN.1)).2.2 hControl
  obtain ⟨hRBound, hSigmaScale, -⟩ := hLocal4 K F D u hCompat6 w δ q h2 hA hF
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u = ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (u ∘ c) := by
    have e : (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 8 =
        (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← hSigmaScale c, hRA, hFourK, hep]
    have h0 : (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 6 ≠ 0 := by
      intro h0; apply hRBound; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize at hjs
  rw [if_pos hN, if_pos hControl, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have hMaxNe2 : n746359 w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hCompat6.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hCompat6.ne i)
  have hSeven := mul_left_cancel₀ hpr (mul_right_cancel₀ hMaxNe2 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp hSeven).symm

theorem pair_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7) ∈
      extendedComparisonSet D δ q u := by
  have blockTest := fun i => coordinate_expression_bound (q := q) (height_expression_bound D δ u i 0 0).2.1
  have hPairTest := fun i j => coordinate_expression_bound (q := q) (height_expression_bound D δ u i j 0).2.2.2.1
  have isDefinable := fun i j => list_expression_mul_bound (list_expression_mul_bound (blockTest i) (blockTest j))
    (list_expression_neg_bound (hPairTest i j) 7)
  exact coordinate_list_bound (list_expression_add_bound (isDefinable b.1 b.2) (isDefinable a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem pair_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : ArithmeticCore.DiophantineExamples.pp D w u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D w u b.1 b.2) :
    ArithmeticCore.DiophantineExamples.pp D w' u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, ArithmeticCore.DiophantineExamples.pp D v u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold ArithmeticCore.DiophantineExamples.pp
    have h0 : 0 < n746359 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← valuations_agree_on_mono hT ha (pair_product_estimate D δ q u a b ha hb)]

theorem pair_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (h : ArithmeticCore.DiophantineExamples.LocalConfiguration D w u) : ArithmeticCore.DiophantineExamples.LocalConfiguration D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := hCompat6.ne
  have ite_mem2 : u 0 + u 1 ≠ 0 := hCompat6.off 0 1 (by decide)
  have scaledOrbitSet := coordinate_expression_bound (q := q) (height_expression_bound D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← valuations_agree_on_mono hT ite_mem2 (coordinate_list_bound (list_expression_add_bound
      (coordinate_expression_bound (q := q) (height_expression_bound D δ u i 0 0).2.1) scaledOrbitSet) (by norm_num)
      (div_ne_zero (hu i) ite_mem2))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold ArithmeticCore.DiophantineExamples.o153732 ArithmeticCore.DiophantineExamples.f670928 at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (pair_ratio_estimate hT hu (0, 1) c hc.1)
    (pair_ratio_estimate hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem pair_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 ∧ S.projectedUnitValuation 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : secondaryOrder (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact compare_of_dim_le (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.real2])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem pair_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pair_ratio_product_identity (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem pair_ratio_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (scaledPairSumHalfSymbol D δ (swapPairs3 u)) = w (scaledPairSumHalfSymbol D δ u)) :
    w (u 3 * scaledPairSumHalfSymbol D δ (swapPairs3 u) / lam D (swapPairs3 u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (swapPairs3 u) = -lam D u := by
    show logDeriv2 D (u 3 / u 1) = -logDeriv2 D (u 1 / u 3)
    rw [← inv_div]
    exact pair_height_estimate D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact pair_ratio_product_identity _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end estimates_imply_approximation_bound

theorem estimates_imply_pair_product_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).projectedUnitValuation 2 → Θ ≤ (C.S y').projectedUnitValuation 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → reindex_eq_ordered_or_swapped ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = n746359 ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      LocalRadiusBounds D ((C.S y').w d') ((C.S y').δ d') (swapPairs3 u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, hETBound⟩ := C.edge _ _ hE
  have hT : ValuationsAgreeOn ((C.S y).w d) ((C.S y').w d')
      (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) len := hETBound
  have hDeltaPos : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have hPow20 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨hTwoEq2, hPairPower⟩ := estimates_imply_approximation_bound.pair_power_estimate (C.S y) d
  obtain ⟨hTwoEqPrime, hPairPowerPrime⟩ := estimates_imply_approximation_bound.pair_power_estimate (C.S y') d'
  have hWeightAux4 : (C.S y).w d 2 < 1 := hTwoEq2 ▸ hPairPower
  have hTwoLeOne : (C.S y').w d' 2 < 1 := hTwoEqPrime ▸ hPairPowerPrime
  have hThetaLe12 : Θ ≤ (C.S y).w d 2 := hTwoEq2 ▸ h2
  have hFirst := h1
  unfold ArithmeticCore.DiophantineExamples.One at hFirst
  rw [e] at hFirst
  obtain ⟨hLBound2, -, -, hHLocal⟩ := hFirst
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← hLBound2, h0])
  have hnn := estimates_imply_approximation_bound.test_set_approximation_bound hCompat6 ((C.S y).w d) ((C.S y).δ d) Θ hWeightAux4 hThetaLe12 hl hP hc hHLocal
  have hEntry01 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hCompat6.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (valuation_scalar_comparison _ u 1).mp hP 3
  have hN : ArithmeticCore.DiophantineExamples.LocalConfiguration D ((C.S y).w d) u :=
    ⟨hnn, by rw [hEntry01, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [hEntry01, Valuation.map_neg]; exact hc⟩
  have hN' : ArithmeticCore.DiophantineExamples.LocalConfiguration D ((C.S y').w d') u := estimates_imply_approximation_bound.pair_scale_estimate hT hCompat6 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hcEq
  have hac : swapPairs3 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [swapPairs3, hcEq, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [hcEq, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hTestOne := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u hCompat6 hApprox B hB C y d 1
  have hTestC := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u hCompat6 hApprox B hB C y d c
  have hTestOnePrime := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u hCompat6 hApprox B hB C y' d' 1
  have hTestCPrime := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u hCompat6 hApprox B hB C y' d' c
  rw [← hac] at hTestC hTestCPrime
  simp only [Perm.coe_one, Function.comp_id] at hTestOne hTestOnePrime
  have hIndexJ := estimates_imply_approximation_bound.approximable_family_of_permutation hG K F D u hCompat6 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    hWeightAux4 ((C.S y).ap d) (C.frob y d) hTestOne hTestC hN
  have hJ' := estimates_imply_approximation_bound.approximable_family_of_permutation hG K F D u hCompat6 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') hTwoLeOne ((C.S y').ap d') (C.frob y' d') hTestOnePrime hTestCPrime hN'
  rw [← hDeltaPos] at hJ'
  have exists_rational_approx : IsApproximateDerivation2 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hDeltaPos]; exact (C.S y').ap d'
  rw [← hDeltaPos, hac]
  refine test_set_coordinate_bound c hT hCompat6 hPow20 ((C.S y).ap d) exists_rational_approx hTheta5 (fun hPc hh => ?_)
    (by rw [← hac]; exact hHLocal)
  obtain ⟨-, -, -, -, widthFactor⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at widthFactor ⊢
  rw [if_pos hc] at widthFactor
  have hb : ∀ i, u i ≠ 0 := hCompat6.ne
  have blockTest : ∀ i, u i = 0 ∨ u i ∈ boundedLaurentProducts 1 (coordinateTestSet D ((C.S y).δ d) (C.q y d) u) := fun i =>
    coordinate_expression_bound (height_expression_bound D _ u i 0 0).2.1
  have hPairSymbolCases : scaledPairSumHalfSymbol D ((C.S y).δ d) u = 0 ∨
      scaledPairSumHalfSymbol D ((C.S y).δ d) u ∈ boundedLaurentProducts 1 (coordinateTestSet D ((C.S y).δ d) (C.q y d) u) :=
    coordinate_expression_bound (height_expression_bound D _ u 0 0 0).2.2.2.2.2
  have lowPair : lam D u = 0 ∨ lam D u ∈ boundedLaurentProducts 1 (coordinateTestSet D ((C.S y).δ d) (C.q y d) u) :=
    coordinate_expression_bound (height_expression_bound D _ u 1 3 0).2.2.2.1
  have hwAux2 := (estimates_imply_approximation_bound.pair_ratio_product_estimate D _ _ hb Θ hIndexJ).mp widthFactor
  refine ⟨(u 1 * scaledPairSumHalfSymbol D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), list_expression_add_bound
    (list_expression_neg_bound (list_expression_add_bound (list_expression_mul_bound (blockTest 1) hPairSymbolCases) lowPair) 2)
    (list_expression_add_bound (blockTest 1) (blockTest 3)), fun h0 => hΘ (by rw [← hwAux2, h0, map_zero]), hwAux2,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [hEntry01, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (estimates_imply_approximation_bound.pair_ratio_product_estimate D _ _ hb Θ hJ').mpr hX'

theorem estimates_imply_approximation_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).projectedUnitValuation 2 → Θ ≤ (C.S y').projectedUnitValuation 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, hETBound⟩ := C.edge _ _ hE
  have hT : ValuationsAgreeOn ((C.S y).w d) ((C.S y').w d')
      (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) len := hETBound
  have hDeltaPos : (C.S y).δ d = (C.S y').δ d' := hδ
  have hPow20 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_rational_approx : IsApproximateDerivation2 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hDeltaPos]; exact (C.S y').ap d'
  rw [← hDeltaPos]
  refine test_set_height_bound hT hCompat6 hPow20 ((C.S y).ap d) exists_rational_approx hL hPointwise3 hΘ hTheta5 (fun e hP hc => ?_) h1
  rw [hDeltaPos]
  exact estimates_imply_pair_product_bound hG hQ K F D u hCompat6 hApprox B hB C hx L Θ hL hPointwise3 hΘ hTheta5 y d y' d' hE
    h2 h2' h1 e hP hc

theorem expression_bound_of_one_le {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ boundedLaurentProducts N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem positive_degree_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ extendedComparisonSet D δ q u := by
  unfold extendedComparisonSet ArithmeticCore.DiophantineExamples.comparisonList
  rw [List.cons_append]
  exact expression_bound_of_one_le 400 (by norm_num) 2 _

theorem value_comparison_of_dim_le (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (ho : secondaryOrder a = secondaryOrder b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [size2] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [secondaryOrder] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem closed_char_zero_coordinate_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (x y : C.V) :
    (C.S x).projectedUnitValuation 2 = (C.S y).projectedUnitValuation 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have reduction_main2 : ∀ (z : C.V) d, secondaryOrder ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, size2 ((C.S z).projectedUnitValuation 2) = size2 ((C.S C.root).projectedUnitValuation 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (positive_degree_coordinate_bound D _ _ u)).2.1
      simp only [reduction_main2, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply value_comparison_of_dim_le _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).real2 2, (C.S y).real2 2]


theorem coordinate_contraction_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem bound_of_contracting_coefficients {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have hSixAux : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left hSixAux _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left hSixAux _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem contracting_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * n746359 w u) : ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u := by
  have ha0 := hu.ne 0
  have hA7 := hu.ne 1
  have haAux6 := hu.ne 2
  have haLower2 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < n746359 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * n746359 w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * n746359 w u := le_trans (le_max_right _ _) hs
  have hComparison5 : w 2 * n746359 w u < n746359 w u := mul_lt_of_lt_one_left hpos h2
  have hPair2 : w (u 0 + u 1) < n746359 w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) hComparison5
  have h23 : w (u 2 + u 3) < n746359 w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact hPair2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : n746359 w u = w (u i) := hi
  have hPair23Aux : w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) hComparison5) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) hComparison5) (lt_irrefl _)
    · have a : w (u 2) = n746359 w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = n746359 w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨hWeightAux4, hPowBound⟩ := hPair23Aux
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, hPowBound, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, hPowBound, div_le_iff₀ hpos]
    exact h1
  have hValEq23_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, hWeightAux4, hPowBound, div_self hpos.ne']
  have hValThreeTwo : w (u 3 / u 2) = 1 := by rw [map_div₀, hWeightAux4, hPowBound, div_self hpos.ne']
  have hBlock01 : logDeriv2 D (u 0 / u 1) = logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 1 / u 3) := by
    rw [coordinate_contraction_bound D ha0 hA7, coordinate_contraction_bound D ha0 haLower2,
      coordinate_contraction_bound D hA7 haLower2]
    ring
  have hBlock23Eq : logDeriv2 D (u 2 / u 3) =
      -((u 0 / u 3) * logDeriv2 D (u 0 / u 3) + (u 1 / u 3) * logDeriv2 D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [coordinate_contraction_bound D haAux6 haLower2, coordinate_contraction_bound D ha0 haLower2,
      coordinate_contraction_bound D hA7 haLower2]
    unfold logDeriv2
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (logDeriv2 D (u 0 / u 1)) ≤ max (w (logDeriv2 D (u 0 / u 3))) (w (logDeriv2 D (u 1 / u 3))) := by
    rw [hBlock01]
    exact w.map_sub _ _
  have hz : w (logDeriv2 D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)))
      (w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3))) := by
    rw [hBlock23Eq, map_mul, hValThreeTwo, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * logDeriv2 D (u 0 / u 3)) (u 1 / u 3 * logDeriv2 D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := bound_of_contracting_coefficients h2 hα hβ ht hz
  have hEntry01 : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * logDeriv2 D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← hPowBound, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have hPP23Eq : pp D w u 2 3 = w (u 2 / u 3 * logDeriv2 D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← hPowBound, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hCrossEq2 : pp D w u 0 3 = w (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← hPowBound, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hThirteenTenths : pp D w u 1 3 = w (u 1 / u 3 * logDeriv2 D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← hPowBound, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at hEntry01
  rw [map_mul, map_pow, hValEq23_2, one_mul] at hPP23Eq
  rw [map_mul, map_pow] at hCrossEq2 hThirteenTenths
  have hM : 0 < max (w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7) := by
    rcases hu.exists_nondegenerate_index with ⟨j, k, hjk⟩
    by_contra hRankBound
    push Not at hRankBound
    have hg0 : logDeriv2 D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans hRankBound) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left haLower2)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : logDeriv2 D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans hRankBound) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left haLower2)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left hA7
    have hg2 : logDeriv2 D (u 2 / u 3) = 0 := by rw [hBlock23Eq, hg0, hg1]; ring
    have he : ∀ m, logDeriv2 D (u m) = logDeriv2 D (u 3) := by
      intro m
      fin_cases m
      · rw [coordinate_contraction_bound D ha0 haLower2, sub_eq_zero] at hg0; exact hg0
      · rw [coordinate_contraction_bound D hA7 haLower2, sub_eq_zero] at hg1; exact hg1
      · rw [coordinate_contraction_bound D haAux6 haLower2, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = logDeriv2 D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [coordinate_contraction_bound D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [hCrossEq2, hThirteenTenths] at hep
  rw [hEntry01, hPP23Eq]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def approximationTestSet {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ IsApproximateDerivation2 2 w δ ∧ QuadraticCorrectionBounds w δ q ∧ ActiveKeysBounded D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E → nu2 w (u ∘ σ) E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) ∧
  ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u ∧ w (lam D (reindex_eq_ordered_or_swapped w u)) = L ∧ L ≠ 0 ∧ secondaryOrder L = 0 ∧
  ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ < 1

theorem approximation_test_set_finite {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < n746359 w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : n746359 w u = w (u m) := hm
  have hNBound : n746359 w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < n746359 w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w hNBound fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases hMulLe : m = d
  · subst hMulLe
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m hMulLe
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem valuation_vector_contraction_bound {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (hWitness : v 0 ≠ 0) (h : pairMaxRatio w v < 1) :
    (w (v 0) < n746359 w v ∧ w (v 1) < n746359 w v) ∨ (w (v 2) < n746359 w v ∧ w (v 3) < n746359 w v) := by
  have hN : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 hWitness)
    (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 0)
  unfold pairMaxRatio at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem approximation_test_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (w : Valuation F Γ)
    (hT : ¬ LocalConfiguration D w v → pairMaxRatio w v < 1) :
    pairMaxRatio w v < 1 ∨ ∀ a, w (v a) = n746359 w v := by
  by_cases hn : LocalConfiguration D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have hEntry01 : w (v 0) = w (v 1) := by
      by_contra hNonzero
      rw [Valuation.map_add_of_distinct_val w hNonzero] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := hWitness.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have hTLe : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have hPP23Eq : w (v 2) = w (v 3) := by
      by_contra hNonzero
      rw [Valuation.map_add_of_distinct_val w hNonzero] at hTLe
      exact absurd hTLe (not_lt.2 (le_max_right _ _))
    have hN : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hWitness.ne 0))
      (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 0)
    by_cases hb : w (v 1) = n746359 w v ∧ w (v 3) = n746359 w v
    · right
      intro a
      fin_cases a
      · exact hEntry01.trans hb.1
      · exact hb.1
      · exact hPP23Eq.trans hb.2
      · exact hb.2
    · left
      unfold pairMaxRatio
      rw [div_lt_one₀ hN, hEntry01, hPP23Eq, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 3) h)
  · exact Or.inl (hT hn)

theorem approximation_test_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [estimates_imply_dimension_bound.local_max_estimate D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (logDeriv2 D (u a / u b))) (w (logDeriv2 D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (logDeriv2 D (u a / u b) + logDeriv2 D (u b / u c)) ≤ w (logDeriv2 D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (logDeriv2 D (u a / u b) + logDeriv2 D (u b / u c)) ≤ w (logDeriv2 D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem approximation_test_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u)
    (h1 : pp D w u 0 1 < ArithmeticCore.DiophantineExamples.f670928 D w u) (h2 : pp D w u 0 2 < ArithmeticCore.DiophantineExamples.f670928 D w u)
    (h3 : pp D w u 0 3 < ArithmeticCore.DiophantineExamples.f670928 D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < ArithmeticCore.DiophantineExamples.f670928 D w u := by
    have hZeroAux : pp D w u 0 0 < ArithmeticCore.DiophantineExamples.f670928 D w u := by
      rw [estimates_imply_dimension_bound.swap_pairs_product_bound D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [hZeroAux, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < ArithmeticCore.DiophantineExamples.f670928 D w u := fun a b =>
    lt_of_le_of_lt (approximation_test_pair_bound D w hu hN a 0 b)
      (max_lt (by rw [estimates_imply_dimension_bound.coordinate_ratio_bound D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < ArithmeticCore.DiophantineExamples.f670928 D w u := lt_of_le_of_lt bot_le h1
  have hs : ArithmeticCore.DiophantineExamples.f670928 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem approximation_test_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.f670928 D w u)
    (hj : ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing j u) < ArithmeticCore.DiophantineExamples.f670928 D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < ArithmeticCore.DiophantineExamples.f670928 D w u → pp D w u b c < ArithmeticCore.DiophantineExamples.f670928 D w u →
      pp D w u a c < ArithmeticCore.DiophantineExamples.f670928 D w u := fun a b c h h' =>
    lt_of_le_of_lt (approximation_test_pair_bound D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < ArithmeticCore.DiophantineExamples.f670928 D w u → pp D w u b a < ArithmeticCore.DiophantineExamples.f670928 D w u :=
    fun a b h => by rw [estimates_imply_dimension_bound.coordinate_ratio_bound D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [ArithmeticCore.DiophantineExamples.o153732, permutePairing, estimates_imply_dimension_bound.coordinate_max_bound, swap_apply_def] at hi hj hij
  · exact approximation_test_product_bound D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact approximation_test_product_bound D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact approximation_test_product_bound D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact approximation_test_product_bound D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact approximation_test_product_bound D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact approximation_test_product_bound D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem approximation_test_set_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : pairMaxRatio w (permutePairing i u) < 1) (hj : pairMaxRatio w (permutePairing j u) < 1) : False := by
  have hi' := valuation_vector_contraction_bound w ((estimates_imply_dimension_bound.local_height_estimate2 hu (swap 1 i.succ)).ne 0) hi
  have hj' := valuation_vector_contraction_bound w ((estimates_imply_dimension_bound.local_height_estimate2 hu (swap 1 j.succ)).ne 0) hj
  have key := approximation_test_set_finite hu w
  rw [estimates_imply_dimension_bound.valuation_coordinate_max] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem approximable_family_of_test_set : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → ActiveKeysBounded D w δ q u → ∀ i j : Fin 3,
    ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.f670928 D w u →
    ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing j u) < ArithmeticCore.DiophantineExamples.f670928 D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing k u) < ArithmeticCore.DiophantineExamples.f670928 D w u →
      pairMaxRatio w (permutePairing k u) < 1 ∨ ∀ a, w (u a) = n746359 w u := by
    intro k hk
    have hs : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (permutePairing k u) := estimates_imply_dimension_bound.local_height_estimate2 hu (swap 1 k.succ)
    have hep : ArithmeticCore.DiophantineExamples.f670928 D w (permutePairing k u) = ArithmeticCore.DiophantineExamples.f670928 D w u :=
      estimates_imply_dimension_bound.coordinate_scale_bound D w u _
    have ht := hG.1.2.2.2.2.2 K F D (permutePairing k u) hs w δ q h2 hA hF
      (estimates_imply_dimension_bound.coordinate_pair_bound hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases approximation_test_coordinate_bound hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show n746359 w (permutePairing k u) = n746359 w u from estimates_imply_dimension_bound.valuation_coordinate_max w u _] at e
      simpa only [permutePairing, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | hRewrite12
  · rcases key j hj with hsj | hIndexBound17
    · exact approximation_test_set_estimate hu w hij hsi hsj
    · exact approximation_test_height_bound D w hu.ne hIndexBound17 hij hi hj
  · exact approximation_test_height_bound D w hu.ne hRewrite12 hij hi hj

theorem fine_coordinates_zero2 {F : Type} (u : Fin 4 → F) : permutePairing 0 u = u := by
  funext i
  simp [permutePairing]

theorem fine_coordinates_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u b.1 b.2) :
    ArithmeticCore.DiophantineExamples.pp D (S.w d) u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, ArithmeticCore.DiophantineExamples.pp D v u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold ArithmeticCore.DiophantineExamples.pp
    have h0 : 0 < n746359 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact estimates_imply_dimension_bound.valuation_comparison_estimate S d h

theorem fine_coordinates_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : ArithmeticCore.DiophantineExamples.o153732 D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.f670928 D S.projectedUnitValuation u) :
    ArithmeticCore.DiophantineExamples.o153732 D (S.w d) (u ∘ σ) < ArithmeticCore.DiophantineExamples.f670928 D (S.w d) u := by
  unfold ArithmeticCore.DiophantineExamples.o153732 ArithmeticCore.DiophantineExamples.f670928 at h ⊢
  rw [estimates_imply_approximation_bound.permuted_height_bound, estimates_imply_approximation_bound.permuted_height_bound] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (fine_coordinates_bound S d hu (σ 0, σ 1) c hc.1)
    (fine_coordinates_bound S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem fine_coordinates_approximation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : pairMaxRatio w u ≤ w 2) :
    ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u := by
  have h0 : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold pairMaxRatio at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact contracting_pair_estimate hu w h2 h
  · have hA : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (swapPairs3 u) := by
      rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2]
      exact estimates_imply_dimension_bound.coordinate_product_bound hu _
    have hm : max (w (swapPairs3 u 0)) (w (swapPairs3 u 1)) ≤ w 2 * n746359 w (swapPairs3 u) := by
      rw [estimates_imply_dimension_bound.valuation_vector_product_bound]
      exact h
    have := contracting_pair_estimate hA w h2 hm
    rwa [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2,
      estimates_imply_dimension_bound.coordinate_scale_bound] at this

theorem fine_coordinates_of_estimates (hG : degreeBounded) (hQ : EmptyIndexAndAuxiliaryBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hApprox : AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d0) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d0) u) :
    ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u := by
  obtain ⟨q0, hqPos2⟩ := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hApprox B hB C y).1
  have hLow4 := ((estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hApprox B hB C y).2 q0 hqPos2).1
  obtain ⟨t, ht, -⟩ := C.localSpec y
  have hFlat3 : Flat u (C.S y) := ((hQ K F D u hu hApprox B hB C).1.2 y).1
  have hz : HasSubmaximalPairing D (C.S y).projectedUnitValuation u := by
    by_contra hn
    have imported_bound_spec : ∀ d, ¬ HasSubmaximalPairing D ((C.S y).w d) u := by
      by_cases hO : AllPairSumsBelowMax (C.S y).projectedUnitValuation u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hqPos2 (C.frob y) hLow4 hn
          hO).2 hFlat3
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hqPos2 (C.frob y) hLow4 hn
          hO).2 hFlat3).1
    exact imported_bound_spec d0 ⟨0, by rw [fine_coordinates_zero2]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have hjBound2 := fine_coordinates_height_bound (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have hOff2 := estimates_imply_dimension_bound.coordinate_difference_bound (C.S y) d0
  have hLocalEstimate16 := (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hu hApprox B hB C y d0).1
  have hj0 : j = 0 := approximable_family_of_test_set hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) hOff2
    ((C.S y).ap d0) (C.frob y d0) hLocalEstimate16 j 0 hjBound2 (by rw [fine_coordinates_zero2]; exact h0)
  subst hj0
  rw [fine_coordinates_zero2] at hj
  refine ⟨hj, fun d => ?_⟩
  have := fine_coordinates_height_bound (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem fine_coordinates_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) :
    ArithmeticCore.DiophantineExamples.o153732 D ((C.S y').w d') u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, hETBound⟩ := C.edge _ _ hE
  have hT : ValuationsAgreeOn ((C.S y).w d) ((C.S y').w d')
      (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) len := hETBound
  unfold ArithmeticCore.DiophantineExamples.o153732 ArithmeticCore.DiophantineExamples.f670928 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (estimates_imply_approximation_bound.pair_ratio_estimate hT hu (0, 1) c hc.1)
    (estimates_imply_approximation_bound.pair_ratio_estimate hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem estimates_imply_fine_coordinate_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have hStep17 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact fine_coordinates_of_estimates hG hQ hCompat6 hApprox hB C b e' (fine_coordinates_uniform_bound hCompat6.ne C hE (ha.2 e))
  have hCont5 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact hStep17 _ _ hbc ih
  have hInvSmul : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := fine_coordinates_of_estimates hG hQ hCompat6 hApprox hB C x d
    (fine_coordinates_approximation hCompat6 _ (estimates_imply_dimension_bound.coordinate_difference_bound (C.S x) d) hxd)
  have hPBound := hCont5 x C.root (hInvSmul x (C.conn x)) hPx
  exact hCont5 C.root y (C.conn y) hPBound

theorem seventh_power_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem seventh_power_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  have h1 : logDeriv2 D (g / h * h) = logDeriv2 D (g / h) + logDeriv2 D h :=
    seventh_power_coordinate_bound D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem seventh_power_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (logDeriv2 D (g / h)) = w (logDeriv2 D (h / g)) := by
  rw [seventh_power_pair_bound D hg hh, seventh_power_pair_bound D hh hg, ← Valuation.map_neg, neg_sub]

theorem seventh_power_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (logDeriv2 D (a / c)) ≤ max (w (logDeriv2 D (a / b))) (w (logDeriv2 D (b / c))) := by
  have e : logDeriv2 D (a / c) = logDeriv2 D (a / b) + logDeriv2 D (b / c) := by
    rw [seventh_power_pair_bound D ha hc, seventh_power_pair_bound D ha hb, seventh_power_pair_bound D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem le_of_mul_le_mul_left2 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem mul_lt_mul_left_of_ne_zero3 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (le_of_mul_le_mul_left2 hc e.le |>.antisymm (le_of_mul_le_mul_left2 hc e.ge))

theorem pow_succ_lt_pow_succ {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := mul_lt_mul_left_of_ne_zero3 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem le_of_pow_seven_le_pow_seven {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (pow_succ_lt_pow_succ hc 6) h

theorem seventh_power_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w u i j = ArithmeticCore.DiophantineExamples.pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  simp only [Valuation.map_mul, Valuation.map_pow, seventh_power_product_bound D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem seventh_power_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w u i i = 0 := by
  unfold ArithmeticCore.DiophantineExamples.pp logDeriv2
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem seventh_power_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    ArithmeticCore.DiophantineExamples.pp D w u i j ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [seventh_power_scale_bound D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [seventh_power_ratio_bound D w hu]; exact le_max_left _ _)
    | (rw [seventh_power_ratio_bound D w hu]; exact le_max_right _ _)

theorem seventh_power_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (logDeriv2 D (u i / u k)) ≤ w (logDeriv2 D (u i' / u k'))) :
    ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.pp D w u i' k' := by
  unfold ArithmeticCore.DiophantineExamples.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem seventh_power_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (logDeriv2 D (u i / u k)) ≤ w (logDeriv2 D (u i / u j))) :
    ArithmeticCore.DiophantineExamples.pp D w u i k * w (u j) ≤ n746359 w u * ArithmeticCore.DiophantineExamples.pp D w u i j := by
  unfold ArithmeticCore.DiophantineExamples.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (logDeriv2 D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (logDeriv2 D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ n746359 w u * (w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7) := by gcongr

theorem bound_of_mul_le_and_factor_bound {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (le_of_mul_le_mul_left2 hM key)

theorem factor_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k hK6 : Fin 4} {s : Γ}
    (hpi : ArithmeticCore.DiophantineExamples.pp D w u i i0 < s ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u)
    (hpk : ArithmeticCore.DiophantineExamples.pp D w u k hK6 < s ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u)
    (hia : w (u i) ≤ w (u i0)) (hKindsBound : w (u k) ≤ w (u hK6))
    (hsa : s * n746359 w u ≤ w (u i0)) (hsb : s * n746359 w u ≤ w (u hK6)) (hs1 : s ≤ 1) :
    ArithmeticCore.DiophantineExamples.pp D w u i k < ArithmeticCore.DiophantineExamples.f670928 D w u ∨
      ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.pp D w u i0 hK6 := by
  have t1 := seventh_power_height_bound D w (hu i) (hu i0) (hu k)
  have t2 := seventh_power_height_bound D w (hu i0) (hu hK6) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (bound_of_mul_le_and_factor_bound (seventh_power_approximation_bound D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (seventh_power_difference_bound D w u hia hKindsBound h2)
    · left
      rw [seventh_power_ratio_bound D w hu i k]
      have h3 : w (logDeriv2 D (u k / u i)) ≤ w (logDeriv2 D (u k / u hK6)) := by
        rw [seventh_power_product_bound D w (hu k) (hu i), seventh_power_product_bound D w (hu k) (hu hK6)]
        exact h2
      exact bound_of_mul_le_and_factor_bound (seventh_power_approximation_bound D w u h3) hpk hsb hs1
        ((Valuation.ne_zero_iff w).2 (hu hK6))

theorem factor_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j hInvJNonneg : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u hInvJNonneg)) (hc : w (u hInvJNonneg) ≠ 0) (hs : s * n746359 w u ≤ w (u hInvJNonneg)) (hs1 : s ≤ 1)
    (hlt : ArithmeticCore.DiophantineExamples.pp D w u hInvJNonneg j < s ^ 2 * (s * L ^ 7)) : w (logDeriv2 D (u hInvJNonneg / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : n746359 w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ hInvJNonneg)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (logDeriv2 D (u hInvJNonneg / u j)) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pp D w u hInvJNonneg j := by
    unfold ArithmeticCore.DiophantineExamples.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (logDeriv2 D (u hInvJNonneg / u j)) ^ 7 * n746359 w u ^ 2
        = (s * n746359 w u) * (s * n746359 w u) * w (logDeriv2 D (u hInvJNonneg / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u hInvJNonneg) * w (u hInvJNonneg) * w (logDeriv2 D (u hInvJNonneg / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (logDeriv2 D (u hInvJNonneg / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem product_pow_seven_div_max_sq (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem valuation_tuple_min_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ reindex_eq_ordered_or_swapped w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [reindex_eq_ordered_or_swapped, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [reindex_eq_ordered_or_swapped, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem valuation_tuple_seventh_power_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ hK6 : Fin 4, (hK6 = 2 ∨ hK6 = 3) ∧ reindex_eq_ordered_or_swapped w u 3 = u hK6 ∧ w (u 2) ≤ w (u hK6) ∧
      w (u 3) ≤ w (u hK6) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [reindex_eq_ordered_or_swapped, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [reindex_eq_ordered_or_swapped, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem approximable_family_of_power_bound : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → ActiveKeysBounded D w δ q u →
    ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u →
    w (lam D (reindex_eq_ordered_or_swapped w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (logDeriv2 D (u i / u k)) = w (lam D (reindex_eq_ordered_or_swapped w u))) ∧
    ArithmeticCore.DiophantineExamples.f670928 D w u = pairMaxRatio w u * w (lam D (reindex_eq_ordered_or_swapped w u)) ^ 7 ∧
    ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≤ pairMaxRatio w u ^ 28 * w (lam D (reindex_eq_ordered_or_swapped w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hAMem hFApplied hSetAux hnn
  obtain ⟨hT1, hUpperBound, hTCube⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hAMem hFApplied hSetAux hnn
  have hNonzero := hu.ne
  obtain ⟨i0, hiBound3, hs1, hNonneg, hA1⟩ := valuation_tuple_min_max_bound w u
  obtain ⟨hK6, hkReal, hAuxBound2, hTwoLe, hProbBound⟩ := valuation_tuple_seventh_power_bound w u
  have hLamBound : lam D (reindex_eq_ordered_or_swapped w u) = logDeriv2 D (u i0 / u hK6) := by
    show logDeriv2 D (reindex_eq_ordered_or_swapped w u 1 / reindex_eq_ordered_or_swapped w u 3) = _
    rw [hs1, hAuxBound2]
  rw [hLamBound]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero i0)
  have hNonneg6 : w (u hK6) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero hK6)
  have hMaxE : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le hNonneg hA1) (by rcases hiBound3 with h | h <;> rw [h] <;> simp)
  have hMax23Eq : max (w (u 2)) (w (u 3)) = w (u hK6) :=
    le_antisymm (max_le hTwoLe hProbBound) (by rcases hkReal with h | h <;> rw [h] <;> simp)
  have hM : n746359 w u = max (w (u i0)) (w (u hK6)) := by
    rw [← hMaxE, ← hMax23Eq]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ n746359 w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have hMNe3 : n746359 w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hFourK : pairMaxRatio w u = min (w (u i0)) (w (u hK6)) / n746359 w u := by
    unfold pairMaxRatio; rw [hMaxE, hMax23Eq]
  have hMinNe2 : min (w (u i0)) (w (u hK6)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u hK6)) with h | h <;> rw [h] <;> assumption
  have hsa : pairMaxRatio w u * n746359 w u ≤ w (u i0) := by
    rw [hFourK, div_mul_cancel₀ _ hMNe3]; exact min_le_left _ _
  have hsb : pairMaxRatio w u * n746359 w u ≤ w (u hK6) := by
    rw [hFourK, div_mul_cancel₀ _ hMNe3]; exact min_le_right _ _
  have hsAux7 : pairMaxRatio w u ≤ 1 := by
    rw [hFourK, div_le_iff₀ (zero_lt_iff.2 hMNe3), one_mul, hM]; exact min_le_max
  have hsne : pairMaxRatio w u ≠ 0 := by rw [hFourK]; exact div_ne_zero hMinNe2 hMNe3
  have hSameValPair : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u hK6) →
      ArithmeticCore.DiophantineExamples.pp D w u i k = pairMaxRatio w u * w (logDeriv2 D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold ArithmeticCore.DiophantineExamples.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [hFourK, hM]
    exact product_pow_seven_div_max_sq _ _ _
  have hPivotNeZero : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have hkCast : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u hK6) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have hUpper2 : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      ArithmeticCore.DiophantineExamples.pp D w u i k < ArithmeticCore.DiophantineExamples.f670928 D w u ∨
        ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.pp D w u i0 hK6 := fun i k hi hk =>
    factor_coordinate_estimate D w hNonzero
      (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inl ⟨hi, hiBound3⟩)) hT1)
      (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inr ⟨hk, hkReal⟩)) hT1)
      (hPivotNeZero i hi) (hkCast k hk) hsa hsb hsAux7
  have hNondeg : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have imported_bound_spec : ∀ c : Fin 4 × Fin 4, ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2 < ArithmeticCore.DiophantineExamples.f670928 D w u ∨
      ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2 ≤ ArithmeticCore.DiophantineExamples.pp D w u i0 hK6 := by
    rintro ⟨i, k⟩
    rcases hNondeg i with hi | hi <;> rcases hNondeg k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inl ⟨hi, hk⟩)) hnn)
    · exact hUpper2 i k hi hk
    · rw [seventh_power_ratio_bound D w hNonzero]; exact hUpper2 k i hk hi
    · exact Or.inl (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : ArithmeticCore.DiophantineExamples.f670928 D w u = ArithmeticCore.DiophantineExamples.pp D w u i0 hK6 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      have hc' : ArithmeticCore.DiophantineExamples.f670928 D w u = ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2 := hc
      rcases imported_bound_spec c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, hK6))
  have hScaleEstimate13 : ArithmeticCore.DiophantineExamples.f670928 D w u = pairMaxRatio w u * w (logDeriv2 D (u i0 / u hK6)) ^ 7 := by
    rw [hep]; exact hSameValPair i0 hK6 rfl rfl
  have hL : w (logDeriv2 D (u i0 / u hK6)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at hScaleEstimate13
    rw [hScaleEstimate13] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, hScaleEstimate13, ?_⟩
  · intro i k hi hk h0 h1 h2' hTLe
    have hia : w (u i) = w (u i0) :=
      le_antisymm (hPivotNeZero i hi) (by rcases hiBound3 with h | h <;> rw [h] <;> assumption)
    have hKindsBound : w (u k) = w (u hK6) :=
      le_antisymm (hkCast k hk) (by rcases hkReal with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply le_of_pow_seven_le_pow_seven
      apply le_of_mul_le_mul_left2 hsne
      rw [← hSameValPair i k hia hKindsBound, ← hScaleEstimate13]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (logDeriv2 D (u i0 / u i)) < w (logDeriv2 D (u i0 / u hK6)) := by
        apply factor_height_estimate D w u hia ha0 hsa hsAux7
        rw [← hScaleEstimate13]
        exact lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inl ⟨hiBound3, hi⟩)) hT1
      have hy : w (logDeriv2 D (u hK6 / u k)) < w (logDeriv2 D (u i0 / u hK6)) := by
        apply factor_height_estimate D w u hKindsBound hNonneg6 hsb hsAux7
        rw [← hScaleEstimate13]
        exact lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inr ⟨hkReal, hk⟩)) hT1
      have t1 := seventh_power_height_bound D w (hNonzero i0) (hNonzero i) (hNonzero hK6)
      have t2 := seventh_power_height_bound D w (hNonzero i) (hNonzero k) (hNonzero hK6)
      rw [seventh_power_product_bound D w (hNonzero k) (hNonzero hK6)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≤ (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 14 := by
      by_cases hN : ArithmeticCore.DiophantineExamples.LocalConfiguration D w u
      · obtain ⟨hR, hjs, -, -⟩ := hTCube hN
        rw [hR]
        calc (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 8
            ≤ (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 6 * (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 8 := by
              gcongr
          _ = (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 14 := by rw [← pow_add]
      · exact ((hUpperBound hN).2).le
    rw [hScaleEstimate13] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem min_max_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (hsb : s ≤ w b / N)
    (h : w (a * b * logDeriv2 D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (logDeriv2 D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * logDeriv2 D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (logDeriv2 D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' hsb 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (logDeriv2 D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem min_max_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.projectedUnitValuation a = S.projectedUnitValuation b → S.projectedUnitValuation (logDeriv2 D (a / b)) < X) :
    S.projectedUnitValuation (logDeriv2 D ((if S.projectedUnitValuation b < S.projectedUnitValuation a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have hGrowthLe3 : ∀ g : F, g ≠ 0 → S.projectedUnitValuation (logDeriv2 D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [logDeriv2, h0]
  by_cases h1 : S.projectedUnitValuation b < S.projectedUnitValuation a
  · rw [if_pos h1, if_pos (estimates_imply_dimension_bound.strict_dim_coordinate_estimate S d h1)]
    exact hGrowthLe3 a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.projectedUnitValuation a = S.projectedUnitValuation b :=
        le_antisymm (not_lt.1 h1) (coordinate_order_bound S d h2.le)
      have e : logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
        rw [estimates_imply_dimension_bound.swapped_pair_estimate hb ha, estimates_imply_dimension_bound.swapped_pair_estimate ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact hGrowthLe3 b hb


theorem valuation_tuple_approximation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    pairMaxRatio w u ≤ 1 ∧ pairMaxRatio w u ≤ max (w (u 0)) (w (u 1)) / n746359 w u ∧
      pairMaxRatio w u ≤ max (w (u 2)) (w (u 3)) / n746359 w u := by
  have hN : n746359 w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ n746359 w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : pairMaxRatio w u ≤ max (w (u 0)) (w (u 1)) / n746359 w u :=
    estimates_imply_dimension_bound.div_le_div_right3 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, estimates_imply_dimension_bound.div_le_div_right3 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / n746359 w u ≤ n746359 w u / n746359 w u := by
        apply estimates_imply_dimension_bound.div_le_div_right3
        rw [estimates_imply_dimension_bound.valuation_element_order_bound]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem valuation_agreement_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (hL : S.projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) ≠ 0)
    (hPair2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) → S.projectedUnitValuation (logDeriv2 D (u 0 / u 1)) < S.projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)))
    (h23 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) → S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) < S.projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u))) :
    S.w d (lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) = S.w d (lam D (reindex_eq_ordered_or_swapped (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := estimates_imply_dimension_bound.valuation_tuple_order_bound S.projectedUnitValuation u
  obtain ⟨-, valuation_second_log_deriv_diff_eq_one, -, first_index_card_le_two_pow_T⟩ := estimates_imply_dimension_bound.valuation_tuple_order_bound (S.w d) u
  have s1 := min_max_height_estimate S d (hNonzero 0) (hNonzero 1) hL hPair2
  have hSumEstimate3 := min_max_height_estimate S d (hNonzero 2) (hNonzero 3) hL h23
  rw [← a1, ← valuation_second_log_deriv_diff_eq_one] at s1
  rw [← a3, ← first_index_card_le_two_pow_T] at hSumEstimate3
  have nz := estimates_imply_dimension_bound.valuation_swap_pairs_power S.projectedUnitValuation u hNonzero
  have hEvalNeZero5 := estimates_imply_dimension_bound.valuation_swap_pairs_power (S.w d) u hNonzero
  have key : lam D (reindex_eq_ordered_or_swapped (S.w d) u) = lam D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u) -
      (logDeriv2 D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 1 / reindex_eq_ordered_or_swapped (S.w d) u 1) - logDeriv2 D (reindex_eq_ordered_or_swapped S.projectedUnitValuation u 3 / reindex_eq_ordered_or_swapped (S.w d) u 3)) := by
    simp only [lam]
    rw [estimates_imply_dimension_bound.swapped_pair_estimate (hEvalNeZero5 1) (hEvalNeZero5 3),
      estimates_imply_dimension_bound.swapped_pair_estimate (nz 1) (nz 3),
      estimates_imply_dimension_bound.swapped_pair_estimate (nz 1) (hEvalNeZero5 1),
      estimates_imply_dimension_bound.swapped_pair_estimate (nz 3) (hEvalNeZero5 3)]
    ring
  have hE := estimates_imply_dimension_bound.strict_dim_coordinate_estimate S d (Valuation.map_sub_lt _ s1 hSumEstimate3)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem valuations_agree_on_expression {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem estimates_imply_agreement_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ extendedComparisonSet D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (reindex_eq_ordered_or_swapped (C.S y').projectedUnitValuation u)) := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hz
  have hNonzero := hCompat6.ne
  have hGlobalEstimate2 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) =
      (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, hqPos2⟩, hLow4⟩ := estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hCompat6 hApprox B hB C y
    have hSetAux := (hLow4 q0 hqPos2).1
    have hOff2 : (C.S y).projectedUnitValuation 2 < 1 := estimates_imply_dimension_bound.coordinate_order_zero (C.S y)
    have hnn := (hz y).1
    have hT := (hGlobalEstimate2 K F D u hCompat6 (C.S y).projectedUnitValuation (C.S y).δ0 q0 hOff2 (C.S y).alpha_grade_zero_projection hqPos2 hSetAux hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      approximable_family_of_power_bound hG K F D u hCompat6 (C.S y).projectedUnitValuation (C.S y).δ0 q0 hOff2 (C.S y).alpha_grade_zero_projection hqPos2 hSetAux hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, hsb⟩ := valuation_tuple_approximation_bound (C.S y).projectedUnitValuation u (hNonzero 0)
    apply valuation_agreement_estimate (C.S y) d u hNonzero hL
    · intro ht
      refine min_max_coordinate_estimate D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine min_max_coordinate_estimate D _ ht hs1 (hsb.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have OperatorModel : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (logDeriv2 D (u i / u k)) = (C.S y).w d (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) ∧
        (C.S y).w d (logDeriv2 D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have hOff2 : (C.S y).w d 2 < 1 := by
      rw [estimates_imply_dimension_bound.coordinate_strict_dim_bound]
      exact estimates_imply_dimension_bound.coordinate_order_zero _
    obtain ⟨hL, hom, -, -⟩ := approximable_family_of_power_bound hG K F D u hCompat6 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hOff2 ((C.S y).ap d) (C.frob y d)
      (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hCompat6 hApprox B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, hEdgeAux, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ extendedComparisonSet D ((C.S y).δ d) (C.q y d) u := fun i j =>
    coordinate_list_bound (list_expression_add_bound (coordinate_expression_bound (height_expression_bound D _ u j j j).2.1)
      (coordinate_expression_bound (height_expression_bound D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (hNonzero j) (hNonzero i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    valuations_agree_on_expression (fun g hg => (hE g hg).2.2) (hNonzero i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ extendedComparisonSet D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (reindex_eq_ordered_or_swapped (C.S y').projectedUnitValuation u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := OperatorModel y d i k hi hk h0 h1 h2 h3
    refine ⟨logDeriv2 D (u i / u k), coordinate_list_bound
      (coordinate_expression_bound (height_expression_bound D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (OperatorModel y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with hPair2 | hPair2 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) hPair2 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) hPair2 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl hPair2 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl hPair2 le_rfl h23

def BoundedExpression {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem bounded_expression_eval {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : BoundedExpression N L g) : g ∈ boundedLaurentProducts N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem bounded_expression_mono {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : BoundedExpression a L g) : BoundedExpression b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem bounded_expression_of_mem {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    BoundedExpression 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem bounded_expression_mul {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : BoundedExpression a L g) (hh : BoundedExpression b L h) : BoundedExpression (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem bounded_expression_inv {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : BoundedExpression a L g) : BoundedExpression a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem bounded_expression_add {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : BoundedExpression a L g) (hh : BoundedExpression b L h) : BoundedExpression (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact bounded_expression_mul hg (bounded_expression_inv hh)

theorem bounded_expression_neg {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : BoundedExpression a L g) (n : ℕ) : BoundedExpression (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact bounded_expression_mul ih hg

theorem bounded_coordinate_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  simp only [ArithmeticCore.DiophantineExamples.comparisonList, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem bounded_pair_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : logDeriv2 D (u i / u j) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  simp only [ArithmeticCore.DiophantineExamples.comparisonList, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem bounded_height_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : scaledPairSumHalfSymbol D δ u ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  simp only [ArithmeticCore.DiophantineExamples.comparisonList, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem valuation_order_one11 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, estimates_imply_dimension_bound.valuation_order_coe7]
  simp

theorem order_nonneg_of_dim_zero_of_le_one {x : Γ} (hx : size2 x = 0) (h : x ≤ 1) : 0 ≤ secondaryOrder x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [secondaryOrder]
  unfold size2 at hx
  unfold secondaryOrder
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem valuation_order_mul10 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b :=
  (estimates_imply_dimension_bound.dim_mul7 ha hb).2

theorem valuation_order_inv9 {a : Γ} (ha : a ≠ 0) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  have h := valuation_order_mul10 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuation_order_one11] at h
  linarith

theorem valuation_order_div8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a / b) = secondaryOrder a - secondaryOrder b := by
  rw [div_eq_mul_inv, valuation_order_mul10 ha (inv_ne_zero hb), valuation_order_inv9 hb]
  ring

theorem valuation_order_pow7 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => rw [pow_zero, valuation_order_one11]; simp
  | succ n ih =>
    rw [pow_succ, valuation_order_mul10 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem coordinate_valuation_order_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B) (S : DirectionalValuationSystem 2 K F D)
    (quadratic_limit_of_bounded_defect : F → F) (d : S.Dir) (h : HasStableBoundarySubalgebra S quadratic_limit_of_bounded_defect B d) (w' : Valuation F Γ) :
    0 ≤ secondaryOrder (S.w d (lam D (reindex_eq_ordered_or_swapped w' u))) := by
  obtain ⟨R, hR, hWeighted2⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, reindex_eq_ordered_or_swapped w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, reindex_eq_ordered_or_swapped w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (reindex_eq_ordered_or_swapped w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (reindex_eq_ordered_or_swapped w' u) = D (reindex_eq_ordered_or_swapped w' u 1 / reindex_eq_ordered_or_swapped w' u 3) / (reindex_eq_ordered_or_swapped w' u 1 / reindex_eq_ordered_or_swapped w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have hReal : lam D (reindex_eq_ordered_or_swapped w' u) ∈ R := by rw [hl]; exact R.mul_mem (hWeighted2 _ hU).1 hU'
  exact (hWeighted2 _ hReal).2.2.2

theorem order_bound_of_global_estimate (hG : degreeBounded) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hCompat6 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hApprox : AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hLow4 : ActiveKeysBounded D w δ q u)
    (hnn : ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u) (hFlat3 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) = 0)
    (v : Valuation F Γ) (hWitness : IsGeometricValuation K v) (ht : ∃ t, secondaryOrder (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (hT : ∀ g ∈ extendedComparisonSet D δ q u, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ secondaryOrder (w (lam D (reindex_eq_ordered_or_swapped w u))) := by
  have hNonzero := hCompat6.ne
  have hQ : ∀ {N : ℕ} {g : F}, BoundedExpression N (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ extendedComparisonSet D δ q u := fun h hN => bounded_expression_eval (bounded_expression_mono hN h)
  have hMemAux3 : ∀ i, BoundedExpression 1 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) (u i) :=
    fun i => bounded_expression_of_mem (List.mem_append_left _ (bounded_coordinate_expression D δ u i)) (hNonzero i)
  have hRatiosMem2 : ∀ i j, u i / u j ∈ extendedComparisonSet D δ q u := fun i j =>
    hQ (bounded_expression_add (hMemAux3 i) (hMemAux3 j)) (by norm_num)
  have hWNeZero5 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have evalCoeffs_ne_zero : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, reindex_eq_ordered_or_swapped w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, reindex_eq_ordered_or_swapped w u 3 = u i := ⟨_, rfl⟩
  have hLamBound : lam D (reindex_eq_ordered_or_swapped w u) = logDeriv2 D (u a / u b) := by
    rw [show lam D (reindex_eq_ordered_or_swapped w u) = logDeriv2 D (reindex_eq_ordered_or_swapped w u 1 / reindex_eq_ordered_or_swapped w u 3) from rfl, ha, hb]
  obtain ⟨hValueAux6, -, hep, -⟩ := approximable_family_of_power_bound hG K F D u hCompat6 w δ q h2 hap hfr hLow4 hnn
  rw [hLamBound] at hValueAux6 hep ⊢
  have hRadiusNonneg : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0 := (hG.1.2.1 K F D u hCompat6 w δ q h2 hap hfr).1
  have hGlobalEstimate2 := hG.1.2.2.2.2.2 K F D u hCompat6 w δ q h2 hap hfr hLow4 hnn
  have hnA : n746359 w u = max (w (u a)) (w (u b)) := by
    rw [estimates_imply_dimension_bound.valuation_element_order_bound, ← estimates_imply_dimension_bound.valuation_swap_pairs_left w u,
      ← estimates_imply_dimension_bound.valuation_swap_pairs_right w u, ha, hb]
  have hFourK : pairMaxRatio w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold pairMaxRatio
    rw [hnA, ← estimates_imply_dimension_bound.valuation_swap_pairs_left w u, ← estimates_imply_dimension_bound.valuation_swap_pairs_right w u,
      ha, hb]
  obtain ⟨k, l, hCeil, hRatioEq10, hKlOrder⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      pairMaxRatio w u = w (u k / u l) ∧ n746359 w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [hFourK, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [hFourK, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have hValMax : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hNonzero l)), ← hKlOrder]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (hRatiosMem2 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (hNonzero l))] at hv1
  have hMinEq : n746359 v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => hValMax i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have hRatioOrderEq : secondaryOrder (pairMaxRatio w u) = secondaryOrder (v (u k)) - secondaryOrder (v (u l)) := by
    rw [hRatioEq10, (hT _ (hRatiosMem2 k l)).1, map_div₀, valuation_order_div8 (evalCoeffs_ne_zero (hNonzero k)) (evalCoeffs_ne_zero (hNonzero l))]
  have hValEq : secondaryOrder (pairMaxRatio w u) = 0 ∨ 7 ≤ secondaryOrder (pairMaxRatio w u) := by
    have h := hApprox v hWitness (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [hRatioOrderEq, ← hMinEq]
    exact h
  have hU3 : u a / u b ≠ 0 := div_ne_zero (hNonzero a) (hNonzero b)
  have eq_zero_of_vanishing : logDeriv2 D (u a / u b) ≠ 0 := fun h => hValueAux6 (by rw [h, map_zero])
  have hUProp : D (u a / u b) ≠ 0 := fun h => eq_zero_of_vanishing (by simp [logDeriv2, h])
  have hBlockMem : logDeriv2 D (u a / u b) ∈ extendedComparisonSet D δ q u :=
    hQ (bounded_expression_of_mem (List.mem_append_left _ (bounded_pair_expression D δ u a b)) eq_zero_of_vanishing)
      (by norm_num)
  have hEvalEq42 : secondaryOrder (w (logDeriv2 D (u a / u b))) = secondaryOrder (v (D (u a / u b))) - secondaryOrder (v (u a / u b)) := by
    rw [(hT _ hBlockMem).1, show logDeriv2 D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      valuation_order_div8 (evalCoeffs_ne_zero hUProp) (evalCoeffs_ne_zero hU3)]
  have hvU : secondaryOrder (v (u a / u b)) = secondaryOrder (v (u a)) - secondaryOrder (v (u b)) := by
    rw [map_div₀, valuation_order_div8 (evalCoeffs_ne_zero (hNonzero a)) (evalCoeffs_ne_zero (hNonzero b))]
  have hDegScaleNe : pairMaxRatio w u ≠ 0 := by rw [hRatioEq10]; exact hWNeZero5 (div_ne_zero (hNonzero k) (hNonzero l))
  have hBlockValNe : w (logDeriv2 D (u a / u b)) ≠ 0 := hValueAux6
  set P := pairMaxRatio w u * (pairMaxRatio w u * w (logDeriv2 D (u a / u b)) ^ 7) with hP
  have hDegMaxNe : pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero hDegScaleNe (mul_ne_zero hDegScaleNe (pow_ne_zero _ hBlockValNe))
  have continuous_point : secondaryOrder P = 2 * secondaryOrder (pairMaxRatio w u) + 7 * secondaryOrder (w (logDeriv2 D (u a / u b))) := by
    rw [hP, valuation_order_mul10 hDegScaleNe (mul_ne_zero hDegScaleNe (pow_ne_zero _ hBlockValNe)),
      valuation_order_mul10 hDegScaleNe (pow_ne_zero _ hBlockValNe), valuation_order_pow7 hBlockValNe]
    push_cast
    ring
  have hAux : secondaryOrder P ≤ 0 := by
    by_cases hN : LocalConfiguration D w u
    · obtain ⟨hR, hjs, -, -⟩ := hGlobalEstimate2.2.2 hN
      rw [hDegMaxNe] at hR hjs
      have hLeftEq3 : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u =
          w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3) := by
        unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
        rw [if_pos hN, hKlOrder, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [hLeftEq3] at hR hjs
      have hNBound : w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply hRadiusNonneg
        rw [hR, h0]
        simp
      have hJNonneg : scaledPairSumHalfSymbol D δ u ≠ 0 := by
        intro h0
        apply hNBound
        simp [h0]
      have frobTwist : BoundedExpression 14 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ))
          ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact bounded_expression_mul (bounded_expression_mul (bounded_expression_mul (bounded_expression_mul
          (bounded_expression_mul (hMemAux3 0) (hMemAux3 1)) (hMemAux3 2)) (hMemAux3 3))
          (bounded_expression_neg (bounded_expression_of_mem (List.mem_append_left _ (bounded_height_expression D δ u))
            hJNonneg) 7)) (bounded_expression_neg (hMemAux3 l) 3)
      have matrixBlock_conj : BoundedExpression 11 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ))
          (u k / u l * (u k / u l * logDeriv2 D (u a / u b) ^ 7)) :=
        bounded_expression_mul (bounded_expression_add (hMemAux3 k) (hMemAux3 l)) (bounded_expression_mul
          (bounded_expression_add (hMemAux3 k) (hMemAux3 l)) (bounded_expression_neg (bounded_expression_of_mem
            (List.mem_append_left _ (bounded_pair_expression D δ u a b)) eq_zero_of_vanishing) 7))
      have hwP : w (u k / u l * (u k / u l * logDeriv2 D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← hRatioEq10]
      have gg := hQ (bounded_expression_add frobTwist matrixBlock_conj) (by norm_num)
      have hlt : w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * logDeriv2 D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have hControl4 := order_nonneg_of_dim_zero_of_le_one (hWitness.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, valuation_order_div8 hNBound hP0] at hControl4
      have hRadiusPrime : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) =
          6 * secondaryOrder P + 8 * secondaryOrder (w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, valuation_order_mul10 (pow_ne_zero _ hP0) (pow_ne_zero _ hNBound),
          valuation_order_pow7 hP0, valuation_order_pow7 hNBound]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := hGlobalEstimate2.2.1 hN
      rw [hDegMaxNe] at hR
      rw [hR, valuation_order_pow7 hP0] at hFlat3
      omega
  have hOrderAux8 := (hD _ hUProp).2
  have hRatioOrderZero2 : secondaryOrder (pairMaxRatio w u) = 0 := by omega
  have hab : secondaryOrder (v (u a)) = secondaryOrder (v (u b)) := by
    rcases hCeil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ hUProp).1 (by omega)
  omega

theorem estimates_imply_order_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u))) := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, hWitness, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact coordinate_valuation_order_bound hB (C.S y) (C.q y d) d hf (C.S y).projectedUnitValuation
  · rw [(estimates_imply_agreement_bound hG hQ K F D u hCompat6 hApprox B hB C hz).1 y d]
    have hFlat3 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u hCompat6 hApprox B hB C).1.2 y).1 d
    have hOff2 : (C.S y).w d 2 < 1 := by
      rw [estimates_imply_dimension_bound.coordinate_max_order_zero]
      exact estimates_imply_dimension_bound.coordinate_order_zero (C.S y)
    exact order_bound_of_global_estimate hG hCompat6 hApprox hOff2 ((C.S y).ap d) (C.frob y d)
      (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hCompat6 hApprox B hB C y d).1 ((hz y).2 d) hFlat3
      v hWitness ht hD hT

theorem finite_support_integer_sum_bound {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem coordinate_order_support_finite {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (g : C.V → F)
    (hHouse : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ size2 ((C.S y').projectedUnitValuation (g y')) =
      size2 ((C.S y).projectedUnitValuation (g y)) - len * (secondaryOrder ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := hHouse y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have hLogTwo3 := (hl h hT).2.1
  simp only at hLogTwo3
  rw [h1, h2, (C.S y').size, (C.S y).size] at hLogTwo3
  exact ⟨len, hlen, hLogTwo3⟩

theorem coordinate_order_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (g : C.V → F)
    (productConfig : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (g y)))
    (hHouse : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S y).projectedUnitValuation (g y))) (d : (C.S y).Dir) :
    0 ≤ secondaryOrder ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := coordinate_order_support_finite C g hHouse y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (secondaryOrder ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (secondaryOrder ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact productConfig y d he

theorem height_order_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (g : C.V → F)
    (productConfig : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (g y)))
    (hHouse : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S y).projectedUnitValuation (g y))) :
    (∀ d, secondaryOrder ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      size2 ((C.S y').projectedUnitValuation (g y')) = size2 ((C.S y).projectedUnitValuation (g y)) := by
  have h0 : ∀ d, secondaryOrder ((C.S y).w d (g y)) = 0 := fun d =>
    finite_support_integer_sum_bound (fun d => secondaryOrder ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (coordinate_order_sum_bound C g productConfig hHouse y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := coordinate_order_support_finite C g hHouse y d y' d' he
  rw [hl, h0 d]
  simp

theorem product_order_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (productConfig : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (g y)))
    (hHouse : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, size2 ((C.S y).projectedUnitValuation (g y)) = size2 ((C.S C.root).projectedUnitValuation (g C.root)) ∧
      ∀ d, secondaryOrder ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨meanVector, hMean⟩ := Finite.exists_max (fun z => size2 ((C.S z).projectedUnitValuation (g z)))
  have hStep17 : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (size2 ((C.S a).projectedUnitValuation (g a)) = size2 ((C.S meanVector).projectedUnitValuation (g meanVector)) ↔
        size2 ((C.S b).projectedUnitValuation (g b)) = size2 ((C.S meanVector).projectedUnitValuation (g meanVector))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S a).projectedUnitValuation (g a)) := fun z => ha ▸ hMean z
      rw [(height_order_sum_bound C g productConfig hHouse a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S b).projectedUnitValuation (g b)) := fun z => hb ▸ hMean z
      rw [(height_order_sum_bound C g productConfig hHouse b hmax).2 d' a d (C.symm _ _ he), hb]
  have hRoot5 : ∀ x, (size2 ((C.S C.root).projectedUnitValuation (g C.root)) = size2 ((C.S meanVector).projectedUnitValuation (g meanVector)) ↔
      size2 ((C.S x).projectedUnitValuation (g x)) = size2 ((C.S meanVector).projectedUnitValuation (g meanVector))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (hStep17 _ _ hbc)
  have hr := (hRoot5 meanVector).mpr rfl
  intro y
  have hy := (hRoot5 y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S y).projectedUnitValuation (g y)) := fun z => hy ▸ hMean z
  exact (height_order_sum_bound C g productConfig hHouse y hmax).1

theorem dim_div8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [size2]
  rfl

theorem valuation_order_quotient {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem dim_pow10 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [size2]; rfl
  | succ n ih =>
    rw [pow_succ, dim_div8 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_order_nat_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [secondaryOrder]; rfl
  | succ n ih =>
    rw [pow_succ, valuation_order_quotient (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem compare_powers_of_zero_order {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (hXZero : secondaryOrder X = 0)
    (hLBound : secondaryOrder L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → secondaryOrder M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((size2 X - 98 * size2 L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with hThetaEq3
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have hScaleBound6 : size2 Θ = (size2 X - 98 * size2 L) / 28 := by simp [hThetaEq3, size2]
  have hTheta5 : secondaryOrder Θ = 0 := by simp [hThetaEq3, secondaryOrder]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → size2 (M ^ 28 * L ^ 98) = 28 * size2 M + 98 * size2 L := fun M hM => by
    rw [dim_div8 (pow_ne_zero _ hM) (pow_ne_zero _ hL), dim_pow10 hM,
      dim_pow10 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, hTheta5, ?_, fun M hM hMBound hMulEq5 => ?_⟩
  · refine value_comparison_of_dim_le _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, hScaleBound6]; ring
    · rw [valuation_order_quotient (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), valuation_order_nat_pow hΘ,
        valuation_order_nat_pow hL, hTheta5, hLBound, hXZero]
      simp
  · apply UniformParameterProof.le_of_dim_le_of_order_zero hΘ hM hTheta5 hMBound
    have h := UniformParameterProof.dim_le_of_le5 hX hMulEq5
    rw [hPl M hM] at h
    rw [hScaleBound6]
    linarith

theorem estimates_imply_order_comparison : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → secondaryOrder L = 0 → (∀ y, (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ ≤ (C.S C.root).projectedUnitValuation 2 ∧
      ∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hx hz L hL hPointwise3 hvProp
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u hCompat6 hApprox B hB C
  obtain ⟨X, hXSpec⟩ := hQ'.1.1
  have hBA := estimates_imply_dimension_bound.estimates_imply_coordinate_bound hG hQ K F D u hCompat6 hApprox B hB C x d
  have hX : X ≠ 0 := by rw [← hXSpec x]; exact hBA.2
  have hXZero : secondaryOrder X = 0 := by
    have hodd : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← hXSpec x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, hTheta5, hCubeBound2, hMin2⟩ := compare_powers_of_zero_order hX hL hXZero hPointwise3
  have htwo := estimates_imply_dimension_bound.coordinate_max_order_zero (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hOff2 : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hCompat6 hApprox B hB C x d).1
  have hH := (approximable_family_of_power_bound hG K F D u hCompat6 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hOff2
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(hvProp x).2 d, hBA.1, hXSpec x] at hH
  have hle : X ≤ ((C.S C.root).projectedUnitValuation 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [closed_char_zero_coordinate_estimate u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, hTheta5, hMin2 _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).real2 2) hle,
    fun y => ?_⟩
  rw [hXSpec y, hCubeBound2]

theorem valuation_tuple_square_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], pairMaxRatio w b = pairMaxRatio w u := by
  have hl := estimates_imply_dimension_bound.valuation_coordinate_product w u
  have hs : pairMaxRatio w (reindex_eq_ordered_or_swapped w u) = pairMaxRatio w u := by
    unfold pairMaxRatio
    rw [estimates_imply_dimension_bound.valuation_vector_comparison, max_eq_right hl.1, max_eq_right hl.2,
      estimates_imply_dimension_bound.valuation_swap_pairs_left, estimates_imply_dimension_bound.valuation_swap_pairs_right]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold pairMaxRatio
    rw [estimates_imply_dimension_bound.valuation_vector_product_bound]
    show min (max (w (reindex_eq_ordered_or_swapped w u 2)) (w (reindex_eq_ordered_or_swapped w u 3))) (max (w (reindex_eq_ordered_or_swapped w u 0)) (w (reindex_eq_ordered_or_swapped w u 1))) /
      n746359 w (reindex_eq_ordered_or_swapped w u) = _
    rw [min_comm]

theorem square_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hPair2 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hnn : ArithmeticCore.DiophantineExamples.o153732 D w b < ArithmeticCore.DiophantineExamples.f670928 D w b)
    (hep : ArithmeticCore.DiophantineExamples.f670928 D w b = w (b 1 / b 3 * lam D b ^ 7))
    (hT1 : ¬ LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.f670928 D w b) ^ 14)
    (hUpperBound : LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.f670928 D w b) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hFourK := estimates_imply_dimension_bound.valuation_bound_of_large_b w hPair2 h23 h3
  have hApprox4 : LocalConfiguration D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hUpperBound (hApprox4.2 hc), hFourK, hep]
    have hEntry01 : w (b 0) = w (b 1) := by
      refine le_antisymm hPair2 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have hPP23Eq := estimates_imply_dimension_bound.valuation_bound_of_small_b w hsum h23 h3 hs
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b = w (b 1 * b 1 * b 3 * b 3 * scaledPairSumHalfSymbol D δ b ^ 7 * b 3 ^ 3) := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
      rw [if_pos (hApprox4.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hEntry01, hPP23Eq]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ LocalConfiguration D w b := fun h => hc (hApprox4.1 h)
    rw [hT1 hn, hFourK, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem approximable_family_of_square_bound : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → w (u 0 + u 1) < n746359 w u ∧
    ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, hFrob2, hLow4, -, hnn, hMulLe24, hL, -, hRadius, hΘ, -, hThetaSq⟩ := id h
  have hNonzero := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap hFrob2 hLow4 hnn
  have hH := approximable_family_of_power_bound hG K F D u hu w δ q h2 hap hFrob2 hLow4 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap hFrob2).2.1
  have hle := estimates_imply_dimension_bound.valuation_swap_pairs_max w u
  have hnA : n746359 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 0))) (hle 0))
  have hs : w (u 0 + u 1) < n746359 w u := by
    by_cases hN : LocalConfiguration D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have hFourK := (T.2.1 hN).1
      unfold pairMaxRatio at hFourK
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at hFourK
      rcases min_lt_iff.1 hFourK with hPair2 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) hPair2
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have hThetaLeRatio : Θ ≤ pairMaxRatio w u := by
    have hPow98 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [hRadius, hMulLe24] at hR
    have hPowLePow : Θ ^ 28 ≤ pairMaxRatio w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hPow98)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hPowLePow
  have hl := estimates_imply_dimension_bound.valuation_coordinate_product w u
  have hValEq : ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have hOrderedRatio : ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b → w (b 1 / b 3) = pairMaxRatio w u :=
    fun b hb h3 => by
      rw [← estimates_imply_dimension_bound.valuation_bound_of_large_b w (hValEq b hb).1 (hValEq b hb).2 h3,
        valuation_tuple_square_bound w u b hb]
  have hLamCoeffAux : ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hMulLe24
    · exact (estimates_imply_dimension_bound.height_division_bound D w _).trans hMulLe24
  have hLBound : w (lam D (reindex_eq_ordered_or_swapped w u)) ≠ 0 := hMulLe24 ▸ hL
  refine ⟨hs, fun b hSizeEq2 h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (hOrderedRatio b hSizeEq2 h3).symm ▸ hThetaLeRatio
  refine ⟨hc1, ?_⟩
  have hBRatio := hOrderedRatio b hSizeEq2 h3
  have hlb := hLamCoeffAux b hSizeEq2
  have hOrderedB := hValEq b hSizeEq2
  have hOrderCases : b = reindex_eq_ordered_or_swapped w u ∨ b = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by simpa using hSizeEq2
  obtain ⟨σ, hSigmaLower, hsb, hOLe⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < n746359 w u ∧ ArithmeticCore.DiophantineExamples.o153732 D w b = ArithmeticCore.DiophantineExamples.o153732 D w u := by
    rcases hOrderCases with h | h <;> rw [h]
    · exact ⟨_, estimates_imply_dimension_bound.valuation_swap_pairs_bound w u,
        by rw [estimates_imply_dimension_bound.valuation_coordinate_difference]; exact hs,
        estimates_imply_dimension_bound.swap_pairs_height_bound D w hNonzero⟩
    · have hss : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (reindex_eq_ordered_or_swapped w u) := by
        rw [estimates_imply_dimension_bound.valuation_swap_pairs_bound]; exact estimates_imply_dimension_bound.local_height_estimate2 hu _
      have e : swapPairs3 (reindex_eq_ordered_or_swapped w u) 0 + swapPairs3 (reindex_eq_ordered_or_swapped w u) 1 = -(reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), reindex_eq_ordered_or_swapped w u = u ∘ π :=
        ⟨_, estimates_imply_dimension_bound.valuation_swap_pairs_bound w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, estimates_imply_dimension_bound.valuation_coordinate_difference]; exact hs
      · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, estimates_imply_dimension_bound.swap_pairs_height_bound D w hNonzero]
  subst hSigmaLower
  have hbs : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := estimates_imply_dimension_bound.local_height_estimate2 hu σ
  have hPermAux2 : ActiveKeysBounded D w δ q (u ∘ σ) := estimates_imply_dimension_bound.coordinate_pair_bound hsy hLow4 σ
  have hnn' : ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) := by
    rw [hOLe, estimates_imply_dimension_bound.coordinate_scale_bound]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap hFrob2 hPermAux2 hnn'
  have hep : ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [estimates_imply_dimension_bound.coordinate_scale_bound, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      hBRatio, hMulLe24]
  have hr := square_coordinate_estimate D w δ hbs.ne hbs.eq hOrderedB.1 hOrderedB.2 h3
    (by rw [estimates_imply_dimension_bound.valuation_coordinate_max]; exact hsb) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, hRadius, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have hLPow98Ne : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have hPowLePow : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hPowLePow).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hPowLePow).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← hr]

theorem valuation_error_bound {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 hHost hFamily7 hFamilyBound2 : F}
    {M : Γ} (h : X = E - A1 - A2 - hHost - hFamily7 - hFamilyBound2) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w hHost ≤ M) (h4 : w hFamily7 ≤ M) (h5 : w hFamilyBound2 ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem sq_le_max_sq_of_le_max {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem square_max_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (e3 : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    hAConditions D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * halfSymbol D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * logDeriv2 D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * logDeriv2 D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * logDeriv2 D (-a1 / a3) * ((a0 + a1) / a3 * logDeriv2 D ((a0 + a1) / a3)) +
      logDeriv2 D (-a1 / a3) * ((a0 + a1) / a3 * logDeriv2 D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * logDeriv2 D (-a1 / a3) ^ 2 := by
  subst e0 e1 e3
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold quadraticSymbol
  field_simp
  ring

theorem square_max_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : logDeriv2 D (-y) = logDeriv2 D y := by
  unfold logDeriv2; rw [map_neg, neg_div_neg_eq]

theorem square_max_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : halfSymbol D δ g k = -halfSymbol D δ k g := by
  unfold halfSymbol; rw [estimates_imply_dimension_bound.delta_difference_estimate D δ g k]; ring

theorem square_max_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (g1 * g2) k - halfSymbol D δ g1 k - halfSymbol D δ g2 k) ≤ w (logDeriv2 D k) := by
  have e : halfSymbol D δ (g1 * g2) k - halfSymbol D δ g1 k - halfSymbol D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold halfSymbol; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4)]
  calc _ ≤ w 2 * w (logDeriv2 D k) := estimates_imply_dimension_bound.delta_pair_estimate D h h1 h2 hk
    _ = w (logDeriv2 D k) * w 2 := mul_comm _ _

theorem square_max_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ k (g1 * g2) - halfSymbol D δ k g1 - halfSymbol D δ k g2) ≤ w (logDeriv2 D k) := by
  rw [square_max_product_estimate D δ k (g1 * g2), square_max_product_estimate D δ k g1,
    square_max_product_estimate D δ k g2]
  have e : -halfSymbol D δ (g1 * g2) k - -halfSymbol D δ g1 k - -halfSymbol D δ g2 k =
      -(halfSymbol D δ (g1 * g2) k - halfSymbol D δ g1 k - halfSymbol D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact square_max_ratio_estimate D h hWeightAux4 h1 h2 hk

theorem error_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    (k : F) : w (halfSymbol D δ 1 k) ≤ w (logDeriv2 D k) := by
  unfold halfSymbol
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4)]
  calc _ ≤ w 2 * w (logDeriv2 D k) := estimates_imply_dimension_bound.delta_product_estimate D h k
    _ = w (logDeriv2 D k) * w 2 := mul_comm _ _

theorem error_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (halfSymbol D δ (-1) k) ≤ w (logDeriv2 D k) := by
  have hPow20 : (2 : F) ≠ 0 := fun h0 => hWeightAux4 (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [estimates_imply_dimension_bound.valuation_delta_bound h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (estimates_imply_dimension_bound.valuation_delta_product_bound h)
  have e : halfSymbol D δ (-1) k = -δ (-1) * logDeriv2 D k / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (logDeriv2 D k) ≤ w 2 * w (logDeriv2 D k) := mul_le_mul' wd le_rfl
    _ = w (logDeriv2 D k) * w 2 := mul_comm _ _

theorem error_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (halfSymbol D δ (-y) k - halfSymbol D δ y k) ≤ w (logDeriv2 D k) := by
  have a := square_max_ratio_estimate D h hWeightAux4 (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : halfSymbol D δ (-y) k - halfSymbol D δ y k =
      (halfSymbol D δ (-y) k - halfSymbol D δ (-1) k - halfSymbol D δ y k) + halfSymbol D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (error_pair_estimate D h hWeightAux4 hk)

theorem error_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ x k + halfSymbol D δ (1 / x) k) ≤ w (logDeriv2 D k) := by
  have a := square_max_ratio_estimate D h hWeightAux4 hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : halfSymbol D δ x k + halfSymbol D δ (1 / x) k =
      halfSymbol D δ 1 k - (halfSymbol D δ 1 k - halfSymbol D δ x k - halfSymbol D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (error_coordinate_estimate D h hWeightAux4 k) a

theorem error_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * logDeriv2 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, square_max_pair_estimate, estimates_imply_dimension_bound.local_difference_estimate D hs0 h3,
    estimates_imply_dimension_bound.local_difference_estimate D h1 h3, estimates_imply_dimension_bound.local_difference_estimate D h0 h1]
  unfold logDeriv2
  rw [map_add]
  field_simp
  ring

theorem error_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * logDeriv2 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, square_max_pair_estimate, estimates_imply_dimension_bound.local_difference_estimate D hs0 h1,
    estimates_imply_dimension_bound.local_difference_estimate D h0 h1]
  unfold logDeriv2
  rw [map_add]
  field_simp
  ring

theorem error_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (logDeriv2 D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have hSum23 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have hTwoLe : (b 2 + b 3) / b 1 ≠ 0 := by rw [hSum23]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have coordValue : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [hSum23]; field_simp
  have hScaledEq4 : b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold scaledPairSumHalfSymbol; rw [hSum23]; field_simp
  have hFirstCond := error_product_estimate D auxiliary_bound_of_function_estimate hWeightAux4 (one_div_ne_zero hx) hTwoLe
  have hSum8 := error_ratio_estimate D auxiliary_bound_of_function_estimate hWeightAux4 hx hTwoLe
  have hNegPairAux := square_max_height_estimate D auxiliary_bound_of_function_estimate hWeightAux4 (neg_ne_zero.2 hx) hTwoLe hx
  have hSelfPairAux := error_product_estimate D auxiliary_bound_of_function_estimate hWeightAux4 hx hx
  have hGrowthLe3 : halfSymbol D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold halfSymbol; rw [estimates_imply_dimension_bound.delta_ratio_estimate]; simp
  rw [hGrowthLe3, sub_zero] at hSelfPairAux
  have hRankNegSwap : halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3)) = -halfSymbol D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    square_max_product_estimate D δ _ _
  set M := max (w (logDeriv2 D ((b 2 + b 3) / b 1))) (w (logDeriv2 D (b 1 / b 3))) with hM
  have hsum' : w (halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [coordValue, eB]
    have e : halfSymbol D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (halfSymbol D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          halfSymbol D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (halfSymbol D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + halfSymbol D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3)) - halfSymbol D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        halfSymbol D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [hRankNegSwap]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact hFirstCond.trans (le_max_left _ _)
    · exact hSum8.trans (le_max_left _ _)
    · exact hNegPairAux.trans (le_max_right _ _)
    · exact hSelfPairAux.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [hScaledEq4]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem combine_step_and_height_bounds {L step2 f mu Θ H0 H2 hJ8 hLambdaBounds Db G stripRegion : Γ} (hL : L ≠ 0) (hfNeZero2 : f ≠ 0)
    (hf1 : f < 1) (hT : step2 < L) (hmAux : mu ≤ 1) (hRatioAux : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : hLambdaBounds ≤ max (G ^ 2) (max (step2 ^ 2) ((f * L) ^ 2)))
    (two_mul_I_ne_zero : f * L ^ 2 ≤ max H2 (max hLambdaBounds (max (step2 ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * step2) (L * step2))))))
    (hUpperBound2 : Db ≤ max (mu * f * L) (mu * step2)) (hJNonneg : hJ8 ≤ max ((mu * G) ^ 2) (Db ^ 2))
    (tailIndices : L * (mu * step2) ≤ max H0 (max hJ8 (max (Db ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * Db)))))
    (hPos13 : H0 ^ 7 ≤ stripRegion * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ stripRegion * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max stripRegion (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hLPowerAux : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' hmAux
  have hMuFLtOne : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have hMuFPowLe : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max stripRegion (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have hMuFLeOfSq : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero hRatioAux hL2))
  have det_ratio_mem : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * step2 := by
    have badLocus : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 hfNeZero2)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have hStepSqLe : step2 ^ 2 ≤ L * step2 := by
      calc step2 ^ 2 = step2 * step2 := sq step2
        _ ≤ L * step2 := mul_le_mul' hT.le le_rfl
    have hFLStepLe : f * L * step2 ≤ L * step2 := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * step2))) (f ^ 2 * L ^ 2) := by
      refine two_mul_I_ne_zero.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hStepSqLe))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hStepSqLe))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hFLStepLe))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h badLocus) (lt_irrefl _)
  have extendedStep2 : step2 ≠ 0 →
      L * (mu * step2) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro hT0
    have hmLeT : mu * step2 ≠ 0 := mul_ne_zero hRatioAux hT0
    have hLMuStepNe : L * (mu * step2) ≠ 0 := mul_ne_zero hL hmLeT
    have valuation_second_log_deriv_diff_eq_one : (mu * step2) ^ 2 < L * (mu * step2) := by
      calc (mu * step2) ^ 2 = (mu * step2) * (mu * step2) := sq _
        _ < (mu * step2) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' hmAux) hT) (zero_lt_iff.2 hmLeT)
        _ = L * (mu * step2) := mul_comm _ _
    have b2 : mu * f * L * (mu * step2) < L * (mu * step2) := by
      calc mu * f * L * (mu * step2) = (mu * f) * (L * (mu * step2)) := by ac_rfl
        _ < 1 * (L * (mu * step2)) := mul_lt_mul_of_pos_right hMuFLtOne (zero_lt_iff.2 hLMuStepNe)
        _ = L * (mu * step2) := one_mul _
    have hW : max ((mu * step2) ^ 2) (mu * f * L * (mu * step2)) < L * (mu * step2) := max_lt valuation_second_log_deriv_diff_eq_one b2
    have card_self_prod_le_E_one : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have affine_slice_eq : Db ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * step2) ^ 2) := by
      rw [← card_self_prod_le_E_one]; exact sq_le_max_sq_of_le_max hUpperBound2
    have one_dominated : mu * f * L * Db ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * step2)) := by
      rcases le_max_iff.1 hUpperBound2 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * Db ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := card_self_prod_le_E_one
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * step2) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * step2) ^ 2) (mu * f * L * (mu * step2))) := by
      refine tailIndices.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJNonneg.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine affine_slice_eq.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine affine_slice_eq.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine one_dominated.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases det_ratio_mem with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ stripRegion * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (stripRegion * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le hmAux) N2
        _ = stripRegion * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hLPowerAux)) (le_max_left _ _)
  · exact hMuFPowLe (hMuFLeOfSq h)
  · have hfAux2 : f * L ≤ step2 := by
      have : (f * L) * L ≤ step2 * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * step2 := h
          _ = step2 * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have hT0 : step2 ≠ 0 := fun h0 => by
      rw [h0] at hfAux2
      exact mul_ne_zero hfNeZero2 hL (le_antisymm hfAux2 zero_le)
    rcases le_max_iff.1 (extendedStep2 hT0) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ stripRegion * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * step2)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * step2 * L := by gcongr
                _ = L * (mu * step2) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ stripRegion * (L ^ 2) ^ 7 * mu ^ 4 := hPos13
          _ ≤ stripRegion * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le hmAux)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hLPowerAux)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine hMuFPowLe ?_
        have h3 : step2 * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc step2 * (mu * L) = L * (mu * step2) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have hTAux2 : step2 ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero hRatioAux hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (hfAux2.trans hTAux2) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * step2) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * step2)) := by gcongr
            _ < 1 * (L * (mu * step2)) := mul_lt_mul_of_pos_right hMuFLtOne
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero hRatioAux hT0)))
            _ = L * (mu * step2) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem step_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (frob : QuadraticCorrectionBounds w δ q) (hWeightAux4 : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ stripRegion : Γ} (hL : w (logDeriv2 D (b 1 / b 3)) = L) (hLBound : L ≠ 0)
    (hT : w (logDeriv2 D (b 0 / b 1)) < L)
    (h5 : w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (hPos13 : w (hAConditions D δ q b) ^ 7 ≤ stripRegion * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (hAConditions D δ q (swapPairs3 b)) ^ 7 ≤ stripRegion * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max stripRegion (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have hEntry01 : w (b 0) = w (b 1) := valuation_sum_max_bound w hc
  have hSum23 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have hStep16 : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have hValZeroOne : w (b 0 / b 1) = 1 := by rw [map_div₀, hEntry01, div_self p1.ne']
  have hmAux : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ hStep16]; exact h13
  have hRatioAux : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have hfNeZero2 : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have hComm5 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have hLowerBound : lam D b ≠ 0 := fun h => hLBound (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have hGEq : b 1 * scaledPairSumHalfSymbol D δ b = b 1 / b 3 * (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have hMulEq11 : b 1 * scaledPairSumHalfSymbol D δ b = b 1 * scaledPairSumHalfSymbol D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ hLowerBound]
  have hG : (w (b 1 / b 3) * w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← hGEq, hMulEq11, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (logDeriv2 D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have hScaledEq4 : b 1 * scaledPairSumHalfSymbol D δ b = (b 0 + b 1) / b 3 * halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold scaledPairSumHalfSymbol; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have hU3 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hSum01Div3Lt : w ((b 0 + b 1) / b 3) < 1 := by
    rw [hComm5]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hmAux) hf1
  have hOneAddSum01Unit : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact hSum01Div3Lt)).trans
      (map_one w)
  have hOneAddSum01Ne : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hOneAddSum01Unit; exact zero_ne_one hOneAddSum01Unit
  have hBlockNeg13_2 : logDeriv2 D (-b 1 / b 3) = logDeriv2 D (b 1 / b 3) := by rw [neg_div, square_max_pair_estimate]
  have hBlockNeg13Val : w (logDeriv2 D (-b 1 / b 3)) = L := by rw [hBlockNeg13_2, hL]
  have hCastNonneg2 := square_max_coordinate_estimate D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl hU3 hB0 hOneAddSum01Ne
  have bound_of_unique_normalized_point := error_power_estimate D hb hs0
  have hqPos2 : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hU3)))]
    exact frob.bound _
  have hUpperBound2 : w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (logDeriv2 D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * logDeriv2 D (b 0 / b 1)) := by rw [← bound_of_unique_normalized_point]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, hComm5, hBlockNeg13Val]
    · rw [map_mul, map_mul, hValZeroOne, one_mul]
  have hJNonneg : w ((b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine sq_le_max_sq_of_le_max ?_
    have j := error_product_estimate D auxiliary_bound_of_function_estimate hWeightAux4 (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * scaledPairSumHalfSymbol D δ b + (b 0 + b 1) / b 3 * (halfSymbol D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [hScaledEq4, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← hGEq]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have tailIndices : L * (w (b 1 / b 3) * w (logDeriv2 D (b 0 / b 1))) ≤
      max (w (hAConditions D δ q b))
        (max (w ((b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (logDeriv2 D (b 0 / b 1))) =
        w (logDeriv2 D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * logDeriv2 D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, hValZeroOne, one_mul, hBlockNeg13Val]
    rw [hX]
    refine valuation_error_bound w (E := hAConditions D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2)
      (hHost := q ((b 0 + b 1) / b 3) * logDeriv2 D (-b 1 / b 3) ^ 2)
      (hFamily7 := (b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)))
      (hFamilyBound2 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [hCastNonneg2, ← bound_of_unique_normalized_point]; ring
    · rw [map_mul, map_pow, hOneAddSum01Unit, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' hqPos2 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hBlockNeg13Val]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hComm5]
    · rw [map_mul w ((b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (logDeriv2 D (-b 1 / b 3)), hComm5, hBlockNeg13Val]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have hTwoLe : (b 2 + b 3) / b 1 ≠ 0 := by rw [hSum23]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have hScaledSum4 : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have hSumDiv1Eq : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [hSum23, neg_div, Valuation.map_neg]
  have hOneAddSum23Unit : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, hSumDiv1Eq]; exact hf1)).trans
      (map_one w)
  have hOneAddSum23Ne : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at hOneAddSum23Unit; exact zero_ne_one hOneAddSum23Unit
  have hBlockNeg31 : logDeriv2 D (-b 3 / b 1) = -logDeriv2 D (b 1 / b 3) := by
    rw [neg_div, square_max_pair_estimate, estimates_imply_dimension_bound.local_difference_estimate D h3 h1,
      estimates_imply_dimension_bound.local_difference_estimate D h1 h3]
    ring
  have hBlockNeg31Val : w (logDeriv2 D (-b 3 / b 1)) = L := by rw [hBlockNeg31, Valuation.map_neg, hL]
  have E2 := square_max_coordinate_estimate D δ q (swapPairs3 b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl hScaledSum4
    hTwoLe hOneAddSum23Ne
  have hRatioLe5 := error_height_estimate D hb hs0 hsum
  have hSumBlockValEq : w ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)) = w (logDeriv2 D (b 0 / b 1)) := by
    rw [hRatioLe5, Valuation.map_neg, map_mul, hValZeroOne, one_mul]
  have hTwoLe7 : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hScaledSum4)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) ^ 2)
        (max (w (logDeriv2 D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := error_approximation_estimate D auxiliary_bound_of_function_estimate hWeightAux4 hb hs0 hsum
    rw [hSumBlockValEq, hSumDiv1Eq, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)))
          (max (w (logDeriv2 D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (sq_le_max_sq_of_le_max j').trans (max_le_max le_rfl (sq_le_max_sq_of_le_max le_rfl))
  have two_mul_I_ne_zero : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (hAConditions D δ q (swapPairs3 b))) (max (w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (logDeriv2 D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (logDeriv2 D (b 0 / b 1)))
            (L * w (logDeriv2 D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * logDeriv2 D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, hSumDiv1Eq, hBlockNeg31Val]
    rw [hX]
    refine valuation_error_bound w (E := hAConditions D δ q (swapPairs3 b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)) ^ 2)
      (hHost := q ((b 2 + b 3) / b 1) * logDeriv2 D (-b 3 / b 1) ^ 2)
      (hFamily7 := (b 2 + b 3) / b 1 * logDeriv2 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)))
      (hFamilyBound2 := logDeriv2 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, hOneAddSum23Unit, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, hSumBlockValEq]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (logDeriv2 D (b 0 / b 1)) ^ 2 := mul_le_mul' hTwoLe7 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hBlockNeg31Val]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hSumDiv1Eq]
    · rw [map_mul w ((b 2 + b 3) / b 1 * logDeriv2 D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (logDeriv2 D (-b 3 / b 1)), hSumDiv1Eq, hBlockNeg31Val, hSumBlockValEq]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, hBlockNeg31Val, hSumBlockValEq]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [hComm5]
  exact combine_step_and_height_bounds hLBound hfNeZero2 hf1 hT hmAux hRatioAux hG hJ2 two_mul_I_ne_zero hUpperBound2 hJNonneg tailIndices hPos13 N2

theorem approximable_family_of_step_bound : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := approximable_family_of_square_bound hG K F D u hu w δ q L Θ h
  obtain ⟨h2, auxiliary_bound_of_function_estimate, frob, low, hUnit, hnn, hvProp, hLBound, -, hRadius, -, -, -⟩ := h
  have widthFactor := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), reindex_eq_ordered_or_swapped w u = u ∘ π :=
    ⟨_, estimates_imply_dimension_bound.valuation_swap_pairs_bound w u⟩
  have hsn : ∀ i, reindex_eq_ordered_or_swapped w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have hsAux7 := estimates_imply_dimension_bound.valuation_coordinate_product w u
  have hac : swapPairs3 (reindex_eq_ordered_or_swapped w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2, hs, Perm.coe_mul]; rfl
  have haLe : swapPairs3 (swapPairs3 (reindex_eq_ordered_or_swapped w u)) = reindex_eq_ordered_or_swapped w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', hSigmaLower, hPermPrime, hPair2, h23, hLamBound, hOLe⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      swapPairs3 b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      ArithmeticCore.DiophantineExamples.o153732 D w b = ArithmeticCore.DiophantineExamples.o153732 D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, hsAux7.1, hsAux7.2, hvProp, estimates_imply_dimension_bound.swap_pairs_height_bound D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [haLe, hs], hsAux7.2, hsAux7.1, ?_, ?_⟩
      · rw [estimates_imply_dimension_bound.coordinate_approximation_bound D hsn, Valuation.map_neg, hvProp]
      · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, estimates_imply_dimension_bound.swap_pairs_height_bound D w hu.ne]
  have hSAux2 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D b := by rw [hSigmaLower]; exact estimates_imply_dimension_bound.local_height_estimate2 hu σ
  have hbNeZero : ∀ i, b i ≠ 0 := hSAux2.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := hSAux2.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact estimates_imply_dimension_bound.valuation_swap_pairs_max w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at widthFactor
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← widthFactor, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le hPair2 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at widthFactor
  have prodB := hbNeZero 0; have valuation_second_log_deriv_diff_eq_one := hbNeZero 1; have b2 := hbNeZero 2; have first_index_card_le_two_pow_T := hbNeZero 3
  have hPow20 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hPow20
  have hs0 : b 0 + b 1 ≠ 0 := hSAux2.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 auxiliary_bound_of_function_estimate frob).2.1
  have hActiveB : ActiveKeysBounded D w δ q b := by rw [hSigmaLower]; exact estimates_imply_dimension_bound.coordinate_pair_bound hR low σ
  have hMaxPairAux : ArithmeticCore.DiophantineExamples.f670928 D w b = ArithmeticCore.DiophantineExamples.f670928 D w u := by
    rw [hSigmaLower]; exact estimates_imply_dimension_bound.coordinate_scale_bound D w u σ
  have hSizeEq4 : ArithmeticCore.DiophantineExamples.f670928 D w (swapPairs3 b) = ArithmeticCore.DiophantineExamples.f670928 D w u := by
    rw [hPermPrime]; exact estimates_imply_dimension_bound.coordinate_scale_bound D w u σ'
  have im_le_normSq : ArithmeticCore.DiophantineExamples.o153732 D w b < ArithmeticCore.DiophantineExamples.f670928 D w b := by rw [hOLe, hMaxPairAux]; exact hnn
  have hEntry01 : w (b 0) = w (b 1) := valuation_sum_max_bound w hc
  have hValZeroOne : w (b 0 / b 1) = 1 := by
    rw [map_div₀, hEntry01, div_self ((Valuation.ne_zero_iff w).2 valuation_second_log_deriv_diff_eq_one)]
  have hValOneZero : w (b 1 / b 0) = 1 := by
    rw [map_div₀, hEntry01, div_self ((Valuation.ne_zero_iff w).2 valuation_second_log_deriv_diff_eq_one)]
  have hmAux : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 first_index_card_le_two_pow_T)]; exact h13
  have hsb : reindex_eq_ordered_or_swapped w b = b := by
    unfold reindex_eq_ordered_or_swapped; simp [not_lt.2 hPair2, not_lt.2 h23]
  have hT : w (logDeriv2 D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b hSAux2 w δ q h2 auxiliary_bound_of_function_estimate frob hActiveB im_le_normSq).1
    have hH := (approximable_family_of_power_bound hG K F D b hSAux2 w δ q h2 auxiliary_bound_of_function_estimate frob hActiveB im_le_normSq).2.2.1
    rw [hH, hsb, hLamBound, estimates_imply_dimension_bound.valuation_bound_of_large_b w hPair2 h23 h3] at hTi
    have hpp : ArithmeticCore.DiophantineExamples.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * logDeriv2 D (b 0 / b 1) ^ 7) := by
      unfold ArithmeticCore.DiophantineExamples.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : ArithmeticCore.DiophantineExamples.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, hValZeroOne, one_mul] at hlt
    by_contra hControl4
    rw [not_lt] at hControl4
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (logDeriv2 D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (logDeriv2 D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have hSum23 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hPP23Eq : w (b 2) = w (b 3) := valuation_sum_max_bound w (a := b 2) (b := b 3)
    (by rw [hSum23, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have hRatio23 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, hPP23Eq, div_self ((Valuation.ne_zero_iff w).2 first_index_card_le_two_pow_T)]
  have hRatio32 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, hPP23Eq, div_self ((Valuation.ne_zero_iff w).2 first_index_card_le_two_pow_T)]
  have exists_short_basis : LocalConfiguration D w b := ⟨im_le_normSq, hc, lt_of_lt_of_le hc h13⟩
  have hControlled3 : LocalConfiguration D w (swapPairs3 b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, hSizeEq4, hOLe]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [hSum23, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [hSum23, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [hRadius]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have vector_field_vanishes_of_kernel : w ((∏ i, b i) ^ 2 * (hAConditions D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hUnit σ (hAConditions D δ q b / b 0)
    rw [← hSigmaLower, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (hAConditions D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨exists_short_basis, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have hTransformEq : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (hAConditions D δ q (swapPairs3 b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hUnit σ' (hAConditions D δ q (swapPairs3 b) / swapPairs3 b 0)
    rw [← hPermPrime, hK] at n
    have n' := n (Or.inl ⟨hControlled3, rfl⟩)
    have hp : (∏ i, swapPairs3 b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold nu2 at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have hPos13 : w (hAConditions D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have secondStandardForm : hAConditions D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (hAConditions D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w secondStandardForm
    simp only [map_mul, map_pow, hValOneZero, hRatio23, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' vector_field_vanishes_of_kernel le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (hAConditions D δ q (swapPairs3 b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have secondStandardForm : (b 1 / b 3) ^ 4 * hAConditions D δ q (swapPairs3 b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (hAConditions D δ q (swapPairs3 b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w secondStandardForm
    simp only [map_mul, map_pow, hValZeroOne, hRatio32, one_pow, mul_one] at this
    rw [this]; exact hTransformEq
  exact step_height_estimate D auxiliary_bound_of_function_estimate frob hWeightAux4 hbNeZero hsum hs0 h13 hc hLamBound hLBound hT widthFactor hPos13 N2

theorem valuation_vector_step_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((reindex_eq_ordered_or_swapped w v 0 = v 0 ∧ reindex_eq_ordered_or_swapped w v 1 = v 1) ∨ (reindex_eq_ordered_or_swapped w v 0 = v 1 ∧ reindex_eq_ordered_or_swapped w v 1 = v 0)) ∧
    ((reindex_eq_ordered_or_swapped w v 2 = v 2 ∧ reindex_eq_ordered_or_swapped w v 3 = v 3) ∨ (reindex_eq_ordered_or_swapped w v 2 = v 3 ∧ reindex_eq_ordered_or_swapped w v 3 = v 2)) ∧
    w (reindex_eq_ordered_or_swapped w v 0) ≤ w (reindex_eq_ordered_or_swapped w v 1) ∧ w (reindex_eq_ordered_or_swapped w v 2) ≤ w (reindex_eq_ordered_or_swapped w v 3) := by
  unfold reindex_eq_ordered_or_swapped
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem step_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hPair2 : w (s 0) ≤ w (s 1)) (hNonzero : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (logDeriv2 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNonzero 1)
  have hLBound : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hPair2 zero_le'
  have ht : w (normalizedLogDerivRatio D s) ≤ w (s 1 / s 3) := by
    unfold normalizedLogDerivRatio; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (normalizedLogDerivRatio D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem step_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact hWitness.eq
  ne i := hWitness.ne (σ i)
  off i j hij := hWitness.off (σ i) (σ j) (fun h => hij (σ.injective h))
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hWitness.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_vector_height_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem step_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  unfold logDeriv2
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem step_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, step_product_estimate, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem step_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [valuation_vector_height_bound]
  rfl

theorem step_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.f670928 D w (v ∘ σ) = ArithmeticCore.DiophantineExamples.f670928 D w v := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  simp only [step_power_estimate]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem valuation_vector_error_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), reindex_eq_ordered_or_swapped w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold reindex_eq_ordered_or_swapped
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem step_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem step_dimension_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * logDeriv2 D x = D x := by
  unfold logDeriv2
  exact mul_div_cancel₀ _ hx

theorem step_order_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s)
    (h23 : w (s 2) = w (s 3)) :
    w (logDeriv2 D (s 0 / s 3)) ≤ max (w (logDeriv2 D (s 0 / s 1))) (w (logDeriv2 D (s 1 / s 3))) ∧
    w (logDeriv2 D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 3)))
      (w (s 1 / s 3) * w (logDeriv2 D (s 1 / s 3))) := by
  have h0 := hSolution.ne 0
  have h1 := hSolution.ne 1
  have h3 := hSolution.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have hNonneg6 : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, step_error_estimate D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := hSolution.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have hPowBound : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self hPowBound]
    have hDAux2 : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : logDeriv2 D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, hDAux2, Valuation.map_neg,
      ← step_dimension_estimate D ha0, ← step_dimension_estimate D hNonneg6]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem step_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem pow_seven_le_max_of_le_max {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem pow_seven_le_self_of_le_one {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem small_step_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hPair2 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) :
    pairMaxRatio w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 ∧
    ArithmeticCore.DiophantineExamples.f670928 D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7) :=
      by
  have hNonzero := hSolution.ne
  have hle : ∀ i, w (s i) ≤ n746359 w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (hNonzero 3)
  have hNBound : n746359 w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / n746359 w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, logDeriv2 D (s i / s j) = logDeriv2 D (s i) - logDeriv2 D (s j) := fun i j =>
    step_approximation_estimate D (hNonzero i) (hNonzero j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (logDeriv2 D (s i) - logDeriv2 D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have hR5 : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self hNBound]
  have hCube : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self hNBound]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have hab4 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hPair2 le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans hab4 hμ
  have hFourK : pairMaxRatio w s = w (s 1 / s 3) := by
    unfold pairMaxRatio
    rw [max_eq_right hPair2, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨hFourK, ?_, ?_, ?_⟩
  · rw [hpp, hCube, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := step_order_estimate D w s hSolution (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with hAlphaEq2
    set μ := w (s 1 / s 3) with hMuDef
    set T := w (logDeriv2 D (s 0) - logDeriv2 D (s 1)) with hTDef
    set L := w (logDeriv2 D (s 1) - logDeriv2 D (s 3)) with hLDef
    set P := w (logDeriv2 D (s 0) - logDeriv2 D (s 3)) with hPEq
    set C := w (logDeriv2 D (s 2) - logDeriv2 D (s 3)) with hCEq
    have hLamBound : w (lam D s) = L := by unfold lam; rw [hom]
    have hT0 : w (logDeriv2 D (s 0 / s 1)) = T := by rw [hom]
    rw [hLamBound, hT0]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' hab4 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' hab4 h) (le_max_right _ _)
    have hKey18 : α * T ≤ T := mul_le_of_le_one_left' hα
    have hPowLt : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have hCLeMax : C ≤ max T L := le_trans hC' (max_le_max hKey18 hPowLt)
    have hNondeg9 : w (logDeriv2 D (s 0) - logDeriv2 D (s 2)) ≤ max T L := by
      have : logDeriv2 D (s 0) - logDeriv2 D (s 2) = (logDeriv2 D (s 0) - logDeriv2 D (s 3)) - (logDeriv2 D (s 2) - logDeriv2 D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP hCLeMax)
    have h12 : w (logDeriv2 D (s 1) - logDeriv2 D (s 2)) ≤ max L (α * T) := by
      have : logDeriv2 D (s 1) - logDeriv2 D (s 2) = (logDeriv2 D (s 1) - logDeriv2 D (s 3)) - (logDeriv2 D (s 2) - logDeriv2 D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans hPowLt (le_max_left _ _))
    have offDiagBlock : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have hLe03 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have hBound24 : α * 1 * w (logDeriv2 D (s 0) - logDeriv2 D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ hNondeg9
    have topRightBlock : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have bottomRightBlock : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (pow_seven_le_max_of_le_max hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (pow_seven_le_self_of_le_one hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (pow_seven_le_self_of_le_one hμ) le_rfl) (le_max_left _ _)
    have ad_mulVec_eq_zero : μ * 1 * w (logDeriv2 D (s 1) - logDeriv2 D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (pow_seven_le_max_of_le_max h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (pow_seven_le_self_of_le_one hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have hInvBounds : pp D w s 0 1 ≤ B := by rw [hpp]; exact offDiagBlock
    have hPP02Le : pp D w s 0 2 ≤ B := by rw [hpp, hR5]; exact hBound24
    have error_zero_three_decomposition : pp D w s 0 3 ≤ B := by rw [hpp, hCube]; exact hLe03
    have kernel_inf_preserves_components : pp D w s 1 2 ≤ B := by rw [hpp, hR5]; exact ad_mulVec_eq_zero
    have hPP13 : pp D w s 1 3 ≤ B := by rw [hpp, hCube]; exact topRightBlock
    have hPP23Le : pp D w s 2 3 ≤ B := by rw [hpp, hR5, hCube]; exact bottomRightBlock
    unfold ArithmeticCore.DiophantineExamples.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact hInvBounds | exact hPP02Le | exact error_zero_three_decomposition | exact kernel_inf_preserves_components | exact hPP13 | exact hPP23Le
      | (rw [hsym]; first | exact hInvBounds | exact hPP02Le | exact error_zero_three_decomposition | exact kernel_inf_preserves_components | exact hPP13 | exact hPP23Le)

theorem small_step_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hPair2 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hnn : ArithmeticCore.DiophantineExamples.o153732 D w s < pairMaxRatio w s ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w s) :
    ArithmeticCore.DiophantineExamples.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ pairMaxRatio w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨hFourK, h13, hValRatio, hep⟩ :=
    small_step_coordinate_bound D w s hSolution h2 hPair2 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < n746359 w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hSolution.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hLamBound7 : μ * w (lam D s) ^ 7 ≤ ArithmeticCore.DiophantineExamples.f670928 D w s := by
    rw [← h13]; unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have hLe01 : w (s 0 / s 3) * μ * w (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ ArithmeticCore.DiophantineExamples.o153732 D w s := by
    rw [← hValRatio]; unfold ArithmeticCore.DiophantineExamples.o153732; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have hPairMaxEstimate : ArithmeticCore.DiophantineExamples.f670928 D w s ≤ w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : pairMaxRatio w s ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w s ≤ ArithmeticCore.DiophantineExamples.o153732 D w s := by
      rw [hFourK]
      calc μ ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w s = μ * (μ * ArithmeticCore.DiophantineExamples.f670928 D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * ArithmeticCore.DiophantineExamples.f670928 D w s) := mul_le_mul_left hμ1 _
        _ = μ * ArithmeticCore.DiophantineExamples.f670928 D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7) := mul_le_mul_right               hPairMaxEstimate _
        _ = w (s 0 / s 3) * μ * w (logDeriv2 D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ ArithmeticCore.DiophantineExamples.o153732 D w s := hLe01
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) hLamBound7, hFourK, hab⟩

theorem small_step_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hPair2 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hApproxDist : ¬ LocalConfiguration D w s) (hz : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = ArithmeticCore.DiophantineExamples.localValuationBound D w δ s)
    (hRadius : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s) ^ 14) (hFourK : pairMaxRatio w s = w (s 1 / s 3))
    (hep : ArithmeticCore.DiophantineExamples.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have hNonzero := hSolution.ne
  have hnNonneg : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  have hA : n746359 w s ≠ 0 := by rw [← h3s]; exact hnNonneg 3
  have hAPos : 0 < n746359 w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hnNonneg 1) (hnNonneg 3)
  have hXZero : pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s ≠ 0 := by
    rw [hFourK, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s ^ 8 ≤
      (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s) ^ 6 * (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s) ^ 8 := by
    rw [← pow_add, ← hRadius, hz]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hzLe := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 hXZero))).1 hz'
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s ≤ pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hzLe
  have h0 : w (s 0) ≠ n746359 w s :=
    ne_of_lt (lt_of_le_of_lt hPair2 h1)
  have e0 : swapPairs3 s 0 = s 2 := rfl
  have e1 : swapPairs3 s 1 = s 3 := rfl
  have e2 : swapPairs3 s 2 = s 0 := rfl
  have e3 : swapPairs3 s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ n746359 w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : n746359 w (swapPairs3 s) = n746359 w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w e3).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (swapPairs3 s i)) (Finset.mem_univ 1)
  unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize at hjs
  rw [if_neg hApproxDist, if_neg h0] at hjs
  unfold normalizedRankWeight at hjs
  rw [hnA, hFourK, hep, Fin.prod_univ_four, e0, e1, e2, e3] at hjs
  have h4 : n746359 w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * halfSymbol D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * halfSymbol D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := hNonzero 2
    have := hNonzero 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem valuation_delta_max_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem valuation_delta_ratio_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨hAdd2, hmul⟩ := valuation_delta_max_bound hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := hAdd2 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem valuation_delta_square_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := valuation_delta_ratio_bound hap
  have hY := (valuation_delta_max_bound hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem valuation_delta_power_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := valuation_delta_ratio_bound hap
  have hY := (valuation_delta_max_bound hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem valuation_delta_error_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (valuation_delta_max_bound hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem delta_square_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a * b) = logDeriv2 D a + logDeriv2 D b := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem delta_seventh_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    logDeriv2 D (-g) = logDeriv2 D g ∧ logDeriv2 D (1 / g) = -logDeriv2 D g := by
  refine ⟨by unfold logDeriv2; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := delta_square_estimate D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem delta_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * logDeriv2 D b - δ b / b * logDeriv2 D a := by
  unfold symbol logDeriv2
  ring


theorem delta_step_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (-g) (-h) + halfSymbol D δ (1 / g) (h / g)) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) ∧
    w (halfSymbol D δ (-g) h - halfSymbol D δ g h) ≤ w (logDeriv2 D h) := by
  have hDivEq2 : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have hPointwise : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, hLamBound2⟩ := valuation_delta_square_bound hap hg
  obtain ⟨e2, hESq, hLogTwo3⟩ := valuation_delta_square_bound hap hh
  obtain ⟨e3, hSmallE, hLogBound9⟩ := valuation_delta_power_bound hap hg
  obtain ⟨hRelBound, hEpsT, hLogBound10⟩ := valuation_delta_error_bound hap hh (one_div_ne_zero hg)
  obtain ⟨hoLeOne, hSmall8⟩ := delta_seventh_power_estimate D hg
  obtain ⟨hScaledBound3, -⟩ := delta_seventh_power_estimate D hh
  have hDeltaSq2 := delta_square_estimate D hh (one_div_ne_zero hg)
  have hMemSpan : w (logDeriv2 D g) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := le_max_left _ _
  have hhAux3 : w (logDeriv2 D h) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := le_max_right _ _
  constructor
  · unfold halfSymbol
    rw [← add_div]
    apply hDivEq2
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * logDeriv2 D h - e2 * logDeriv2 D g + e3 * logDeriv2 D h + hRelBound * logDeriv2 D g := by
      rw [div_eq_mul_one_div h g, delta_error_estimate, delta_error_estimate,
        hLamBound2, hLogTwo3, hLogBound10, hLogBound9, hDeltaSq2, hSmall8, hoLeOne, hScaledBound3]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact hPointwise _ _ _ he1 hhAux3
    · exact hPointwise _ _ _ hESq hMemSpan
    · exact hPointwise _ _ _ hSmallE hhAux3
    · exact hPointwise _ _ _ hEpsT hMemSpan
  · unfold halfSymbol
    rw [← sub_div]
    apply hDivEq2
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * logDeriv2 D h := by
      rw [delta_error_estimate, delta_error_estimate, hLamBound2, hoLeOne]
      ring
    rw [key]
    exact hPointwise _ _ _ he1 le_rfl

theorem lt_of_pow_seven_lt_pow_seven {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem bound_of_alpha_le_mu_lt_one {α μ L T J x : Γ} (hab4 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (hIndexJ : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have hLBound : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt hab4 hμ
  have hMassFin : α * L < T := lt_of_le_of_lt (mul_le_mul_left hab4 L) hT
  have hT0 : 0 < T := lt_of_le_of_lt zero_le hT
  have hcLarge : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right hMassFin hLBound
      _ = L * T := mul_comm _ _
  have hCLogT : α * T ^ 2 < L * T := by
    have hKey18 : α * T < L := by
      apply lt_of_pow_seven_lt_pow_seven
      have h6 : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos hLBound 7) h6
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right hKey18 hT0
  have hCoeffBound3 : α * J ^ 2 < L * T := by
    apply lt_of_pow_seven_lt_pow_seven
    have hPowLt : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hab4 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le hIndexJ 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right hPowLt (pow_pos hLBound 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h hCoeffBound3
  · exact mono _ h hCLogT
  · exact mono _ h hcLarge


theorem small_mu_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hPair2 : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (logDeriv2 D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (hIndexJ : w (s 0 / s 3) * w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) < w (lam D s) * w (logDeriv2 D (s 0 / s 1)) := by
  have hNonzero := hSolution.ne
  set a := s 0 / s 3 with haDef
  set b := s 1 / s 3 with hbDef2
  have ha0 : a ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 3)
  have hNonneg6 : b ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hLamBound : lam D s = logDeriv2 D b := rfl
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := fun x => by
    unfold logDeriv2; rw [map_neg, neg_div_neg_eq]
  have hEvalEq6 : auxiliaryExpression D δ q (s ∘ swap 0 2) = quadraticSymbol D δ q (-b) (-a) := by
    unfold auxiliaryExpression
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, haDef, hbDef2]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have hab4 : w a ≤ w b := by
    rw [haDef, hbDef2, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hPair2 _
  have hμ : w b < 1 := by
    rw [hbDef2, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hTPos : 0 < w (logDeriv2 D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact hTPos.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [hLamBound] at hL hT hB hIndexJ ⊢
  have hsq := fun x => @bound_of_alpha_le_mu_lt_one (w a) (w b) (w (logDeriv2 D b)) (w (logDeriv2 D (s 0 / s 1)))
    (w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1))) x hab4 hμ hL hT hB hIndexJ
  have hOrderEq8 : w (logDeriv2 D a) ≤ w (logDeriv2 D (s 0 / s 1)) ∨ w (logDeriv2 D a) ≤ w (logDeriv2 D b) :=
    le_max_iff.1 (step_order_estimate D w s hSolution (h2s.trans h3s.symm)).1
  have hJ' : w (halfSymbol D δ (-b) (-a)) ≤ w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (halfSymbol D δ (-b) (-a)) ≤ w (logDeriv2 D (s 0 / s 1)) ∨ w (halfSymbol D δ (-b) (-a)) ≤ w (logDeriv2 D b) := by
    obtain ⟨hF, -⟩ := delta_step_estimate D w δ hap b a hNonneg6 ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [hbDef2, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [haDef, hbDef2]; field_simp [hNonzero 1, hNonzero 3]
    rw [e1, e2] at hF
    have hs : halfSymbol D δ (-b) (-a) = (halfSymbol D δ (-b) (-a) + halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) -
        halfSymbol D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (halfSymbol D δ (-b) (-a)) ≤ max (w (halfSymbol D δ (-b) (-a) + halfSymbol D δ (s 3 / s 1) (s 0 / s 1)))
        (w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (halfSymbol D δ (-b) (-a)) = w ((halfSymbol D δ (-b) (-a) + halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) -
            halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases hOrderEq8 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [hEvalEq6]
  unfold quadraticSymbol
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (hOrderEq8.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases hOrderEq8 with h | h
    · calc w a * (w (logDeriv2 D b) * w (logDeriv2 D a)) ≤ w a * (w (logDeriv2 D b) * w (logDeriv2 D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (logDeriv2 D b) * w (logDeriv2 D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) hTPos) (lt_of_le_of_lt hab4 hμ)
    · calc w a * (w (logDeriv2 D b) * w (logDeriv2 D a)) ≤ w a * w (logDeriv2 D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (logDeriv2 D b) * w (logDeriv2 D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem small_mu_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s)
    (h2 : w 2 < 1) (hPair2 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (logDeriv2 D (s 0 / s 1)))
    (hUpper : w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) < w (lam D s) * w (logDeriv2 D (s 0 / s 1))) :
    w (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 + logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) =
      w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) := by
  have hNonzero := hSolution.ne
  have hN : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have hab4 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hPair2 zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt hab4 hμ
  have hTPow5 : 0 < w (logDeriv2 D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, hTwoLe⟩ := step_order_estimate D w s hSolution (h2s.trans h3s.symm)
  have hKey18 : w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 3)) < w (logDeriv2 D (s 0 / s 1)) := by
    rcases max_choice (w (logDeriv2 D (s 0 / s 1))) (w (logDeriv2 D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left hTPow5 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (logDeriv2 D (s 1 / s 3)) :=
            mul_le_mul' hab4 hB1
        _ < _ := hT
  have h23 : w (logDeriv2 D (s 2 / s 3)) < w (logDeriv2 D (s 0 / s 1)) :=
    lt_of_le_of_lt hTwoLe (max_lt hKey18 hT)
  have hZeroOff : w (sumLogDerivRatios D s) = w (logDeriv2 D (s 0 / s 1)) := by
    unfold sumLogDerivRatios; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) = w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, hZeroOff]; rfl
  have hA : w (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [hNonzero 2, hNonzero 3]
    have hSqrtLe4 : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hNonzero 2))
    have hl : w (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) =
        w (lam D s) * w (logDeriv2 D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right hSqrtLe4]
    exact hUpper
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem small_mu_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (hAtZero : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ LocalConfiguration D w (permutePairing i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [permutePairing] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ hAtZero] at h'; exact lt_irrefl _ h'

theorem small_mu_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hPair2 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (logDeriv2 D (s 0 / s 1)))
    (hUpper : w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) < w (lam D s) * w (logDeriv2 D (s 0 / s 1)))
    (hq : ∀ E, IsAdmissibleAuxiliaryValue D w δ q s E → nu2 w s E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hRadius : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s) ^ 14) (hFourK : pairMaxRatio w s = w (s 1 / s 3))
    (hep : ArithmeticCore.DiophantineExamples.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have hNonzero := hSolution.ne
  by_cases hL : lam D s = 0
  · have : normalizedLogDerivRatio D s = 0 := by unfold normalizedLogDerivRatio; rw [hL, div_zero]
    rw [this]; simp
  have hN : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have hpBound : 0 < n746359 w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < n746359 w s :=
    lt_of_le_of_lt hPair2 h1
  have hE : IsAdmissibleAuxiliaryValue D w δ q s (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) :=
    Or.inr ⟨small_mu_product_bound D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have hValE2 := small_mu_pair_bound D w δ q s hSolution h2 hPair2 h1 h2s h3s hT hUpper
  have hUnit := hq _ hE
  rw [hRadius, hFourK, hep] at hUnit
  unfold nu2 at hUnit
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * logDeriv2 D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, hValE2]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * logDeriv2 D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * normalizedLogDerivRatio D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold normalizedLogDerivRatio
      rw [Fin.prod_univ_four]
      field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [hNonzero 1, hNonzero 3]
  rw [hP, hR] at hUnit
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (hNonzero 1) (hNonzero 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' hUnit
  have hMulLe33 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using hMulLe33

theorem small_mu_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hPair2 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (logDeriv2 D (s 0 / s 1)) ≤ max (w (hAConditions D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (logDeriv2 D ((s 0 + s 1) / s 3))))) := by
  have hs0 := hSolution.ne 0
  have hs1 := hSolution.ne 1
  have hAuxBound2 := hSolution.ne 3
  have hSum01Ne : s 0 + s 1 ≠ 0 := hSolution.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := hSolution.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 hAuxBound2
  have hNonneg6 : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero hSum01Ne hAuxBound2
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero hSum01Ne hs1
  have hFactor23 : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have hLogDerivRatio : logDeriv2 D (-s 1 / s 3) = lam D s := by
    unfold lam logDeriv2; rw [hU, map_neg, neg_div_neg_eq]
  have hDBound6 : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [hFactor23, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * logDeriv2 D (-s 1 / s 3) *
      (logDeriv2 D ((s 0 + s 1) / s 3) - logDeriv2 D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [hLogDerivRatio]; unfold lam logDeriv2; rw [hDBound6, hFactor23]
    exact key _ _ _ _ hc0 hx1
  have hOneAdd2 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 hAuxBound2
  have hValOneAddB : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [hOneAdd2, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hValOneAddB; exact zero_ne_one hValOneAddB
  have hH : hAConditions D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold hAConditions; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra hNonzero
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne hPair2 hNonzero)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have hCoeff2 : D (s 0 / s 1) = s 0 / s 1 * logDeriv2 D (s 0 / s 1) := by
    unfold logDeriv2; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have hYBound24 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (logDeriv2 D (s 0 / s 1)) := by
    rw [hCoeff2, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have hAux : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (hAConditions D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = hAConditions D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, hValOneAddB, one_pow, mul_one]
  have hqLower : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (halfSymbol D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (logDeriv2 D ((s 0 + s 1) / s 3))) := by
    have h := (delta_step_estimate D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 hNonneg6).2
    rw [← sub_add_cancel (halfSymbol D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have hEvalEq6 : w (quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (logDeriv2 D ((s 0 + s 1) / s 3)))) := by
    unfold quadraticSymbol
    rw [hLogDerivRatio, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (logDeriv2 D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (hqLower _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (hqLower _ hNonneg6) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← hYBound24]
  refine hAux.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl hEvalEq6

theorem small_mu_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hPair2 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have hNonzero := hSolution.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [hNonzero 1, hNonzero 3]
  have hCoeff2 : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam logDeriv2; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have hDAux5 : D (s 0 / s 1) = s 0 / s 1 * logDeriv2 D (s 0 / s 1) := by
    unfold logDeriv2; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have hDBound6 : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * logDeriv2 D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, hCoeff2, ← hDAux5]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hPair2 zero_le
  rw [hDBound6]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (logDeriv2 D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (logDeriv2 D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)) := by rw [one_mul]

theorem small_mu_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hPair2 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : ArithmeticCore.DiophantineExamples.o153732 D w s < ArithmeticCore.DiophantineExamples.f670928 D w s)
    (hRadius : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.f670928 D w s) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / n746359 w s) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w s ^ 2 / pairMaxRatio w s ^ 5) ^ 7 < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hq : ∀ E, IsAdmissibleAuxiliaryValue D w δ q s E → nu2 w s E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hFourK : pairMaxRatio w s = w (s 1 / s 3)) (hep : ArithmeticCore.DiophantineExamples.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * scaledPairSumHalfSymbol D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (hAConditions D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have hNonzero := hSolution.ne
  have hA : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hNonzero 1) (hNonzero 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * n746359 w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hApproxDist : LocalConfiguration D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s = w (s 1 / s 3) ^ 2 * n746359 w s ^ 7 * w (scaledPairSumHalfSymbol D δ s) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_pos hApproxDist, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * n746359 w s ^ 2 * w (scaledPairSumHalfSymbol D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * n746359 w s ^ 2 * w (scaledPairSumHalfSymbol D δ s) ^ 2
        = (w (s 1 / s 3) * n746359 w s * w (scaledPairSumHalfSymbol D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have hTotalRadiusEq3 : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [hRadius, hFourK, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * n746359 w s ^ 7 * w (scaledPairSumHalfSymbol D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * n746359 w s ^ 2 * w (scaledPairSumHalfSymbol D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (hAConditions D δ q s / s 0) (Or.inl ⟨hApproxDist, rfl⟩)
    have hUnit : nu2 w s (hAConditions D δ q s / s 0) = (w (hAConditions D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold nu2
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [hUnit, hTotalRadiusEq3] at hE
    have hEPrime : (w (hAConditions D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hEPrime
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [hFourK, hep, hTotalRadiusEq3] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / n746359 w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have hMulLe33 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at hMulLe33

theorem combine_mu_theta_height_bounds (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (hLBound : L ≠ 0) (hTLe4 : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (hIndexJ : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (hLe17 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 hLBound
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right hLe17 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have hBetaLe : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (hLe17.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have hTPow5 : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 hIndexJ with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp hTPow5)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt hTLe4)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have hAux30 : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 hIndexJ with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := hAux30.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp hTPow5) hBetaLe
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := hAux30
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem mu_theta_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hPair2 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (logDeriv2 D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (logDeriv2 D (s 0 / s 1)) ≤ max (w (hAConditions D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (logDeriv2 D ((s 0 + s 1) / s 3))))))
    (hIndexJ : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (hAConditions D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * scaledPairSumHalfSymbol D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (hLe17 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have hNonzero := hSolution.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hNonzero i)
  have hs1 : s 1 ≠ 0 := hNonzero 1
  have hAuxBound2 : s 3 ≠ 0 := hNonzero 3
  have hLamBound : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm hPair2
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 hAuxBound2)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < n746359 w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hTLe4 : w (logDeriv2 D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (logDeriv2 D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (hSolution.off 0 1 (by decide)) hAuxBound2
    have e : (s 0 + s 1) / s 3 * logDeriv2 D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold logDeriv2
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact hIndexJ
  have hLogQ3 : w ((s 0 + s 1) / s 3) ^ 2 * w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * scaledPairSumHalfSymbol D δ s / lam D s =
        (s 0 + s 1) / s 3 * halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold scaledPairSumHalfSymbol
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) = w (logDeriv2 D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, normalizedLogDerivRatio, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact combine_mu_theta_height_bounds _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL hTLe4 hI hJ' hK hβ hLogQ3 hLe17



theorem mu_theta_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hPair2 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : ArithmeticCore.DiophantineExamples.o153732 D w s < pairMaxRatio w s ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w s) :
    w (logDeriv2 D (s 0 / s 1)) < w (lam D s) := by
  have hNonzero := hSolution.ne
  obtain ⟨hFourK, -, hValRatio, -⟩ := small_step_coordinate_bound D w s hSolution h2 hPair2 h2s h3s
  obtain ⟨hep, -, -⟩ := small_step_power_bound D w s hSolution h2 hPair2 h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have hLe01 : pp D w s 0 1 ≤ ArithmeticCore.DiophantineExamples.o153732 D w s := le_max_left _ _
  have h := lt_of_le_of_lt hLe01 hnn
  rw [hValRatio, hFourK, hep, hα] at h
  have hA : 0 < n746359 w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (hNonzero 1) (hNonzero 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (logDeriv2 D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact lt_of_pow_seven_lt_pow_seven (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem closed_char_zero_height_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hS : RadiusProperties) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (σ : Perm (Fin 4)) (hSetAux : ActiveKeysBounded D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ τ) E → nu2 w (u ∘ τ) E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) ∧ ActiveKeysBounded D w δ q (u ∘ σ) ∧
    (∀ E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E → nu2 w (u ∘ σ) E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ)) ∧
    ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.f670928 D w u ∧ n746359 w (u ∘ σ) = n746359 w u := by
  have hR : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨step_pair_estimate hu σ, fun τ E hE => ?_, fun E hE => ?_,
    step_max_estimate D w u σ, valuation_vector_height_bound w u σ⟩
  · rw [hR]; exact hSetAux (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem mu_theta_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (b : Fin 4 → F)
    (hb : b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ ArithmeticCore.DiophantineExamples.o153732 D w b = ArithmeticCore.DiophantineExamples.o153732 D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (reindex_eq_ordered_or_swapped w u)) := by
  obtain ⟨π, hπ, hPair01, hPair23⟩ := valuation_vector_error_bound w u
  obtain ⟨hQuad, hSum23Lt, hLe01, hLe23⟩ := valuation_vector_step_bound w u
  have hOLtF : ArithmeticCore.DiophantineExamples.o153732 D w (reindex_eq_ordered_or_swapped w u) = ArithmeticCore.DiophantineExamples.o153732 D w u := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    rw [hπ, step_power_estimate, step_power_estimate]
    rcases hPair01 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hPair23 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, step_ratio_estimate D w u 1 0,
        step_ratio_estimate D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hPair01Aux : reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1 = u 0 + u 1 := by
    rcases hQuad with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have hSum23Eq : reindex_eq_ordered_or_swapped w u 2 + reindex_eq_ordered_or_swapped w u 3 = u 2 + u 3 := by
    rcases hSum23Lt with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, hOLtF, hLe01, ?_, rfl⟩
    rw [hSum23Eq, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have hMaxSwap : swapPairs3 (reindex_eq_ordered_or_swapped w u) = reindex_eq_ordered_or_swapped w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have hNonzero := (step_pair_estimate hu π).ne
    rw [← hπ] at hNonzero
    refine ⟨π * ρ, by rw [hMaxSwap, hπ]; rfl, ?_, hLe23, ?_, ?_⟩
    · have hValInv : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, e3⟩ := hValInv
      rw [hMaxSwap, ← hOLtF]
      unfold ArithmeticCore.DiophantineExamples.o153732
      rw [step_power_estimate, step_power_estimate, e0, e1, e2,                           e3]
      exact max_comm _ _
    · show w (reindex_eq_ordered_or_swapped w u 0 + reindex_eq_ordered_or_swapped w u 1) = _
      rw [hPair01Aux]
    · rw [estimates_imply_dimension_bound.erased_product_estimate D _ (hNonzero 1) (hNonzero 3), Valuation.map_neg]

theorem closed_char_zero_approximation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (hS : RadiusProperties) (hTi : StrictPairingGapEstimates) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (hfr : QuadraticCorrectionBounds w δ q) (hReduced13 : ActiveKeysBounded D w δ q s) (hOLtF : ArithmeticCore.DiophantineExamples.o153732 D w s < ArithmeticCore.DiophantineExamples.f670928 D w s)
    (hq2 : ∀ E, IsAdmissibleAuxiliaryValue D w δ q s E → nu2 w s E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hPair2 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * scaledPairSumHalfSymbol D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (hLe17 : Θ ≤ w (s 1 / s 3)) (hThetaSq : Θ < 1) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have hNonzero := hSolution.ne
  obtain ⟨hT1, hUpperBound, hTCube⟩ := hTi K F D s hSolution w δ q h2 hap hfr hReduced13 hOLtF
  obtain ⟨hep, hFourK, hB⟩ := small_step_power_bound D w s hSolution h2 hPair2 h2s h3s hT1
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have hApproxDist : LocalConfiguration D w s := ⟨hOLtF, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := hTCube hApproxDist
    obtain ⟨hK1, hK2⟩ := small_mu_error_bound D w δ q s hSolution h2 hPair2 h2s h3s
      hcan hOLtF hR hlast hq2 hFourK hep hL Θ hΘ
    have hI := small_mu_power_bound D w δ q hap hfr s hSolution h2 hPair2 h2s h3s hcan
    have hIndexJ := small_mu_height_bound D w s hSolution h2 hPair2 h2s h3s hcan
    have hT := mu_theta_height_estimate D w s hSolution h2 hPair2 h2s h3s hcan hT1
    exact mu_theta_coordinate_estimate D w δ q s hSolution h2 hPair2 h2s h3s hcan hL hT hI hIndexJ Θ hK1 hK2 hΘ hLe17
  · subst hΘ
    have h1 : w (s 1) < n746359 w s := by
      have hA : 0 < n746359 w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 3))
      have := hThetaSq
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (logDeriv2 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (step_coordinate_estimate D w s hPair2 hNonzero hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have hApproxDist : ¬ LocalConfiguration D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := hUpperBound hApproxDist
      have hz := (hS K F D s hSolution w δ q h2 hap hfr).2.2 hOLtF
      have hIndexJ := small_step_height_bound D w δ s hSolution h2 hPair2 h1 h2s h3s hApproxDist hz hR hFourK hep hL
      have hOff2 := small_mu_coordinate_bound D w δ q hap hfr s hSolution h2 hPair2 h1 h2s h3s hT hB hIndexJ
      exact le_trans (small_mu_ratio_bound D w δ q s hSolution h2 hPair2 h1 h2s h3s hcan hT hOff2 hq2 hR hFourK
        hep) (le_max_left _ _)


theorem approximable_family_of_mu_bound : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b →
      w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb hEstimate5
  obtain ⟨hsum, hPowLe2⟩ := approximable_family_of_square_bound hG K F D u hu w δ q L Θ h
  obtain ⟨hLe17, hΘ⟩ := hPowLe2 b hb hEstimate5
  obtain ⟨h2, hap, hfr, hSetAux, hq, hnn, hL, hLBound, -, -, -, -, hThetaSq⟩ := h
  have hS : RadiusProperties := hG.1.2.1
  have hTi : StrictPairingGapEstimates := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, hOLe, hb01, hVal23Eq, hLamCoeffAux⟩ := mu_theta_approximation_estimate D w u hu b hb
  subst hσ
  obtain ⟨hBasic3, hSecond12, hqb, hMaxAux3, hBlockNorm⟩ :=
    closed_char_zero_height_estimate D w δ q u hu hS h2 hap hfr σ hSetAux hq
  have h2b : w ((u ∘ σ) 2) = n746359 w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [hVal23Eq, Valuation.map_neg, hEstimate5, hBlockNorm]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, hEstimate5]
  have hOLtF : ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) := by rw [hOLe, hMaxAux3]; exact hnn
  exact closed_char_zero_approximation D w δ q (u ∘ σ) hBasic3 hS hTi h2 hap hfr hSecond12 hOLtF hqb hb01 h2b hEstimate5
    (by rw [hLamCoeffAux, hL]; exact hLBound) Θ hΘ hLe17 hThetaSq

theorem valuation_delta_scale_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, estimates_imply_dimension_bound.valuation_delta_bound h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (estimates_imply_dimension_bound.valuation_delta_product_bound h)

theorem scaled_delta_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (halfSymbol D δ g (-x) - halfSymbol D δ g x) ≤ w (logDeriv2 D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => hWeightAux4 (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : halfSymbol D δ g (-x) - halfSymbol D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * logDeriv2 D g / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4), map_mul, mul_comm (w (logDeriv2 D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (valuation_delta_scale_bound h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem scaled_delta_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (r * k) k - halfSymbol D δ r k) ≤ w (logDeriv2 D k) := by
  have hm := estimates_imply_dimension_bound.delta_pair_estimate D h hr hk hk
  rw [estimates_imply_dimension_bound.delta_ratio_estimate, sub_zero] at hm
  have e : halfSymbol D δ (r * k) k - halfSymbol D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold halfSymbol; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4), mul_comm (w (logDeriv2 D k))]
  exact hm

theorem scaled_delta_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticCorrectionBounds w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ g k) ^ 2 ≤ max (w (quadraticSymbol D δ q g k)) (max (w (logDeriv2 D g)) (w (logDeriv2 D k)) ^ 2) := by
  have hqLower : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : halfSymbol D δ g k ^ 2 = quadraticSymbol D δ q g k - (q g / g ^ 2 * logDeriv2 D k ^ 2 +
      q k / k ^ 2 * logDeriv2 D g ^ 2 + logDeriv2 D g * logDeriv2 D k) := by
    unfold quadraticSymbol; ring
  have hM1 : w (logDeriv2 D g) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D k)) := le_max_left _ _
  have hM2 : w (logDeriv2 D k) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hqLower g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hqLower k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem scaled_delta_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : IsApproximateDerivation2 2 w δ)
    (hfr : QuadraticCorrectionBounds w δ q) (hWeightAux4 : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (halfSymbol D δ r x) ^ 2 ≤ max (w (quadraticSymbol D δ q (r * -x) (-x)))
      (max (w (logDeriv2 D r)) (w (logDeriv2 D x)) ^ 2) := by
  set M := max (w (logDeriv2 D r)) (w (logDeriv2 D x)) with hMDef
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : logDeriv2 D (-x) = logDeriv2 D x := by unfold logDeriv2; rw [map_neg, neg_div_neg_eq]
  have hf := scaled_delta_power_bound D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (logDeriv2 D (r * -x))) (w (logDeriv2 D (-x))) ≤ M := by
    rw [estimates_imply_dimension_bound.delta_coordinate_estimate D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have hFactorEq2 := scaled_delta_product_bound D h hWeightAux4 hr hnx
  rw [hom] at hFactorEq2
  have hIdentity5 := scaled_delta_coordinate_bound D h hWeightAux4 hr hx
  have e : halfSymbol D δ r x = halfSymbol D δ (r * -x) (-x) - (halfSymbol D δ (r * -x) (-x) - halfSymbol D δ r (-x)) -
      (halfSymbol D δ r (-x) - halfSymbol D δ r x) := by ring
  have h1 : w (halfSymbol D δ r x) ≤ max (w (halfSymbol D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (hFactorEq2.trans (le_max_right _ _))
    · exact le_max_of_le_right (hIdentity5.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem scaled_delta_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : logDeriv2 D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * halfSymbol D δ x ((1 + r) * x) / logDeriv2 D x) ^ 2 = Θ * w x) :
    w (halfSymbol D δ r x) ≤ w (logDeriv2 D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => hWeightAux4 (by rw [e, map_zero])
  have hLogAux : w (logDeriv2 D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (logDeriv2 D x) with hlDef
  set J := w (halfSymbol D δ x ((1 + r) * x)) with hJDef2
  set g := w (1 + r) with hgDef
  have secondStandardForm : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hLogAux)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [secondStandardForm, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * logDeriv2 D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol logDeriv2
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (estimates_imply_dimension_bound.valuation_delta_product_bound h)
  have e2 := estimates_imply_dimension_bound.delta_pair_estimate D h hg hx hx
  rw [estimates_imply_dimension_bound.delta_ratio_estimate, sub_zero] at e2
  have e3 : symbol D δ ((1 + r) * x) x = -(2 * halfSymbol D δ x ((1 + r) * x)) := by
    rw [estimates_imply_dimension_bound.delta_difference_estimate D δ ((1 + r) * x) x]
    unfold halfSymbol
    rw [mul_div_cancel₀ _ h2]
  have hEstimate12 : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * halfSymbol D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * logDeriv2 D x := by
    rw [e1, ← e3]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have hRelBound : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← hRelBound, hEstimate12]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold halfSymbol
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hWeightAux4), mul_comm]
  exact hS

theorem bound_of_scaled_j_estimate {a J l t H two : Γ} (hl : l ≠ 0)
    (hIndexJ : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have hLowerBound : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 hIndexJ with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ hLowerBound]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have hJLog : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 hJLog with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem valuation_scalar_power_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (hFLe3 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (hFLe3 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w hFLe3 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (hFLe3 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * hFLe3 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem valuation_tuple_scaled_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), reindex_eq_ordered_or_swapped w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold reindex_eq_ordered_or_swapped; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_vector, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem valuation_tuple_scaled_power {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold reindex_eq_ordered_or_swapped
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (reindex_eq_ordered_or_swapped w u 2) ≤ w (reindex_eq_ordered_or_swapped w u 3)
    unfold reindex_eq_ordered_or_swapped
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem scaled_product_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (reindex_eq_ordered_or_swapped w u)) = L) : ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := valuation_tuple_scaled_product w u (reindex_eq_ordered_or_swapped w u) (by simp)
  have hs : ∀ i, reindex_eq_ordered_or_swapped w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (logDeriv2 D (reindex_eq_ordered_or_swapped w u 3 / reindex_eq_ordered_or_swapped w u 1)) = w (logDeriv2 D (reindex_eq_ordered_or_swapped w u 1 / reindex_eq_ordered_or_swapped w u 3))
    rw [← inv_div, estimates_imply_dimension_bound.delta_dimension_estimate D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem scaled_power_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem valuation_scalar_scale_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem combine_small_theta_error_bounds {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (hThetaPos : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 hThetaPos)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have hLowerBound : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ hLowerBound]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem contracting_product_bound {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem height_bound_of_global_estimate (hG : degreeBounded) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : approximationTestSet D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)]) (h3 : w (b 3) = n746359 w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * normalizedHalfSymbol D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have hPowLe2 := (approximable_family_of_square_bound hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, hUnit, -, hL, hLBound, -, hRadius, hThetaPos, -, hThetaOne⟩ := id h
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe2
  obtain ⟨τ, hτ⟩ := valuation_tuple_scaled_product w u b hb
  have hbNeZero : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hProd2 := valuation_tuple_scaled_power w u b hb
  have hLamBound := scaled_product_coordinate_bound D w u hu.ne L hL b hb
  have hLogAux : w (logDeriv2 D (b 1 / b 3)) = L := hLamBound
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hbNeZero 1) (hbNeZero 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (hbNeZero 0) (hbNeZero 1)
  rw [if_neg hc] at hPowLe2
  have hμ := hPowLe2.2
  have hb3Ne : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hbNeZero 3)
  have hb13 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ hThetaOne
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 hb3Ne)] at this
  have hPair2 : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le hProd2 le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply estimates_imply_dimension_bound.valuation_pair_max_bound w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, hPair2]
    exact hb13
  have hb02 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt hProd2 hb13
  have hb12 : w (b 1) < w (b 2) := h23 ▸ hb13
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with hcEq
  set v := b ∘ ⇑c with hvDef
  have hNz2 : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have hVSpec3 : v 2 = b 1 := rfl
  have hVal : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, hvDef, hτ]; rfl
  have hApproxDist : ∀ i, ¬ LocalConfiguration D w (permutePairing i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left hb02] at h1
      exact absurd (h1.trans hb02) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left hb12] at h1
      exact absurd (h1.trans hb12) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, hPair2]
        at h2
      exact absurd (lt_of_le_of_lt hProd2 h2) (lt_irrefl _)
  have hDistBound : w (v 0) = n746359 w v := by
    rw [hNz2, hvDef, estimates_imply_dimension_bound.valuation_vector_permutation_bound w b c c.surjective, ← h3, h23]
  have hIs : IsAdmissibleAuxiliaryValue D w δ q v (auxiliaryExpression D δ q v / v 0) := Or.inr ⟨hApproxDist, Or.inl ⟨hDistBound, rfl⟩⟩
  have hn := hUnit (τ * c) (auxiliaryExpression D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, hRadius] at hn
  unfold nu2 auxiliaryExpression at hn
  rw [Fin.prod_univ_four, hNz2, hv1, hVSpec3, hVal, valuation_scalar_power_bound w b hbNeZero _ h23, hμ] at hn
  set H := w (quadraticSymbol D δ q (-b 0 / b 3) (-b 1 / b 3)) with hHDef
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 hThetaPos))).1 hn'
  have hj := scaled_delta_height_bound D hap hfr hWeightAux4 hr hx
  have hFactorEq2 : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [hbNeZero 1]
  rw [hFactorEq2, ← neg_div] at hj
  have hα : w (logDeriv2 D (b 0 / b 1)) = w (normalizedLogDerivRatio D b) * L := by
    unfold normalizedLogDerivRatio; rw [map_div₀, hLamBound, div_mul_cancel₀ _ hLBound]
  have hM : max (w (logDeriv2 D (b 0 / b 1))) (w (logDeriv2 D (b 1 / b 3))) ≤ L * max 1 (w (normalizedLogDerivRatio D b)) := by
    have hl' : w (logDeriv2 D (b 1 / b 3)) = L := hLamBound
    rw [hα, hl', mul_comm (w (normalizedLogDerivRatio D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have hIndexJ : (w (normalizedHalfSymbol D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (normalizedLogDerivRatio D b))) ^ 2) := by
    have e : w (normalizedHalfSymbol D δ b) * L = w (halfSymbol D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold normalizedHalfSymbol; rw [map_div₀, hLamBound, div_mul_cancel₀ _ hLBound]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have hA7 : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hbNeZero 1))]; exact hProd2
  rw [map_mul, map_pow, map_pow]
  by_cases htLower : 1 < w (normalizedLogDerivRatio D b)
  swap
  ·
    have e : max 1 (w (normalizedLogDerivRatio D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 htLower), max_eq_left zero_le']
    rw [e] at hIndexJ
    have hT0 : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact bound_of_scaled_j_estimate hLBound hIndexJ hH hT0
  have hFamily : L < w (logDeriv2 D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (normalizedLogDerivRatio D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hLBound)).2 htLower
  have hNeZero27 : w (logDeriv2 D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hFamily)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [hbNeZero 1, hbNeZero 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have hCoeff2 : D (b 1 / b 3) = logDeriv2 D (b 1 / b 3) * (b 1 / b 3) := by
    unfold logDeriv2; rw [div_mul_cancel₀ _ hx]
  have hDAux5 : D (b 0 / b 1) = logDeriv2 D (b 0 / b 1) * (b 0 / b 1) := by
    unfold logDeriv2; rw [div_mul_cancel₀ _ hr]
  have hDEq2 : D (b 2 / b 3) = -(logDeriv2 D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (logDeriv2 D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (logDeriv2 D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, hCoeff2, hDAux5]
    simp only [smul_eq_mul]
    ring
  have hValEq23_2 : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self hb3Ne]
  have hTheta17 : w (b 1 / b 3) = Θ := hμ
  have hThetaLe11 : Θ ≤ 1 := hThetaOne.le
  have hβ : w (logDeriv2 D (b 2 / b 3)) < w (logDeriv2 D (b 0 / b 1)) := by
    have hxl : w (logDeriv2 D (b 1 / b 3) * (b 1 / b 3)) < w (logDeriv2 D (b 0 / b 1)) := by
      rw [map_mul, hLogAux, hTheta17]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hThetaLe11) hFamily
    have eβ : w (logDeriv2 D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold logDeriv2; rw [map_div₀, hValEq23_2, div_one]
    rw [eβ, hDEq2]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hA7) hxl
      · rw [map_mul, map_mul, hTheta17]
        exact contracting_product_bound hA7 hThetaOne hNeZero27
  have hZeroOff : w (sumLogDerivRatios D b) = w (logDeriv2 D (b 0 / b 1)) := by
    unfold sumLogDerivRatios; exact w.map_add_eq_of_lt_left hβ
  have hAllCoords : ∀ i, ¬ LocalConfiguration D w (permutePairing i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right hb02] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ hb02)] at h1
      exact lt_irrefl _ h1
  set X := auxiliaryExpression D δ q (b ∘ swap 0 2) with hLiftEq
  have hwX : w X = H := by
    rw [hLiftEq, hHDef]
    unfold auxiliaryExpression
    rw [scaled_power_height_bound]
    rfl
  set E' := b 0 * X / b 2 + logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b with hEDef8
  have hAdmissible33 : IsAdmissibleAuxiliaryValue D w δ q b (b 0 * X / b 2 ^ 2 + logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b / b 2) :=
    Or.inr ⟨hAllCoords, Or.inr ⟨h3 ▸ lt_of_le_of_lt hProd2 hb13, h23.trans h3, h3, rfl⟩⟩
  have hn2 := hUnit τ _ (by rw [← hτ]; exact hAdmissible33)
  rw [← hτ, hRadius] at hn2
  have hE5 : b 0 * X / b 2 ^ 2 + logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b / b 2 = E' / b 2 := by
    rw [hEDef8]; field_simp [hbNeZero 2]; try ring
  unfold nu2 at hn2
  rw [hE5, Fin.prod_univ_four, valuation_scalar_scale_bound w b hbNeZero _ h23, hTheta17] at hn2
  have hsplit : w (normalizedLogDerivRatio D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b = E' - b 0 * X / b 2 := by rw [hEDef8]; ring
    have e2 : w (logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b) = w (normalizedLogDerivRatio D b) * L ^ 2 := by
      rw [map_mul, hZeroOff, hα, hLogAux, sq]; ac_rfl
    have e3 : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [hbNeZero 1, hbNeZero 2, hbNeZero 3]
        try ring
      have hEstimate12 : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self hb3Ne]
      rw [e, map_mul, map_mul, map_mul, hEstimate12, mul_one, hTheta17, hwX]
    rw [← e2, e1, ← e3]
    exact w.map_sub _ _
  have hTPowSevenBound := combine_small_theta_error_bounds hA7 hThetaLe11 hThetaPos hLBound hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (normalizedLogDerivRatio D b) ^ 14 ≤ w 2 ^ 7 := by
    have hPowSeven3 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (normalizedLogDerivRatio D b) ^ 14 = (w (b 0 / b 1) * w (normalizedLogDerivRatio D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' hTPowSevenBound 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl hPowSeven3
      _ = w 2 ^ 7 := mul_one _
  exact bound_of_scaled_j_estimate hLBound hIndexJ hH hT

theorem approximable_family_of_height_bound : degreeBounded → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], w (b 3) = n746359 w b →
      w ((b 0 / b 1) ^ 2 * normalizedHalfSymbol D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hPowLe2 := (approximable_family_of_square_bound hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := approximable_family_of_mu_bound hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, hUnit, -, hL, hLBound, -, hRadius, hThetaPos, -, hThetaSq⟩ := id h
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe2
  obtain ⟨τ, hτ⟩ := valuation_tuple_scaled_product w u b hb
  have hbNeZero : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have hProd2 := valuation_tuple_scaled_power w u b hb
  have hb1 := hbNeZero 1
  have hBBound := hbNeZero 3
  have hLamBound := scaled_product_coordinate_bound D w u hu.ne L hL b hb
  have hl : logDeriv2 D (b 1 / b 3) ≠ 0 := fun e => hLBound (by rw [← hLamBound]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hbNeZero 1) (hbNeZero 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (hbNeZero 0) (hbNeZero 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at hPowLe2
    refine estimates_imply_dimension_bound.valuation_algebra_estimate b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (hbNeZero 1), add_comm]]
      exact div_ne_zero hoff (hbNeZero 1)
    have hRelBound : b 1 * scaledPairSumHalfSymbol D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        halfSymbol D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / logDeriv2 D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold scaledPairSumHalfSymbol lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, estimates_imply_dimension_bound.valuation_pair_max_bound w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (hbNeZero 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (hbNeZero 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (hbNeZero 1))]
      exact hc.le
    have hj := scaled_delta_error_bound D hap hWeightAux4 hr hx hg hl hr1 hg1 hPowLe2.1 (hRelBound ▸ hPowLe2.2)
    unfold normalizedHalfSymbol lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact height_bound_of_global_estimate hG hu h hb h3 hc

theorem approximation_of_global_estimate (hG : degreeBounded) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : approximationTestSet D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, hPowLe2⟩ := approximable_family_of_square_bound hG K F D u hu w δ q L Θ h
  have h2 := approximable_family_of_step_bound hG K F D u hu w δ q L Θ h
  have h3 := approximable_family_of_mu_bound hG K F D u hu w δ q L Θ h
  have h4 := approximable_family_of_height_bound hG K F D u hu w δ q L Θ h
  have imported_bound_spec : ∀ b ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)], LocalRadiusBounds D w δ b Θ := fun b hb hEstimate5 =>
    ⟨(hPowLe2 b hb hEstimate5).1, h2 b hb hEstimate5, h3 b hb hEstimate5, h4 b hb hEstimate5, (hPowLe2 b hb hEstimate5).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, imported_bound_spec _ (by simp), imported_bound_spec _ (by simp)⟩

theorem parameter_bound_of_estimates (hG : degreeBounded) (hQ : EmptyIndexAndAuxiliaryBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hApprox : AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (hz : ∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ secondaryOrder L = 0 ∧ ∀ y, (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u)) = L := by
  have hI := estimates_imply_agreement_bound hG hQ K F D u hu hApprox B hB C hz
  have hIndexJ := estimates_imply_order_bound hG hQ K F D u hu hApprox B hB C hz
  have hNonzero : ∀ y, lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, hqPos2⟩ := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hApprox B hB C y).1
    have hLow4 := ((estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hApprox B hB C y).2 q0 hqPos2).1
    have hOff2 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
    have hH := approximable_family_of_power_bound hG K F D u hu (C.S y).projectedUnitValuation (C.S y).δ0 q0 hOff2 (C.S y).alpha_grade_zero_projection hqPos2 hLow4 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := product_order_sum_bound C (fun y => lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) hNonzero
    (fun y d hd => hIndexJ y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S C.root).projectedUnitValuation u)),
    (Valuation.ne_zero_iff _).mpr (hNonzero C.root), (C.S C.root).real2 _, fun y => ?_⟩
  have hc : (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) =
      (C.S C.root).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S C.root).projectedUnitValuation u)) :=
    value_comparison_of_dim_le _ _ ((Valuation.ne_zero_iff _).mpr (hNonzero y))
      ((Valuation.ne_zero_iff _).mpr (hNonzero C.root)) (hK y).1
      (((C.S y).real2 _).trans ((C.S C.root).real2 _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact value_comparison_of_dim_le _ _ ((Valuation.ne_zero_iff _).mpr (hNonzero y))
    ((Valuation.ne_zero_iff _).mpr (hNonzero y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).real2 _).symm)

theorem estimates_imply_scaled_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, ArithmeticCore.DiophantineExamples.o153732 D (C.S x).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S x).projectedUnitValuation u → ∀ y,
      ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C x hx y
  have hStep17 : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact fine_coordinates_of_estimates hG hQ hCompat6 hApprox hB C b e' (fine_coordinates_uniform_bound hCompat6.ne C hE (ha.2 e))
  have hCont5 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.o153732 D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact hStep17 _ _ hbc ih
  have hInvSmul : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : ArithmeticCore.DiophantineExamples.o153732 D (C.S x).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S x).projectedUnitValuation u ∧
      ∀ e, ArithmeticCore.DiophantineExamples.o153732 D ((C.S x).w e) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := fine_coordinates_height_bound (C.S x) e hCompat6.ne 1 (by simpa using hx)
    simpa using this
  have hPBound := hCont5 x C.root (hInvSmul x (C.conn x)) hPx
  exact hCont5 C.root y (C.conn y) hPBound

theorem estimates_imply_height_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → secondaryOrder L = 0 → (∀ y, (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ secondaryOrder X = 0 ∧ X < L ^ 98 ∧ ∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hz L hL hPointwise3 hvProp
  have hQ' := hQ K F D u hCompat6 hApprox B hB C
  obtain ⟨X, hXSpec⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.localSpec C.root
  obtain ⟨d⟩ := estimates_imply_dimension_bound.exists_coordinate_over_closed_field (C.S C.root) hBt.1
  have hBA := estimates_imply_dimension_bound.estimates_imply_coordinate_bound hG hQ K F D u hCompat6 hApprox B hB C C.root d
  have hX : X ≠ 0 := by rw [← hXSpec C.root]; exact hBA.2
  have hXZero : secondaryOrder X = 0 := by
    have hodd : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← hXSpec C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, hXZero, ?_, hXSpec⟩
  have htwo := estimates_imply_dimension_bound.coordinate_max_order_zero (C.S C.root) d
  have hOff2 : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hCompat6 hApprox B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := approximable_family_of_power_bound hG K F D u hCompat6 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hOff2 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u hCompat6 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hOff2 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(hvProp C.root).2 d] at hep
  have hsAux7 := (valuation_tuple_approximation_bound ((C.S C.root).w d) u (hCompat6.ne 0)).1
  rw [← hXSpec C.root, ← hBA.1]
  have hLSeven : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have hPow98 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : LocalConfiguration D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← hPow98]
    set s := pairMaxRatio ((C.S C.root).w d) u
    set e := ArithmeticCore.DiophantineExamples.f670928 D ((C.S C.root).w d) u
    have hse : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact mul_lt_mul_left_of_ne_zero3 (pow_ne_zero 6 hse) (pow_succ_lt_pow_succ hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← hPow98, hep]
    set s := pairMaxRatio ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 hLSeven) hs1
    have := pow_succ_lt_pow_succ h1 13
    exact this

theorem estimates_imply_parameter_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → secondaryOrder L = 0 → (∀ y, (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ < 1 ∧ ∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hz L hL hPointwise3 hvProp
  obtain ⟨X, hX, hXZero, hXLt, hXSpec⟩ := estimates_imply_height_bound hG hQ K F D u hCompat6 hApprox B hB C hz L hL hPointwise3 hvProp
  obtain ⟨Θ, hΘ, hTheta5, hCubeBound2, -⟩ := compare_powers_of_zero_order hX hL hXZero hPointwise3
  refine ⟨Θ, hΘ, hTheta5, ?_, fun y => by rw [hXSpec y, hCubeBound2]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [hCubeBound2]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd hXLt (not_lt.2 h2)

theorem bound_of_pow_seven_le_theta_four {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem bound_of_sq_eq_theta_mul_sq {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem scaled_bound_of_pow_fourteen_le {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem combine_theta_power_bounds {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem theta_four_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol
  rw [square_max_product_estimate D δ g h]
  ring

theorem theta_four_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : QuadraticCorrectionBounds w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hqLe4 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have paired_bounds_of_height_and_growth : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have hWeightIdentity : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have scaleOfGrowthBound : w (logDeriv2 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have rowJet : w (logDeriv2 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold quadraticSymbol
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hWeightIdentity 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (logDeriv2 D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' hqLe4 (by rw [sq]; exact mul_le_mul' rowJet rowJet)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (logDeriv2 D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' paired_bounds_of_height_and_growth (by rw [sq]; exact mul_le_mul' scaleOfGrowthBound scaleOfGrowthBound)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' scaleOfGrowthBound rowJet

theorem theta_four_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (hWeightAux4 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (1 / x) k) ≤ max (w (halfSymbol D δ x k)) (w (logDeriv2 D k)) := by
  have a := error_ratio_estimate D auxiliary_bound_of_function_estimate hWeightAux4 hx hk
  have e : halfSymbol D δ (1 / x) k = (halfSymbol D δ x k + halfSymbol D δ (1 / x) k) - halfSymbol D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem valuation_pair_product_bound {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem valuation_pair_difference_bound2 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact valuation_pair_product_bound ha (by rw [Valuation.map_neg]; exact hb)

theorem mul_max_pow_le_of_bounds {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem scaled_max_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    sumLogDerivRatios D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        logDeriv2 D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * logDeriv2 D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have hSum013NeZero : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold sumLogDerivRatios
  rw [estimates_imply_dimension_bound.local_difference_estimate D h0 h1, estimates_imply_dimension_bound.local_difference_estimate D h2 h3,
    estimates_imply_dimension_bound.local_difference_estimate D hs0 h3, neg_div, square_max_pair_estimate,
    estimates_imply_dimension_bound.local_difference_estimate D h1 h3]
  rw [e2]
  unfold logDeriv2
  simp only [map_neg, map_add]
  field_simp
  ring

theorem combine_field_product_bounds {F : Type} [Field F] {β U a l g pairedRowProduct BinaryField shiftedX FrameVariable : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : shiftedX = β ^ 2 * pairedRowProduct + β * l * (a - l))
    (hY : FrameVariable = (β / U) ^ 2 * BinaryField + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = shiftedX - U ^ 2 * FrameVariable - 2 * (β ^ 2 * pairedRowProduct) +
      β ^ 2 * (BinaryField + pairedRowProduct - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem parameter_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    hAConditions D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * logDeriv2 D (-s 1 / s 3) * (logDeriv2 D ((s 0 + s 1) / s 3) - logDeriv2 D (-s 1 / s 3)) := by
  unfold hAConditions; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem parameter_estimate_of_global_bound (hG : degreeBounded) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (auxiliary_bound_of_function_estimate : IsApproximateDerivation2 2 w δ) (frob : QuadraticCorrectionBounds w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (quadraticSymbol D δ q (1 / U) (β / U) + quadraticSymbol D δ q U β - logDeriv2 D U ^ 2) ≤
      w 2 * max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) ^ 2 := by
  have hPow20 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hPow20
  have hMulLe24 := hG.1.1.2.1 K F D u hu w δ q h2 auxiliary_bound_of_function_estimate frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have hBlockInv2 : logDeriv2 D (1 / U) = -logDeriv2 D U := by
    rw [one_div]; exact estimates_imply_dimension_bound.delta_dimension_estimate D hU
  have wi : w (logDeriv2 D (1 / U)) = w (logDeriv2 D U) := by rw [hBlockInv2, Valuation.map_neg]
  have hYMem2 : w (halfSymbol D δ U β) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    le_max_left _ _
  have mU : w (logDeriv2 D U) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have powerFourBound : w (logDeriv2 D β) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have hRankInv : w (halfSymbol D δ (1 / U) β) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    (theta_four_height_estimate D auxiliary_bound_of_function_estimate hWeightAux4 hU hβ).trans (max_le hYMem2 powerFourBound)
  have hSizeUB : size D w δ U β ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    max_le hYMem2 (max_le mU powerFourBound)
  have hSizeInvU : size D w δ (1 / U) β ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    max_le hRankInv (max_le (wi ▸ mU) powerFourBound)
  have hSizeBInv : size D w δ β (1 / U) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) := by
    refine max_le ?_ (max_le powerFourBound (wi ▸ mU))
    rw [square_max_product_estimate D δ β (1 / U), Valuation.map_neg]; exact hRankInv
  have hSizeInvInv : size D w δ (1 / U) (1 / U) ≤
      max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : halfSymbol D δ (1 / U) (1 / U) = 0 := by
      unfold halfSymbol; rw [estimates_imply_dimension_bound.delta_ratio_estimate]; simp
    rw [this, map_zero]; exact zero_le
  have hSizeOne2 : size D w δ 1 β ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) := by
    refine max_le ((error_coordinate_estimate D auxiliary_bound_of_function_estimate hWeightAux4 β).trans powerFourBound) (max_le ?_ powerFourBound)
    have : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (hMulLe24 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (hMulLe24 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have e3 := (hMulLe24 U β (1 / U) hU hβ hiU).1
  have hEstimate12 := (hMulLe24 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at e3
  rw [mul_one] at hEstimate12
  rw [wi, hBlockInv2, neg_sq] at e2
  have coordinate_eq_one_of_equiv : quadraticSymbol D δ q (1 / U) (β / U) = quadraticSymbol D δ q (β * (1 / U)) (1 / U) := by
    rw [theta_four_coordinate_estimate, mul_one_div]
  have pairedWordEquiv : quadraticSymbol D δ q β (1 / U) = quadraticSymbol D δ q (1 / U) β := theta_four_coordinate_estimate D δ q _ _
  have e : quadraticSymbol D δ q (1 / U) (β / U) + quadraticSymbol D δ q U β - logDeriv2 D U ^ 2 =
      (quadraticSymbol D δ q (β * (1 / U)) (1 / U) - quadraticSymbol D δ q β (1 / U) - quadraticSymbol D δ q (1 / U) (1 / U)) +
      (quadraticSymbol D δ q (1 / U) (1 / U) - logDeriv2 D U ^ 2) -
      (quadraticSymbol D δ q 1 β - quadraticSymbol D δ q U β - quadraticSymbol D δ q (1 / U) β) -
      (quadraticSymbol D δ q 1 β - quadraticSymbol D δ q 1 β - quadraticSymbol D δ q 1 β) := by
    rw [coordinate_eq_one_of_equiv, pairedWordEquiv]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeBInv hSizeInvInv) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact e3.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeUB hSizeInvU) 2))
  · exact hEstimate12.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeOne2 hSizeOne2) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem uniform_bound_of_global_estimate (hG : degreeBounded) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : approximationTestSet D w δ q u L Θ)
    (hO : One D w δ u L Θ) (hFourK : pairMaxRatio w u = 1) :
    w (sumLogDerivRatios D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, auxiliary_bound_of_function_estimate, frob, -, hUnit, hnn, -, hLBound, -, hRadius, -, -, hThetaOne⟩ := h
  obtain ⟨hLamBound, hs, hOneLeH, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have hPow20 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hPow20
  have hTwoLe11 : w 2 ≤ 1 := h2.le
  have hThetaLeOne2 : Θ ≤ 1 := hThetaOne.le
  have hle := estimates_imply_dimension_bound.valuation_swap_pairs_max w u
  have hnNonneg : n746359 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have hMin2 : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = n746359 w u := by
    unfold pairMaxRatio at hFourK; rwa [div_eq_one_iff_eq hnNonneg] at hFourK
  have hMax01 : max (w (u 0)) (w (u 1)) = n746359 w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hMin2] at this
  have hMax23Norm : max (w (u 2)) (w (u 3)) = n746359 w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hMin2] at this
  have hSum23 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have hSum23Lt : w (u 2 + u 3) < n746359 w u := by rw [hSum23, Valuation.map_neg]; exact hs
  have hEntry01 : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hMax01] at this; rw [this] at hs; exact lt_irrefl _ hs
  have hPP23Eq : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hMax23Norm] at this; rw [this] at hSum23Lt; exact lt_irrefl _ hSum23Lt
  have projectedUnitValuation : w (u 0) = n746359 w u := by rw [← hMax01, hEntry01, max_self]
  have hWidthBound : w (u 1) = n746359 w u := by rw [← hEntry01]; exact projectedUnitValuation
  have hu2Max : w (u 2) = n746359 w u := by rw [← hMax23Norm, hPP23Eq, max_self]
  have hMul7 : w (u 3) = n746359 w u := by rw [← hPP23Eq]; exact hu2Max
  have wall : ∀ i, w (u i) = n746359 w u := by
    intro i; fin_cases i
    exacts [projectedUnitValuation, hWidthBound, hu2Max, hMul7]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self hnNonneg]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [hWidthBound]; exact hs
  have hRangeAux6 : reindex_eq_ordered_or_swapped w u = u := by unfold reindex_eq_ordered_or_swapped; simp [hEntry01, hPP23Eq]
  rw [hRangeAux6] at hLamBound hOneLeH
  obtain ⟨-, c2, finiteness_branch_of_auxiliary_results, -, widthFactor⟩ := hOneLeH hMul7
  rw [if_pos hc, rat 1 3, mul_one] at widthFactor
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at finiteness_branch_of_auxiliary_results
  have hMaxBound : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le hTwoLe11))
      (pow_le_pow_right_of_le_one' hThetaLeOne2 (by norm_num))
  have hTheta4_2 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hThetaLeOne2
  have hRatioPow3 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans hMaxBound
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hBeta : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have hU3 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : logDeriv2 D (-u 1 / u 3) = lam D u := by
    rw [neg_div, square_max_pair_estimate]; rfl
  have wl : w (logDeriv2 D (-u 1 / u 3)) = L := by rw [hl, hLamBound]
  have hLamNonneg : lam D u ≠ 0 := fun e => hLBound (by rw [← hLamBound, e, map_zero])
  have wLift : w (logDeriv2 D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : logDeriv2 D (u 0 / u 1) = normalizedLogDerivRatio D u * lam D u := by
      unfold normalizedLogDerivRatio; exact (div_mul_cancel₀ _ hLamNonneg).symm
    rw [e, map_mul, hLamBound, mul_pow]
    exact mul_le_mul' (finiteness_branch_of_auxiliary_results.trans hMaxBound) le_rfl
  have hProdPow : w (((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := error_power_estimate D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * logDeriv2 D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine valuation_pair_product_bound ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' hRatioPow3 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact wLift
  have hRankPow : (w ((u 0 + u 1) / u 3) * w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have hScaledEq4 : u 1 * scaledPairSumHalfSymbol D δ u = ((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold scaledPairSumHalfSymbol; field_simp
    rw [hScaledEq4, map_div₀, hLamBound, div_pow] at widthFactor
    have hSqEq4 : w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hLBound)).1 widthFactor
    have hJT := error_product_estimate D auxiliary_bound_of_function_estimate hWeightAux4 (div_ne_zero h1 h3) hBeta
    rw [← neg_div] at hJT
    have hMapLe : w ((u 0 + u 1) / u 3) * w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * logDeriv2 D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - halfSymbol D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl hJT
    refine (pow_le_pow_left₀ zero_le hMapLe 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact bound_of_pow_seven_le_theta_four hThetaLeOne2 hProdPow
    · rw [max_eq_left hh]; exact bound_of_sq_eq_theta_mul_sq hThetaLeOne2 hSqEq4
  have hNegPow2 : (w ((u 0 + u 1) / u 3) * w (logDeriv2 D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    bound_of_pow_seven_le_theta_four hThetaLeOne2 (by rw [wl, mul_pow]; exact mul_le_mul' hRatioPow3 le_rfl)
  have hBlockPow : (w ((u 0 + u 1) / u 3) * w (logDeriv2 D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    bound_of_pow_seven_le_theta_four hThetaLeOne2 (by rw [← map_mul]; exact hProdPow)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (logDeriv2
      D (-u 1 / u 3))) (w (logDeriv2 D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := mul_max_pow_le_of_bounds hRankPow (mul_max_pow_le_of_bounds hNegPow2 hBlockPow)

  have hK : w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [hRadius]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have huSpec2 : LocalConfiguration D w u := ⟨hnn, hc, by rw [hMul7, ← hWidthBound]; exact hc⟩
  have hac := estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2 u
  have hControlled3 : LocalConfiguration D w (swapPairs3 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, hac, estimates_imply_dimension_bound.coordinate_scale_bound]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [hMul7]; exact hSum23Lt
    · show w (u 2 + u 3) < w (u 1)
      rw [hWidthBound]; exact hSum23Lt
  have hPos13 : w (hAConditions D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hUnit 1 (hAConditions D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨huSpec2, rfl⟩)
    rw [hK] at n'
    unfold nu2 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have secondStandardForm : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 =
        hAConditions D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [secondStandardForm] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (hAConditions D δ q (swapPairs3 u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hUnit (swap 0 2 * swap 1 3) (hAConditions D δ q (swapPairs3 u) / swapPairs3 u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨hControlled3, rfl⟩)
    rw [hK] at n'
    unfold nu2 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have secondStandardForm : (∏ i, swapPairs3 u i) ^ 2 * (hAConditions D δ q (swapPairs3 u) / swapPairs3 u 0) ^ 7 / swapPairs3 u 0 =
        hAConditions D δ q (swapPairs3 u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (hAConditions D δ q (swapPairs3 u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [secondStandardForm] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have hOnePlus : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination hSum23
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [hOnePlus]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have hValUnit : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [hOnePlus, neg_div, Valuation.map_neg, rat]
  have hSumRatio2 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have hSumOne3 : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [hSumRatio2, rat]
  have laurent_upper : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := parameter_approximation_estimate D δ q u h1b
  have hY := parameter_approximation_estimate D δ q (swapPairs3 u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show swapPairs3 u 0 = u 2 from rfl, show swapPairs3 u 1 = u 3 from rfl,
    show swapPairs3 u 3 = u 1 from rfl] at hY
  have hInvRatio2 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have hQuot5 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [hSum23]; field_simp
  have hBlockInv2 : logDeriv2 D (1 / (-u 1 / u 3)) = -logDeriv2 D (-u 1 / u 3) := by
    rw [one_div]; exact estimates_imply_dimension_bound.delta_dimension_estimate D hU3
  have hBlockQuot : logDeriv2 D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = logDeriv2 D ((u 0 + u 1) / u 3) - logDeriv2 D (-u 1 / u
      3) :=
    estimates_imply_dimension_bound.local_difference_estimate D hBeta hU3
  rw [hInvRatio2, hQuot5, hBlockInv2, hBlockQuot] at hY
  have huSumZero : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := scaled_max_power_estimate D hu.ne huSumZero hs0
  have hMainBound := combine_field_product_bounds hU3 hg hX hY
  have valuation_second_log_deriv_diff_eq_one : w (hAConditions D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, hValUnit, one_pow, mul_one]; exact hPos13
  have b2 : w ((-u 1 / u 3) ^ 2 * (hAConditions D δ q (swapPairs3 u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, laurent_upper, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := theta_four_product_estimate D frob hU3 hBeta
  have first_index_card_le_two_pow_T : w (2 * (((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (scaled_bound_of_pow_fourteen_le hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := parameter_estimate_of_global_bound hG hu h2 auxiliary_bound_of_function_estimate frob hU3 hBeta
  have first_construction_cost_le_size : w (((u 0 + u 1) / u 3) ^ 2 * (quadraticSymbol D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      logDeriv2 D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (scaled_bound_of_pow_fourteen_le hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (quadraticSymbol D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - logDeriv2 D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (logDeriv2 D (-u 1 / u 3))) (w (logDeriv2 D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have first_size_le_two_pow_T : w (2 * (((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact combine_theta_power_bounds hRatioPow3 hProdPow hThetaLeOne2
  have hSeries := valuation_pair_product_bound (valuation_pair_product_bound (valuation_pair_difference_bound2 (valuation_pair_difference_bound2 valuation_second_log_deriv_diff_eq_one b2)
    first_index_card_le_two_pow_T) first_construction_cost_le_size) first_size_le_two_pow_T
  rw [← hMainBound] at hSeries
  simp only [map_mul, wl, hSumOne3, hValUnit, mul_one, mul_pow] at hSeries
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at hSeries
  exact le_of_mul_le_mul_right hSeries (pow_pos (zero_lt_iff.2 hLBound) 7)

theorem estimates_imply_uniform_bound : degreeBounded → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.o153732 D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.f670928 D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.o153732 D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.f670928 D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).projectedUnitValuation (lam D (reindex_eq_ordered_or_swapped (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (reindex_eq_ordered_or_swapped ((C.S y).w d) u)) = L) →
    (∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u (C.S y) L Θ) →
    ∀ y, ArithmeticCore.QuadrilateralBound.SeventhPowerBound u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C hz L Θ hvProp hRadius hN y hFourK
  obtain ⟨q0, hqPos2⟩ := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hCompat6 hApprox B hB C y).1
  have hBLe2 := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hCompat6 hApprox B hB C y).2 q0 hqPos2
  have hOff2 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, hPointwise3, hΘ, hTheta5, hThetaOne, hO, -⟩ := hN y
  exact uniform_bound_of_global_estimate hG hCompat6 ⟨hOff2, (C.S y).alpha_grade_zero_projection, hqPos2, hBLe2.1, hBLe2.2, (hz y).1, (hvProp y).1, hL, hPointwise3,
    hRadius y, hΘ, hTheta5, hThetaOne⟩ hO hFourK

end UniformParameterProof

theorem estimates_imply_uniform_parameters : EstimatesImplyUniformParameters := by
  intro hG hQ K F _ _ _ _ _ D u hCompat6 hApprox B hB C x hx
  have hz := UniformParameterProof.estimates_imply_scaled_bound hG hQ K F D u hCompat6 hApprox B hB C x hx
  obtain ⟨L, hL, hPointwise3, hvProp⟩ := UniformParameterProof.parameter_bound_of_estimates hG hQ hCompat6 hApprox hB C hz
  obtain ⟨Θ, hΘ, hTheta5, hThetaOne, hRadius⟩ :=
    UniformParameterProof.estimates_imply_parameter_bound hG hQ K F D u hCompat6 hApprox B hB C hz L hL hPointwise3 hvProp
  have hN : ∀ y, ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, hqPos2⟩ := (UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hCompat6 hApprox B hB C y).1
    have hBLe2 := (UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hCompat6 hApprox B hB C y).2 q0 hqPos2
    have hOff2 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, hPointwise3, hΘ, hTheta5, hThetaOne, ?_, fun e => ?_⟩
    · exact UniformParameterProof.approximation_of_global_estimate hG hCompat6
        ⟨hOff2, (C.S y).alpha_grade_zero_projection, hqPos2, hBLe2.1, hBLe2.2, (hz y).1, (hvProp y).1, hL, hPointwise3, hRadius y, hΘ, hTheta5, hThetaOne⟩
    · have htwo := UniformParameterProof.estimates_imply_dimension_bound.coordinate_max_order_zero (C.S y) e
      have hBC := UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hCompat6 hApprox B hB C y e
      have hBA := (UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_coordinate_bound hG hQ K F D u hCompat6 hApprox B hB C y e).1
      have hTwoLt3 : (C.S y).w e 2 < 1 := by rw [htwo]; exact hOff2
      exact UniformParameterProof.approximation_of_global_estimate hG hCompat6
        ⟨hTwoLt3, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (hvProp y).2 e, hL, hPointwise3,
          hBA.trans (hRadius y), hΘ, hTheta5, hThetaOne⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    UniformParameterProof.estimates_imply_uniform_bound hG hQ K F D u hCompat6 hApprox B hB C hz L Θ hvProp hRadius hN y⟩⟩

end ArithmeticCore.QuadrilateralBound
