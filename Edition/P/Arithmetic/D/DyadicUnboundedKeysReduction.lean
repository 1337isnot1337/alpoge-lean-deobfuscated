/- Reading edition
Develops lexicographic valuation estimates, proves that directional valuations send 2
below 1, and derives the unbounded keys case from local hypotheses.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace local_to_unbounded_keys_sub

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem mk_mul_mk2 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem dim_mk (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  simp [size2, mk]

theorem valuation_order_mk (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  simp [secondaryOrder, mk]

theorem exists_eq_mk_of_ne_zero (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem mk_le_mk_iff9 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem one_eq_mk_zero_zero4 : (1 : Γ) = mk 0 0 := rfl

theorem dim_one2 : size2 (1 : Γ) = 0 := by rw [one_eq_mk_zero_zero4, dim_mk]

theorem dim_mul26 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk_of_ne_zero a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk_of_ne_zero b hb
  rw [mk_mul_mk2]; simp only [dim_mk]

theorem dim_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one2]
  | succ n ih => rw [pow_succ, dim_mul26 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem dim_le_of_le4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk_of_ne_zero a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk_of_ne_zero b hb
  rw [mk_le_mk_iff9] at h; simp only [dim_mk]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem valuation_order_le_of_le_of_dim_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : size2 a = size2 b) :
    secondaryOrder b ≤ secondaryOrder a := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk_of_ne_zero a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk_of_ne_zero b hb
  rw [mk_le_mk_iff9] at h; simp only [dim_mk, valuation_order_mk] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem lt_of_dim_lt2 {a b : Γ} (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := exists_eq_mk_of_ne_zero a ha
  obtain ⟨y, j, rfl⟩ := exists_eq_mk_of_ne_zero b hb
  simp only [dim_mk] at h
  refine not_le.mp fun h' => ?_
  rw [mk_le_mk_iff9] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem dim_neg_of_lt_one_of_order_zero3 {a : Γ} (ha : a ≠ 0) (h : a < 1) (hOrderZero25 : secondaryOrder a = 0) : size2 a < 0 := by
  obtain ⟨x, k, rfl⟩ := exists_eq_mk_of_ne_zero a ha
  simp only [dim_mk]; simp only [valuation_order_mk] at hOrderZero25
  have hk : k = 0 := by omega
  subst hk
  rw [one_eq_mk_zero_zero4] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [mk_le_mk_iff9] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem matched_basic_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem base_two_lt_one_and_dim_neg {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) : S.projectedUnitValuation 2 < 1 ∧ size2 (S.projectedUnitValuation 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hTwoNe : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, dim_neg_of_lt_one_of_order_zero3 ((Valuation.ne_zero_iff _).mpr hTwoNe) h0 (S.real2 2)⟩

theorem direction_two_lt_one2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply lt_of_dim_lt2 one_ne_zero
  rw [S.size, dim_one2]; exact (base_two_lt_one_and_dim_neg S).2

end local_to_unbounded_keys_sub

theorem local_to_unbounded_keys_sub : LocalToUnboundedKeysSub := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hFAll hNotBounded
  obtain ⟨_, hLocal, hFoundation, hFoundationAux, hLocalSpec, _⟩ := hL
  simp only [AuxiliaryValuesBelowRadius, not_forall, not_lt, exists_prop] at hNotBounded
  obtain ⟨perm, E, hE, hRE⟩ := hNotBounded
  have hMatchedPerm : NondegenerateSolution D (u ∘ perm) := local_to_unbounded_keys_sub.matched_basic_comp_perm2 hu perm
  obtain ⟨h0, hSAux⟩ := local_to_unbounded_keys_sub.base_two_lt_one_and_dim_neg S
  have hLocalBase := hLocal K F D u hu S.projectedUnitValuation S.δ0 q0 h0 S.generatorPencil2 hF0
  have hFoundE := ((hFoundationAux K F D (u ∘ perm) hMatchedPerm S.projectedUnitValuation S.δ0 q0 h0 S.generatorPencil2 hF0).2 E hE).1
  have hRadiusPerm : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ perm) = pairingGrowth D S.projectedUnitValuation S.δ0 u := hLocalBase.2.1 perm
  have hRadiusEq : nu2 S.projectedUnitValuation (u ∘ perm) E = pairingGrowth D S.projectedUnitValuation S.δ0 u := le_antisymm (hRadiusPerm ▸ hFoundE) hRE
  have hRadiusNe : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := hLocalBase.1
  have hy0 : S.projectedUnitValuation ((∏ i, (u ∘ perm) i) ^ 2 * E ^ 7 / (u ∘ perm) 0) ^ 7 = pairingGrowth D S.projectedUnitValuation S.δ0 u := hRadiusEq
  have hy : (∏ i, (u ∘ perm) i) ^ 2 * E ^ 7 / (u ∘ perm) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact hRadiusNe hy0.symm
  have hENe : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => secondaryOrder (S.w d (((∏ i, (u ∘ perm) i) ^ 2 * E ^ 7 / (u ∘ perm) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold directionalRadiusOrder
  have hd := local_to_unbounded_keys_sub.direction_two_lt_one2 S d
  have hSd := hLocal K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (hFAll d)
  obtain ⟨σ', E', hσ', hEPrimeSpec⟩ :=
    (hFoundationAux K F D (u ∘ perm) hMatchedPerm (S.w d) (S.δ d) (q d) hd (S.ap d) (hFAll d)).1 0
  have hN' := ((hFoundationAux K F D ((u ∘ perm) ∘ σ') (local_to_unbounded_keys_sub.matched_basic_comp_perm2 hMatchedPerm σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (hFAll d)).2 E' hEPrimeSpec).1
  have hRadiusPermD : pairingGrowth D (S.w d) (S.δ d) ((u ∘ perm) ∘ σ') = pairingGrowth D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (perm * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have hLocalSpecD := hLocalSpec K F D (u ∘ perm) hMatchedPerm S q0 q hB hF0 hFAll d σ' E E' hσ' hE hEPrimeSpec
  rw [hRadiusPerm, ← hRadiusEq] at hLocalSpecD
  simp only [nu2, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at hLocalSpecD
  have hValEq : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.projectedUnitValuation ((∏ i, (u ∘ perm) i) ^ 2 / (u ∘ perm) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hMatchedPerm.ne i))
        (hMatchedPerm.ne 0)
    set c := S.projectedUnitValuation ((∏ i, (u ∘ perm) i) ^ 2 / (u ∘ perm) 0) with hcDef
    have ha : S.projectedUnitValuation E ≠ 0 := (Valuation.ne_zero_iff _).mpr hENe
    have hb : S.projectedUnitValuation (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.projectedUnitValuation 2 ≠ 0 := fun h2 => by rw [h2] at hSAux; simp [size2] at hSAux
    have key := local_to_unbounded_keys_sub.dim_le_of_le4 (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) hLocalSpecD
    rw [local_to_unbounded_keys_sub.dim_pow (mul_ne_zero hc (pow_ne_zero _ hb)),
      local_to_unbounded_keys_sub.dim_mul26 hc (pow_ne_zero _ hb), local_to_unbounded_keys_sub.dim_pow hb,
      local_to_unbounded_keys_sub.dim_mul26 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      local_to_unbounded_keys_sub.dim_pow ht, local_to_unbounded_keys_sub.dim_pow (mul_ne_zero hc (pow_ne_zero _ ha)),
      local_to_unbounded_keys_sub.dim_mul26 hc (pow_ne_zero _ ha), local_to_unbounded_keys_sub.dim_pow ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply local_to_unbounded_keys_sub.lt_of_dim_lt2 ((Valuation.ne_zero_iff _).mpr hENe)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have hAddEq := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at hAddEq
  have hp : ∏ i, ((u ∘ perm) ∘ σ') i = ∏ i, (u ∘ perm) i := Equiv.prod_comp σ' (u ∘ perm)
  have hZeroFixed : ((u ∘ perm) ∘ σ') 0 = (u ∘ perm) 0 := by simp [hσ']
  have hValFormula : S.w d ((∏ i, (u ∘ perm) i) ^ 2 * E ^ 7 / (u ∘ perm) 0) =
      S.w d ((∏ i, ((u ∘ perm) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ perm) ∘ σ') 0) := by
    rw [hp, hZeroFixed]; simp only [map_mul, map_div₀, map_pow, hValEq]
  have hle : S.w d (((∏ i, (u ∘ perm) i) ^ 2 * E ^ 7 / (u ∘ perm) 0) ^ 7) ≤
      pairingGrowth D (S.w d) (S.δ d) u := by
    rw [map_pow, hValFormula, ← hRadiusPermD]; exact hN'
  have hlg : size2 (S.w d (((∏ i, (u ∘ perm) i) ^ 2 * E ^ 7 / (u ∘ perm) 0) ^ 7)) =
      size2 (pairingGrowth D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (hFoundation K F D u hu S q0 q hB hF0 hFAll d).symm
  exact local_to_unbounded_keys_sub.valuation_order_le_of_le_of_dim_eq ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end ArithmeticCore.DiophantineExamples
