/- Reading edition
Proves Kähler wedge identities including vanishing for algebraic entries, transfers
integrality through root extensions, and combines these to deduce wedge vanishing when s
is a power-compatible factor.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace wedge_index_from_index

open ArithmeticCore.V.SchemeSetting2

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem wedge_cons_eq_iota_multi (p : ℕ) (a : K) (w : Fin p → K) :
    wedgeD2 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold wedgeD2
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem wedge_cons_eq_zero_of_d_eq_zero (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    wedgeD2 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [wedge_cons_eq_iota_multi]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem wedge_cons_linear_combination (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    wedgeD2 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • wedgeD2 L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • wedgeD2 L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [wedge_cons_eq_iota_multi, wedge_cons_eq_iota_multi, wedge_cons_eq_iota_multi, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem kaehler_d_algebraic_eq_zero [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem triple_form_cons_eq_zero_of_d_eq_zero {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    wedgeSum L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold wedgeSum
  exact Finset.sum_eq_zero fun a _ => by rw [wedge_cons_eq_zero_of_d_eq_zero p s (y a) h, smul_zero]

theorem wedge_sum_mul_coeff {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    wedgeSum L (fun a => u * c a) y = u • wedgeSum L c y := by
  simp [wedgeSum, Finset.smul_sum, mul_smul]

end

theorem mem_of_pow_succ_mem {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end wedge_index_from_index

namespace wedge_index_from_index

open ArithmeticCore.V.SchemeSetting2

theorem wedge_cons_eq_zero_of_algebraic_extension {baseField15 K K' : Type} [Field baseField15] [CharZero baseField15] [Field K] [Algebra baseField15 K] [Field K']
    [Algebra baseField15 K'] [Algebra K K'] [IsScalarTower baseField15 K K'] [Algebra.IsAlgebraic K K']
    (trdeg : ModelHasFiniteTrdeg) (residueInput3 : WedgeRepresentationAndExtensionality) (dual : Dual) (extend : DualDerivationChainRule)
    (hX : Nonempty (ImportedModel baseField15 K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : wedgeSum baseField15 (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    wedgeSum baseField15 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg baseField15 K hX
  obtain ⟨D, hD⟩ := (dual baseField15 K n z).1 hz
  have hz' : IsTranscendenceBasis baseField15 (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual baseField15 K' n _).1 hz'
  have hDComm : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend baseField15 K baseField15 K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply baseField15 K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have hTupleProp : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (jacobianDet7 (D ∘ J) v) = jacobianDet7 (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold jacobianDet7
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [hDComm]
  have h0 : wedgeSum baseField15 (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [wedgeSum]
  have hK' := ((residueInput3 baseField15 K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((residueInput3 baseField15 K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hTupleProp, Fin.comp_cons]
      rfl)
  rw [key]
  simp [wedgeSum]

theorem integral_of_root_extension {baseField15 K K' : Type} [Field baseField15] [Field K] [Algebra baseField15 K] [Field K']
    [Algebra baseField15 K'] [Algebra K K'] [IsScalarTower baseField15 K K'] (root : LogPluriFormRootDecomposition) (transport : WedgeEqualityUnderFieldMap)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (hIntegral86 : ∀ O : ValuationSubring K, (∀ a : baseField15, algebraMap baseField15 K a ∈ O) →
      isLogPluriForm O (scaledTensorPower (m + 1) (wedgeSum baseField15 c y) g))
    (O' : ValuationSubring K') (hAlgMem9 : ∀ a : baseField15, algebraMap baseField15 K' a ∈ O') :
    IsLogForm2 O' (wedgeSum baseField15 (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : baseField15, algebraMap baseField15 K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hAlgMem9 a
  obtain ⟨t1, c1, htSpec, hc1, he⟩ := root baseField15 K p m (O'.comap φ) (wedgeSum baseField15 c y) g hg (hIntegral86 _ hO)
  have ht := transport baseField15 K baseField15 K' φ p t t1 c y (fun a => c1 a / ∏ i, htSpec a i) htSpec
    (fun a => ⟨a, IsScalarTower.algebraMap_apply baseField15 K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (htSpec a i), fun a => ?_, ?_⟩
  · apply mem_of_pow_succ_mem _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [wedge_sum_mul_coeff]
    change u • wedgeSum baseField15 (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← wedge_sum_mul_coeff]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end wedge_index_from_index

namespace wedge_index_from_index

open ArithmeticCore.V.SchemeSetting2

theorem adjoin_two_has_model {baseField15 K Ω : Type} [Field baseField15] [Field K] [Algebra baseField15 K] [Field Ω] [Algebra K Ω]
    [Algebra baseField15 Ω] [IsScalarTower baseField15 K Ω] (X : ImportedModel baseField15 K) (rootR rootS : Ω) (hr : rootR ≠ 0)
    (hσ : rootS ≠ 0) : Nonempty (ImportedModel baseField15 (IntermediateField.adjoin K ({rootR, rootS} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({rootR, rootS} : Set Ω)
  let r : E := ⟨rootR, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨rootS, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have hxSigma : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin baseField15 (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin baseField15 (Set.range X.x) :=
        X.coordinatesGenerateField ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom baseField15 K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({rootR, rootS} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have hrMemA : r ∈ A := IntermediateField.subset_adjoin baseField15 _ ⟨_, hxr⟩
      have hSigmaMemA : σ ∈ A := IntermediateField.subset_adjoin baseField15 _ ⟨_, hxSigma⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, hrMemA, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, hSigmaMemA, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', hePrimeSpec, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ hePrimeSpec

end wedge_index_from_index

namespace wedge_index_from_index

open ArithmeticCore.V.SchemeSetting2

section

variable {baseField15 E : Type} [Field baseField15] [Field E] [Algebra baseField15 E]

theorem triple_form_cons_eq_zero_of_two_sums {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, wedgeD2 baseField15 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, wedgeD2 baseField15 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    wedgeSum baseField15 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD2 baseField15 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • wedgeD2 baseField15 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • wedgeD2 baseField15 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => wedge_cons_linear_combination p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • wedgeSum baseField15 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← wedge_sum_mul_coeff]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem wedge_cons_pow_eq_zero_of_root {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : wedgeSum baseField15 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    wedgeSum baseField15 c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD2 baseField15 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • wedgeD2 baseField15 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [wedge_cons_linear_combination p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold wedgeSum at h ⊢
  calc ∑ a, c a • wedgeD2 baseField15 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • wedgeD2 baseField15 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end wedge_index_from_index

namespace wedge_index_from_index

open ArithmeticCore.V.SchemeSetting2

theorem wedge_cons_eq_zero_of_log_pluri_forms {baseField15 K : Type} [Field baseField15] [Algebra baseField15 ℂ] [CharZero baseField15] [Field K] [Algebra baseField15 K]
    (trdeg : ModelHasFiniteTrdeg) (residueInput3 : WedgeRepresentationAndExtensionality) (dual : Dual) (transport : WedgeEqualityUnderFieldMap) (extend : DualDerivationChainRule)
    (root : LogPluriFormRootDecomposition) (global_log_form_closedness : globalLogFormClosedness) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (ImportedModel baseField15 K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (hIntegral86 : ∀ O : ValuationSubring K, (∀ a : baseField15, algebraMap baseField15 K a ∈ O) →
      isLogPluriForm O (scaledTensorPower (m + 1) (wedgeSum baseField15 c y) f) ∧
        isLogPluriForm O (scaledTensorPower (m + 1) (wedgeSum baseField15 c y) (s * f))) :
    wedgeSum baseField15 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨rootR, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨rootS, hPowEq⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have hValNeZero : rootR ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have hRootNeZero : rootS ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hPowEq
    exact hs hPowEq
  set E := IntermediateField.adjoin K ({rootR, rootS} : Set (AlgebraicClosure K))
  have hNonempty : Nonempty (ImportedModel baseField15 E) := adjoin_two_has_model hX.some rootR rootS hValNeZero hRootNeZero
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨rootR, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨rootS, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext hPowEq
  have hr1 : r ≠ 0 := fun h => hValNeZero (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := global_log_form_closedness baseField15 E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) hNonempty
    (fun O' hAlgMem9 => integral_of_root_extension root transport c y f r hf hr (fun O hO => (hIntegral86 O hO).1) O' hAlgMem9)
  have h2 := global_log_form_closedness baseField15 E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) hNonempty
    (fun O' hAlgMem9 => integral_of_root_extension root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (hIntegral86 O hO).2) O' hAlgMem9)
  have h3 := triple_form_cons_eq_zero_of_two_sums σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply wedge_cons_eq_zero_of_algebraic_extension (K' := E) trdeg residueInput3 dual extend hX c y s
  exact wedge_cons_pow_eq_zero_of_root m σ (φ s) hσ _ _ h3

end wedge_index_from_index

theorem wedge_index_from_index : LogPluriFormWedgeVanishingReduction := by
  intro trdeg residueInput3 dual transport extend root wedgeInput global_log_form_closedness L K _ _ _ _ p m t c y f s
    hX hf hIntegral86
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact wedge_index_from_index.triple_form_cons_eq_zero_of_d_eq_zero c y s (wedge_index_from_index.kaehler_d_algebraic_eq_zero hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := wedgeInput L K p (wedgeSum L c y) f fun O hO => (hIntegral86 O hO).1
      have h2 := wedgeInput L K p (wedgeSum L c y) (s * f) fun O hO => (hIntegral86 O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact wedge_index_from_index.wedge_cons_eq_zero_of_log_pluri_forms trdeg residueInput3 dual transport extend root global_log_form_closedness c y f s hX hf hs0
    hIntegral86

end ArithmeticCore.imports
