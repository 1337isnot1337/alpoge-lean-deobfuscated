/- Reading edition
Bounds determinants and products under archimedean and nonarchimedean absolute values,
relates Galois embeddings to infinite places with multiplicity, and builds coordinate
types for a binary polynomial counting argument.
-/

import P.MixedShimura.T.ThetaHeightAndDependencePrinciples

set_option autoImplicit false

noncomputable section

namespace MixedShimura2.levelCount.GaloisDeterminantBounds
open NumberField Finset

section gen
variable {K : Type} [Field K]

theorem nonarchimedean_sum_le6 {ι : Type} (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v) (s : Finset ι)
    (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem absValue_units_smul (v : AbsoluteValue K ℝ) (u : ℤˣ) (p : K) : v (u • p) = v p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]; simp

theorem absValue_det_le_factorial_prod {r : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ r.factorial * ∏ j, M j := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin r), v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ j, M j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [absValue_units_smul, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)
    _ = r.factorial * ∏ j, M j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem nonarch_det_le_prod {r : ℕ} (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ ∏ j, M j := by
  rw [Matrix.det_apply]
  refine nonarchimedean_sum_le6 v hWitness _ _ _ (Finset.prod_nonneg fun j _ => hM j) fun σ _ => ?_
  rw [absValue_units_smul, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)

theorem prod_le_prod_iSup {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (f : Fin r → R) : v (∏ j, x j (f j)) ≤ ∏ j, ⨆ a, v (x j a) := by
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    (fun j _ => le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) (f j))

theorem exists_choice_prod_ge_iSup {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (hNonzero : ∀ j, ∃ a, x j a ≠ 0) : ∃ f : Fin r → R, ∏ j, ⨆ a, v (x j a) ≤ v (∏ j, x j (f j)) := by
  have hm : ∀ j, ∃ a, ∀ a', v (x j a') ≤ v (x j a) := by
    intro j
    obtain ⟨a0, -⟩ := hNonzero j
    haveI : Nonempty R := ⟨a0⟩
    exact Finite.exists_max (fun a => v (x j a))
  choose f hf using hm
  refine ⟨f, ?_⟩
  rw [map_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · obtain ⟨a0, -⟩ := hNonzero j
    exact (v.nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) a0)
  · obtain ⟨a0, -⟩ := hNonzero j
    haveI : Nonempty R := ⟨a0⟩
    exact ciSup_le (hf j)

theorem iSup_abs_value_pos_of_ne_zero {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (y : R → K) (a0 : R) (h : y a0 ≠ 0) :
    0 < ⨆ a, v (y a) := (v.pos h).trans_le (le_ciSup (Finite.bddAbove_range (fun a => v (y a))) a0)

theorem one_le_finprod2 {α : Type} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a :=
  finprod_induction (fun t => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) h

theorem infinitePlace_multiset_prod [NumberField K] (g : AbsoluteValue K ℝ → ℝ) :
    ((NumberField.multisetInfinitePlace K).map g).prod =
      ∏ w : InfinitePlace K, g w.1 ^ w.mult := by
  simp only [NumberField.multisetInfinitePlace, Multiset.map_bind, Multiset.prod_bind,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

theorem card_fiber_le_card_ker {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((Finset.univ : Finset G).filter fun e => s e = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((Finset.univ : Finset G).filter fun e => s e = σ).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((Finset.univ : Finset G).filter fun e => s e = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun e => e₀⁻¹ * e) ?_ ?_
    · intro e he
      simp only [mem_coe, Finset.mem_univ, true_and, mem_filter] at he₀ he ⊢
      rw [map_mul, map_inv, he₀, he, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

end gen

section is_galois_of_algebraic_alg_closed
variable {K : IntermediateField ℚ ℂ} [NumberField K]

def copyIndex (τ : K ≃ₐ[ℚ] K) : K →+* ℂ := (K.val : K →+* ℂ).comp (τ : K →+* K)

theorem infinitePlace_embedding_apply (τ : K ≃ₐ[ℚ] K) (y : K) :
    (InfinitePlace.mk (copyIndex τ)).1 y = ‖((τ y : K) : ℂ)‖ :=
  InfinitePlace.apply _ _

theorem sum_galois_eq_sum_places [IsGalois ℚ K] (g : AbsoluteValue K ℝ → ℝ) :
    ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (copyIndex τ)).1 =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
  classical
  have hinj : Function.Injective (copyIndex : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) := by
    intro τ τ' h
    exact AlgEquiv.ext fun y => Subtype.ext (RingHom.congr_fun h y)
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]
  have hb : Function.Bijective (copyIndex : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  calc ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (copyIndex τ)).1
      = ∑ φ : K →+* ℂ, g (InfinitePlace.mk φ).1 :=
        hb.sum_comp (fun φ => g (InfinitePlace.mk φ).1)
    _ = ∑ w : InfinitePlace K, ∑ φ ∈ (Finset.univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
          g (InfinitePlace.mk φ).1 :=
        (Finset.sum_fiberwise Finset.univ InfinitePlace.mk _).symm
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2], Finset.sum_const,
          nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end is_galois_of_algebraic_alg_closed

end MixedShimura2.levelCount.GaloisDeterminantBounds

namespace MixedShimura2.levelCount.GaloisDeterminantBounds

def coordType (r : ℕ) (R : Type) : Option (Fin r) → Type := fun o => Option.elim o (Fin r → R) (fun _ => R)

instance fintypeSlotType (r : ℕ) (R : Type) [Fintype R] : ∀ o, Fintype (coordType r R o)
  | none => inferInstanceAs (Fintype (Fin r → R))
  | some _ => inferInstanceAs (Fintype R)

def jointOrCoordinateFunction {K : Type} {r : ℕ} {R : Type} (Y : (Fin r → R) → K) (x : Fin r → R → K) : ∀ o, coordType r R o → K
  | none => Y
  | some j => x j

def optionSign (r : ℕ) : Option (Fin r) → ℤ := fun o => Option.elim o 1 (fun _ => -1)

end MixedShimura2.levelCount.GaloisDeterminantBounds

namespace MixedShimura2.levelCount

open NumberField Finset MixedShimura2.levelCount.GaloisDeterminantBounds
open MixedShimura2.Special2 (projectiveHeight)

theorem binary_polynomial_of_global_sections : MixedShimura2.Special2.GlobalSections2 → MixedShimura2.Special2.BinaryPolynomial2 := by
  intro baseField K _ _ G R _ _ _ s d r x A η γ hGammaAux hDNeZero hη hA hx hσ
  classical
  obtain ⟨D, hD⟩ : ∃ D : K, D = A.det := ⟨_, rfl⟩
  rw [← hD] at hDNeZero hσ
  set idAbsVal : AbsoluteValue K ℝ := (InfinitePlace.mk (copyIndex (1 : K ≃ₐ[ℚ] K))).1
  have hNonzero : ∀ j, ∃ a, x j a ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    apply hDNeZero
    rw [hD]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h1 : idAbsVal (A i j) ≤ 0 :=
      (hA i j idAbsVal).trans (Real.iSup_le (fun a => by rw [hc a, map_zero]) le_rfl)
    exact (AbsoluteValue.eq_zero idAbsVal).mp (le_antisymm h1 (idAbsVal.nonneg _))
  set n : ℕ := Module.finrank ℚ K with hnDef
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨Y, hYDef⟩ : ∃ Y : (Fin r → R) → K, Y = fun f => ∏ j, x j (f j) := ⟨_, rfl⟩
  obtain ⟨W, hWDef⟩ : ∃ W : (Fin r → R) → K, W = fun f => D⁻¹ * Y f := ⟨_, rfl⟩
  have hsup : ∀ (v : AbsoluteValue K ℝ) j, 0 < ⨆ a, v (x j a) := fun v j => by
    obtain ⟨a, ha⟩ := hNonzero j
    exact iSup_abs_value_pos_of_ne_zero v (x j) a ha
  have hY : ∀ v : AbsoluteValue K ℝ, ∃ f, ∏ j, ⨆ a, v (x j a) ≤ v (Y f) := fun v => by
    rw [hYDef]; exact exists_choice_prod_ge_iSup v x hNonzero
  have hYLeProdSup : ∀ (v : AbsoluteValue K ℝ) f, v (Y f) ≤ ∏ j, ⨆ a, v (x j a) := fun v f => by
    rw [hYDef]; exact prod_le_prod_iSup v x f
  have hSupProd : ∀ v : AbsoluteValue K ℝ, ⨆ f, v (Y f) = ∏ j, ⨆ a, v (x j a) := by
    intro v
    obtain ⟨hAtZero3, hWNeZero6⟩ := hY v
    haveI : Nonempty (Fin r → R) := ⟨hAtZero3⟩
    exact le_antisymm (ciSup_le (hYLeProdSup v)) (hWNeZero6.trans (le_ciSup (Finite.bddAbove_range (fun f => v (Y f))) hAtZero3))
  have hProdSupPos : ∀ v : AbsoluteValue K ℝ, 0 < ∏ j, ⨆ a, v (x j a) :=
    fun v => Finset.prod_pos fun j _ => hsup v j
  have hYNeZero : Y ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hY idAbsVal
    rw [congrFun h0 f] at hf
    have := hProdSupPos idAbsVal
    simp only [Pi.zero_apply, map_zero] at hf
    linarith
  have hAbsDPos : ∀ v : AbsoluteValue K ℝ, 0 < v D := fun v => v.pos hDNeZero
  have hWNeZero : W ≠ 0 := by
    intro h0
    apply hYNeZero
    funext f
    have h1 := congrFun h0 f
    rw [hWDef] at h1
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1 ⊢
    exact h1.resolve_left hDNeZero
  have hWY : ∀ (v : AbsoluteValue K ℝ) f, v (W f) = v (Y f) / v D := by
    intro v f
    rw [hWDef]
    simp only [map_mul, map_inv₀]
    ring
  have hB : projectiveHeight (fun f => (Y f : ℂ)) ≤ ∑ j, projectiveHeight (fun a => (x j a : ℂ)) := by
    have hWeightedLogSumNonpos : ∀ v : AbsoluteValue K ℝ,
        ∑ o, (optionSign r o : ℝ) * Real.log (⨆ k, v (jointOrCoordinateFunction Y x o k)) ≤ 0 := by
      intro v
      rw [Fintype.sum_option]
      simp only [optionSign, jointOrCoordinateFunction, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
        Finset.sum_neg_distrib]
      change Real.log (⨆ f : Fin r → R, v (Y f)) + -∑ j, Real.log (⨆ a, v (x j a)) ≤ 0
      rw [hSupProd v, Real.log_prod (fun j _ => (hsup v j).ne')]
      linarith
    have h2 := baseField.2 K (Option (Fin r)) (coordType r R) (jointOrCoordinateFunction Y x) (optionSign r) 0
      (fun o => by
        cases o with
        | none => exact hYNeZero
        | some j =>
          intro h
          obtain ⟨a, ha⟩ := hNonzero j
          exact ha (congrFun h a))
      hWeightedLogSumNonpos (fun v _ => hWeightedLogSumNonpos v)
    rw [Fintype.sum_option] at h2
    simp only [optionSign, jointOrCoordinateFunction, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at h2
    change projectiveHeight (fun f : Fin r → R => (Y f : ℂ)) + -∑ j, projectiveHeight (fun a => (x j a : ℂ)) ≤ 0 at h2
    linarith
  have hHeightEqNormalized : projectiveHeight (fun f => (Y f : ℂ)) = Height.logHeight W / n := by
    refine ((baseField.1 (Fin r → R) (fun f => (Y f : ℂ))).1 (Height.logHeight W / n)
      ⟨K, inferInstance, W, (D : ℂ), by exact_mod_cast hDNeZero, hWNeZero, fun f => ?_, ?_⟩).1
    · have e : D * W f = Y f := by rw [hWDef]; exact mul_inv_cancel_left₀ hDNeZero _
      show ((Y f : K) : ℂ) = (D : ℂ) * ((W f : K) : ℂ)
      rw [← e]
      norm_cast
    · rw [div_mul_cancel₀]
      exact_mod_cast hn.ne'
  have hSupWPos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ f, v (W f) := by
    intro v
    obtain ⟨hAtZero3, hWNeZero6⟩ : ∃ f, W f ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hWNeZero (funext hc)
    exact iSup_abs_value_pos_of_ne_zero v W hAtZero3 hWNeZero6
  have hLogDiffLeLogSupW : ∀ v : AbsoluteValue K ℝ,
      ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) ≤ Real.log (⨆ f, v (W f)) := by
    intro v
    obtain ⟨f, hf⟩ := hY v
    rw [← Real.log_prod (fun j _ => (hsup v j).ne'), ← Real.log_div (hProdSupPos v).ne' (hAbsDPos v).ne']
    apply Real.log_le_log (div_pos (hProdSupPos v) (hAbsDPos v))
    calc (∏ j, ⨆ a, v (x j a)) / v D ≤ v (Y f) / v D := div_le_div_of_nonneg_right hf (hAbsDPos v).le
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → 1 ≤ ⨆ f, v (W f) := by
    intro v hWitness
    obtain ⟨f, hf⟩ := hY v
    have hAbsDLeProdSup : v D ≤ ∏ j, ⨆ a, v (x j a) := by
      rw [hD]; exact nonarch_det_le_prod v hWitness A _ (fun j => (hsup v j).le) (fun i j => hA i j v)
    calc (1 : ℝ) ≤ v (Y f) / v D := by rw [le_div_iff₀ (hAbsDPos v), one_mul]; linarith
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hInfinitePlaceSumBound : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) ≤
      Height.logHeight W := by
    unfold Height.logHeight
    rw [Height.mulHeight_eq hWNeZero]
    have e : (Height.AdmissibleAbsValues.archAbsVal : Multiset (AbsoluteValue K ℝ)) =
      NumberField.multisetInfinitePlace K := rfl
    rw [e, infinitePlace_multiset_prod]
    have hP : 0 < ∏ w : InfinitePlace K, (⨆ f, w.1 (W f)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (hSupWPos _) _
    have hF : 1 ≤ ∏ᶠ v : (Height.AdmissibleAbsValues.nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ⨆ f, (v : AbsoluteValue K ℝ) (W f) :=
      one_le_finprod2 _ fun v => hnon v (Height.AdmissibleAbsValues.isNonarchimedean _ v.2)
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (hSupWPos _) _).ne')]
    have := Real.log_nonneg hF
    simp only [Real.log_pow]
    linarith
  obtain ⟨placeWeight, hGf⟩ : ∃ placeWeight : AbsoluteValue K ℝ → ℝ,
      placeWeight = fun v => ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) := ⟨_, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hAutSumLeEta : ∑ τ : K ≃ₐ[ℚ] K, placeWeight (InfinitePlace.mk (copyIndex τ)).1 ≤ n * (r * η) := by
    rw [sum_galois_eq_sum_places]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * placeWeight w.1
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by rw [hGf]; exact hLogDiffLeLogSupW w.1) (Nat.cast_nonneg _)
      _ ≤ Height.logHeight W := hInfinitePlaceSumBound
      _ = n * projectiveHeight (fun f => (Y f : ℂ)) := by rw [hHeightEqNormalized]; field_simp
      _ ≤ n * (r * η) := by
          refine mul_le_mul_of_nonneg_left (hB.trans ?_) (Nat.cast_nonneg _)
          calc ∑ j, projectiveHeight (fun a => (x j a : ℂ)) ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => hx j
            _ = r * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLogRPowR : Real.log ((r : ℝ) ^ r) = r * Real.log r := Real.log_pow _ _
  have hRPowRPos : (0 : ℝ) < (r : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · exact pow_pos (by exact_mod_cast h) _
  have hLogSumNonneg4 : ∀ v : AbsoluteValue K ℝ, 0 ≤ placeWeight v + r * Real.log r := by
    intro v
    have h1 := absValue_det_le_factorial_prod v A (fun j => ⨆ a, v (x j a)) (fun i j => hA i j v)
    rw [← hD] at h1
    have h2 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h3 : v D ≤ (r : ℝ) ^ r * ∏ j, ⨆ a, v (x j a) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (hProdSupPos v).le)
    have h4 := Real.log_le_log (hAbsDPos v) h3
    rw [Real.log_mul hRPowRPos.ne' (hProdSupPos v).ne', hLogRPowR, Real.log_prod (fun j _ => (hsup v j).ne')] at h4
    rw [hGf]
    linarith
  have hγ : ∀ e : G, γ e ≤ placeWeight (InfinitePlace.mk (copyIndex (s e))).1 + r * Real.log r := by
    intro e
    have h1 := hσ e
    have hp : 0 < ∏ j, ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      have := hProdSupPos (InfinitePlace.mk (copyIndex (s e))).1
      simpa only [infinitePlace_embedding_apply] using this
    have hNormImageDPos : 0 < ‖((s e D : K) : ℂ)‖ := by
      have := hAbsDPos (InfinitePlace.mk (copyIndex (s e))).1
      simpa only [infinitePlace_embedding_apply] using this
    have hsj : ∀ j, 0 < ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      intro j
      have := hsup (InfinitePlace.mk (copyIndex (s e))).1 j
      simpa only [infinitePlace_embedding_apply] using this
    have h4 := Real.log_le_log hNormImageDPos h1
    rw [Real.log_mul (mul_pos hRPowRPos (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul hRPowRPos.ne' (Real.exp_pos _).ne', Real.log_exp, hLogRPowR,
      Real.log_prod (fun j _ => (hsj j).ne')] at h4
    rw [hGf]
    simp only [infinitePlace_embedding_apply]
    linarith
  set Q : (K ≃ₐ[ℚ] K) → ℝ := fun τ => placeWeight (InfinitePlace.mk (copyIndex τ)).1 + r * Real.log r
    with hQ
  have hQNonneg : ∀ τ, 0 ≤ Q τ := fun τ => hLogSumNonneg4 _
  have hSumQLeKerMulSum : ∑ e, Q (s e) ≤ Nat.card s.ker * ∑ τ, Q τ := by
    rw [← sum_fiberwise (Finset.univ : Finset G) s (fun e => Q (s e)), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have : ∑ e ∈ (Finset.univ : Finset G) with s e = τ, Q (s e) =
        ((Finset.univ : Finset G).filter fun e => s e = τ).card * Q τ := by
      rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le_card_ker s τ) (hQNonneg τ)
  have hAutCardEqN : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hSumQBound : ∑ τ, Q τ ≤ n * (r * (η + Real.log r)) := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hAutCardEqN]
    linarith [hAutSumLeEta]
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hKerCardMulNBound : ((Nat.card s.ker : ℝ) * n) ≤ d * Nat.card G := by
    have : Nat.card s.ker * n ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * n ≤ Nat.card s.ker * (d * Nat.card s.range) := Nat.mul_le_mul_left _ hGammaAux
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hr0 : 0 ≤ (r : ℝ) * (η + Real.log r) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη (Real.log_natCast_nonneg r))
  calc ∑ e, γ e ≤ ∑ e, Q (s e) := Finset.sum_le_sum fun e _ => hγ e
    _ ≤ Nat.card s.ker * ∑ τ, Q τ := hSumQLeKerMulSum
    _ ≤ Nat.card s.ker * (n * (r * (η + Real.log r))) :=
        mul_le_mul_of_nonneg_left hSumQBound (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * n) * (r * (η + Real.log r)) := by ring
    _ ≤ d * Nat.card G * (r * (η + Real.log r)) := mul_le_mul_of_nonneg_right hKerCardMulNBound hr0

end MixedShimura2.levelCount

end
