/- Reading edition
Develops multiplicative, additive, and valuative error identities for the augmented
logarithmic differential pair and linear retraction operator, proving the simple
transcendental retraction step for finite sets in a purely transcendental extension.
-/

import P.Arithmetic.H.HeightBoundReductionChain
import P.Arithmetic.C.CharacteristicZeroKaehlerInjectivity
import P.Arithmetic.R.RationalFunctionLinearFactorization
import P.Arithmetic.T.TranscendentalDifferentialNonvanishing

open KaehlerDifferential
open scoped TensorProduct

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.TranscendentalRetraction

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem log_differential_mul3 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : logDifferential2 k (x * y) = logDifferential2 k x + logDifferential2 k y := by
  simp only [logDifferential2, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  have h1 : x⁻¹ * y⁻¹ * x = y⁻¹ := by field_simp
  have h2 : x⁻¹ * y⁻¹ * y = x⁻¹ := by field_simp
  rw [h1, h2, add_comm]

variable (k) in
noncomputable def pair2 (l : L → ℚ) (y : L) : Ω[L⁄k] × L := (logDifferential2 k y, (l y : L))

variable {O : ValuationSubring L} {l : L → ℚ}

theorem pair_mul [CharZero L] (hl : IsValuationCharacter O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    pair2 k l (x * y) = pair2 k l x + pair2 k l y := by
  ext
  · simp [pair2, log_differential_mul3 hx hy]
  · simp [pair2, hl.1 x y hx hy]

theorem pair_one (hl : IsValuationCharacter O l) : pair2 k l (1 : L) = 0 := by
  ext
  · simp [pair2, logDifferential2]
  · simp [pair2, hl.2 1 (by simp)]

theorem pair_div [CharZero L] (hl : IsValuationCharacter O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    pair2 k l (x / y) = pair2 k l x - pair2 k l y := by
  have h := pair_mul (k := k) hl (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h, add_sub_cancel_right]

theorem pair_multiset_prod [CharZero L] (hl : IsValuationCharacter O l) (s : Multiset L) (hs : ∀ x ∈ s, x ≠ 0) :
    pair2 k l s.prod = (s.map (pair2 k l)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [pair_one hl]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [Multiset.prod_cons, pair_mul hl ha hp, ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem pair_add_decomp {u s b : L} (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) :
    pair2 k l u = (s / u) • pair2 k l s + (b / u) • pair2 k l b +
      (0, (l u : L) - s / u * l s - b / u * l b) := by
  ext
  · simp only [pair2, logDifferential2, Prod.fst_add, Prod.smul_fst, smul_smul, add_zero]
    rw [h, Derivation.map_add, smul_add, ← h]
    congr 2 <;> field_simp
  · simp only [pair2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

theorem rat_cast_mem_valuation_subring2 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L)]
  exact hk _

theorem val_ratio_mul_char_diff_lt_one [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : IsValuationCharacter O l) {x u : L}
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : O.valuation x ≤ O.valuation u) :
    O.valuation (x / u * ((l u : L) - l x)) < 1 := by
  rcases lt_or_eq_of_le hxu with hlt | heq
  · have hq : O.valuation ((l u : L) - l x) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact O.sub_mem (rat_cast_mem_valuation_subring2 hk _) (rat_cast_mem_valuation_subring2 hk _)
    have hd : O.valuation (x / u) < 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).2 hu)).2 hlt
    rw [map_mul]
    exact mul_lt_of_lt_of_le_one hd hq
  · have h1 : O.valuation (u / x) = 1 := by
      rw [map_div₀, heq, div_self]
      simpa using hu
    have h2 : l u = l x := by
      have := hl.1 x (u / x) hx (div_ne_zero hu hx)
      rw [mul_div_cancel₀ u hx, hl.2 _ h1, add_zero] at this
      exact this
    simp [h2]

theorem val_add_char_error_lt_one [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : IsValuationCharacter O l) {u s b : L}
    (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) (hsu : O.valuation s ≤ O.valuation u) :
    O.valuation ((l u : L) - s / u * l s - b / u * l b) < 1 := by
  have hbu : O.valuation b ≤ O.valuation u := by
    have : b = u - s := by rw [h]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl hsu)
  have h1 : s / u + b / u = 1 := by rw [← add_div, ← h, div_self hu]
  have h2 : (l u : L) - s / u * l s - b / u * l b =
      s / u * ((l u : L) - l s) + b / u * ((l u : L) - l b) := by
    linear_combination (-(l u : L)) * h1
  rw [h2]
  exact Valuation.map_add_lt _ (val_ratio_mul_char_diff_lt_one hk hl hs hu hsu) (val_ratio_mul_char_diff_lt_one hk hl hb hu hbu)

theorem exists_dual_of_transcendental [CharZero k] (E : IntermediateField k L) (t : L) (ht : Transcendental E t) :
    ∃ π : Ω[L⁄k] →ₗ[L] L, (∀ y ∈ E, π (D k L y) = 0) ∧ π (D k L t) = 1 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  set t' : F := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
  have hD : D E F t' ≠ 0 := kaehler_D_transcendental_ne_zero E L t ht
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F Ω[F⁄E], φ (D E F t') ≠ 0 := by
    by_contra! h
    exact hD ((Module.forall_dual_apply_eq_zero_iff F _).1 h)
  set phiPrime : Module.Dual F Ω[F⁄E] := (φ (D E F t'))⁻¹ • φ
  have hφ1 : phiPrime (D E F t') = 1 := by simp [phiPrime, hφ]
  set g : L ⊗[F] Ω[F⁄E] →ₗ[L] L := phiPrime.baseChange L
  have hg : g (1 ⊗ₜ D E F t') = 1 := by simp [g, hφ1]
  set f := KaehlerDifferential.mapBaseChange E F L
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (map_base_change_injective E F L))
  refine ⟨(g ∘ₗ f') ∘ₗ KaehlerDifferential.map k E L L, fun y hy => ?_, ?_⟩
  · have : D E L y = 0 := by
      rw [show y = algebraMap E L ⟨y, hy⟩ from rfl]
      exact (D E L).map_algebraMap _
    simp [KaehlerDifferential.map_D, this]
  · have hft : f (1 ⊗ₜ D E F t') = D E L t := by
      simp [f, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, t']
    have : f' (D E L t) = 1 ⊗ₜ D E F t' := by
      rw [← hft, ← LinearMap.comp_apply, hf', LinearMap.id_apply]
    simp [KaehlerDifferential.map_D, this, hg]

variable (k) in
noncomputable def logPairCorrection (l : L → ℚ) (π : Ω[L⁄k] →ₗ[L] L) (s : L) :
    (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L :=
  LinearMap.id - LinearMap.smulRight (s • (π ∘ₗ LinearMap.fst L _ L)) (pair2 k l s)

theorem retract_map_apply (π : Ω[L⁄k] →ₗ[L] L) (s : L) (x : Ω[L⁄k] × L) :
    logPairCorrection k l π s x = x - (s * π x.1) • pair2 k l s := by
  simp [logPairCorrection]

theorem pair_mem_augmented_log_lattice (E : IntermediateField k L) {y : L} (hy : y ∈ E) (hy0 : y ≠ 0) :
    pair2 k l y ∈ augmentedLogLattice k O l E :=
  Submodule.subset_span (Or.inl ⟨y, ⟨hy, hy0⟩, rfl⟩)

theorem zero_fst_mem_augmented_log_lattice {c : L} (E : Set L) (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ augmentedLogLattice k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

end ArithmeticCore.ImportedLogarithmicSpecialAck.TranscendentalRetraction

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open TranscendentalRetraction

theorem simple_transcendental_retraction : SimpleTranscendentalRetraction := by
  intro k L _ _ _ _ O l E _ t T hk hl ht hT
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨π, hPiMem4, hPiTrans⟩ := exists_dual_of_transcendental E t ht
  have hf : ∀ z : L, ∃ (c : E) (P Q : Multiset E), z ∈ T → z ≠ 0 → c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
    intro z
    by_cases h : z ∈ T ∧ z ≠ 0
    · obtain ⟨c, P, Q, hc, hz⟩ := exists_triangular_factorization E L t z (hT z h.1) h.2
      exact ⟨c, P, Q, fun _ _ => ⟨hc, hz⟩⟩
    · exact ⟨1, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c P Q hPairConditions using hf
  set A : Multiset E := ∑ z ∈ T, (P z + Q z)
  obtain ⟨a0, ha0⟩ : ∃ a0 : E, ∀ a ∈ A,
      O.valuation (t - algebraMap E L a0) ≤ O.valuation (t - algebraMap E L a) := by
    by_cases hNonzero : A.toFinset.Nonempty
    · obtain ⟨a0, -, h⟩ := A.toFinset.exists_min_image
        (fun a : E => O.valuation (t - algebraMap E L a)) hNonzero
      exact ⟨a0, fun a ha => h a (Multiset.mem_toFinset.2 ha)⟩
    · exact ⟨0, fun a ha => absurd ⟨a, Multiset.mem_toFinset.2 ha⟩ hNonzero⟩
  have hNonzero : ∀ a : E, t - algebraMap E L a ≠ 0 := fun a h =>
    ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  set s : L := t - algebraMap E L a0 with hs
  have hs0 : s ≠ 0 := hNonzero a0
  have hPiEq4 : ∀ y ∈ E, π (logDifferential2 k y) = 0 := fun y hy => by simp [logDifferential2, hPiMem4 y hy]
  have hPiSurj : π (logDifferential2 k s) = s⁻¹ := by
    simp [logDifferential2, hs, hPiTrans, hPiMem4 _ a0.2]
  have hfix : ∀ y ∈ E, logPairCorrection k l π s (pair2 k l y) = pair2 k l y := fun y hy => by
    simp [retract_map_apply, pair2, hPiEq4 y hy]
  have hZeroCase3 : ∀ μ : L, logPairCorrection k l π s ((0 : Ω[L⁄k]), μ) = (0, μ) := fun μ => by
    simp [retract_map_apply]
  have hVanish2 : logPairCorrection k l π s (pair2 k l s) = 0 := by
    simp [retract_map_apply, pair2, hPiSurj, hs0]
  have hfac : ∀ a ∈ A, logPairCorrection k l π s (pair2 k l (t - algebraMap E L a)) ∈ augmentedLogLattice k O l E := by
    intro a ha
    by_cases haLe : a = a0
    · rw [haLe, ← hs, hVanish2]
      exact zero_mem _
    set u := t - algebraMap E L a
    set b : L := algebraMap E L a0 - algebraMap E L a
    have hMul3 : b ∈ E := E.sub_mem a0.2 a.2
    have hNonneg6 : b ≠ 0 := fun h => haLe (by
      have := sub_eq_zero.1 h
      exact ((algebraMap E L).injective this).symm)
    have hu : u = s + b := by simp only [u, s, b]; ring
    rw [pair_add_decomp (hNonzero a) hs0 hNonneg6 hu, map_add, map_add, map_smul, map_smul, hVanish2, smul_zero,
      zero_add, hfix b hMul3, hZeroCase3]
    have hsu := ha0 a ha
    have hbu : O.valuation (b / u) ≤ 1 := by
      have : b = u - s := by rw [hu]; ring
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (hNonzero a)), this]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl hsu)
    refine add_mem ?_ (zero_fst_mem_augmented_log_lattice _ (val_add_char_error_lt_one hk hl (hNonzero a) hs0 hNonneg6 hu hsu))
    exact Submodule.smul_mem _ (⟨b / u, (O.valuation_le_one_iff _).1 hbu⟩ : O)
      (pair_mem_augmented_log_lattice E hMul3 hNonneg6)
  refine ⟨logPairCorrection k l π s, fun y hy c => ?_, fun z hzBound3 hZero => ?_⟩
  · simp [retract_map_apply, hPiMem4 y hy]
  · obtain ⟨hc, hz⟩ := hPairConditions z hzBound3 hZero
    show logPairCorrection k l π s (pair2 k l z) ∈ _
    have hmem : ∀ R : Multiset E, R ≤ A →
        logPairCorrection k l π s (pair2 k l (R.map fun a => t - algebraMap E L a).prod) ∈
          augmentedLogLattice k O l E := by
      intro R hR
      have hRBound : ∀ x ∈ R.map fun a => t - algebraMap E L a, x ≠ 0 := by
        intro x hx
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
        exact hNonzero a
      rw [pair_multiset_prod hl _ hRBound, map_multiset_sum, Multiset.map_map, Multiset.map_map]
      exact multiset_sum_mem _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hfac a (Multiset.mem_of_le hR ha)
    have hAnalyticAux : P z + Q z ≤ A :=
      Finset.single_le_sum (f := fun z => P z + Q z) (fun _ _ => by simp) hzBound3
    have hA3 : P z ≤ A := (Multiset.le_add_right _ _).trans hAnalyticAux
    have hQLeAux : Q z ≤ A := (Multiset.le_add_left _ _).trans hAnalyticAux
    have hc0 : algebraMap E L (c z) ≠ 0 := (map_ne_zero _).2 hc
    have hn : ∀ R : Multiset E, (R.map fun a => t - algebraMap E L a).prod ≠ 0 := fun R =>
      Multiset.prod_ne_zero fun h => by
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
        exact hNonzero a ha
    rw [hz, pair_div hl (mul_ne_zero hc0 (hn _)) (hn _), pair_mul hl hc0 (hn _), map_sub, map_add,
      hfix (algebraMap E L (c z)) (c z).2]
    exact sub_mem (add_mem (pair_mem_augmented_log_lattice E (c z).2 hc0) (hmem _ hA3)) (hmem _ hQLeAux)

end ArithmeticCore.ImportedLogarithmicSpecialAck
