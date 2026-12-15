/- Reading edition
Proves frame-change and linearity identities for the partner pairing on tangent vectors,
then combines size and box estimates into the archimedean expansion height bound.
-/

module
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

namespace ConeMetricHeightReduction

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g)

theorem pairing_change_of_frame (hL : 𝓗.BoxEstimates) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.InOpenLocus x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (hWitness : ConePolynomialData.IsConeTangent 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.relationPairing x a v e e' =
      ∑ i, ∑ j, 𝓗.coordinate8 x E₀ e i * 𝓗.coordinate8 x E₀ e' j * 𝓗.relationPairing x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v hWitness a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v hWitness a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.relationPairing x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.relationPairing x a v e e') := by ring
    _ = ∑ i, 𝓗.coordinate8 x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.relationPairing x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.coordinate8 x E₀ e i * 𝓗.coordinate8 x E₀ e' j * 𝓗.relationPairing x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem partner_sum_linear {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.relationPairing x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.relationPairing x a (v t) e e' := by
  simp only [ConePolynomialData.relationPairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem is_cone_tangent_sum_smul {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (hWitness : ∀ t, ConePolynomialData.IsConeTangent 𝒞 x (v t)) :
    ConePolynomialData.IsConeTangent 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, hWitness t G hG, mul_zero]

theorem combined_bound_le_growth {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.le_growth_iterate 1 s
  have hGLeIterOne : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.val_prod_le_add h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.val_add_le (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.growth_le_step h3
  have hKLeIterFour : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.val_prod_le_add hKLeIterFour h4
  have hTLeIterFour : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have hKTLe : k * t ≤ G^[5] s := hg.val_prod_le_add hKLeIterFour hTLeIterFour
  have hKTSLe : k * t * s ≤ G^[6] s := hg.val_prod_le_add hKTLe (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.val_add_le hGLeIterOne h1
  have hSumLe : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.val_add_le (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.val_add_le hSumLe hKTSLe) (by norm_num)

end ConeMetricHeightReduction

open ConeMetricHeightReduction in
public theorem cone_metric_height_reduction : ConeMetricHeightReduction := by
  intro G G' hG hHAux hCAux s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL hGood hWitness A hrank
  obtain ⟨-, hL2, hLOpen, hLRest⟩ := hL L' x hGood.isOpen
  have hDNeZero : aeval x (𝓗.D E₀) ≠ 0 := hGood.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [hGood.base, hGood.one, map_one]
  set H := 𝓗.coordinate8 x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.relationPairing x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have hBilinEq (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.relationPairing x a₀ (v t) e e' := by
    have h2 := pairing_change_of_frame 𝓗 hL hGood.isOpen (hWitness t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 hDNeZero), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hDSqNe : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 hDNeZero
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => hBilinEq e q.1 q.2
  have hRankForm : isMaximalNonzeroMinor (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have hkLeG : k ≤ g := by
    obtain ⟨row, hRowNe⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have hDetNe : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := hRowNe
    rw [hfac] at hDetNe
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hDetNe))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (hLRest (v t) (hWitness t).1 a₀ (E₀ i) (E₀ j)).1]
  have hVecAux {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : ConePolynomialData.IsConeTangent 𝒞 x v')
      (h0 : ∀ i j, 𝓗.relationPairing x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.relationPairing x a₀ v' e e' = 0 := by
    have h2 := pairing_change_of_frame 𝓗 hL hGood.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hDNeZero)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := is_cone_tangent_sum_smul c fun t => (hWitness t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (hWitness _).2.1]
    have h0 (i j : Fin g) : 𝓗.relationPairing x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [partner_sum_linear]
      calc ∑ t, c t * 𝓗.relationPairing x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.relationPairing x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have hInj := hGood.injective _ htan ha₀ (hVecAux htan h0) (T t₀)
    simpa [Finset.sum_apply, (hWitness _).2.2] using hInj
  have hSpanTop : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [ConePolynomialData.coordinate8, hDNeZero]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hTauSize : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.baseLe3
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have hkLeS : k ≤ s := hkLeG.trans hgs
  have hTauLeSq : card τ ≤ s * s := hTauSize.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have hCountBound : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) hkLeG
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, hVolBound⟩ := hCAux s g k 𝓗.E τ L' H B col _ (by omega) hsym hind hSpanTop hRankForm
    (hGood.positive _ hCountBound)
  rw [heq] at hVolBound
  have hGoodAux := hGood.hHeight12
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hAux23 := hHAux (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => hLOpen a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.relationPairing x a (v t) e e'
      rw [hBilinEq, (hLRest (v t) (hWitness t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := combined_bound_le_growth hG hkLeS hTauLeSq
  have hCastLe : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at hCastLe
  have hCastEq9 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hCastEq9] at hVolBound
  have h1 := mul_le_mul_of_nonneg_left hAux23 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left hGoodAux (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨hkLeG, ?_⟩
  linarith
