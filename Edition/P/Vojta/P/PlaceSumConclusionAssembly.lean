/- Reading edition
Combines growth iteration estimates with bounds on imported models and labels to derive
the place sum conclusion under the stated auxiliary hypotheses.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory NumberField Module StatementData Height ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)

variable {G : ℕ → ℕ}

private theorem self_le_growth (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem growth_iterate_mono_both2 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => self_le_growth hG b) hij b).trans (hG.1.iterate j hb)

private theorem le_growth_iterate_of_le_of_le (hG : Good G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (growth_iterate_mono_both2 hG hij hb)

private theorem iterate_add_two_sq_le_next2 (hG : Good G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem add_le_growth_iterate_max_succ (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := le_growth_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_growth_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next2 hG (max i j) b
  nlinarith

private theorem mul_le_growth_iterate_max_succ (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := le_growth_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_growth_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next2 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem apply_le_iterate_succ_of_le (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem three_le_growth_twice (hG : Good G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (self_le_growth hG _))

private theorem bounded_mono95 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem univariateCoefficientBound_mono6 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : UnivariateCoefficientBound a q) : UnivariateCoefficientBound b q :=
  ⟨hq.1.trans h, fun k => bounded_mono95 h (hq.2 k)⟩

private theorem importedModelSize_mono3 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ImportedModel γ s Φ B} (hM : ImportedModelSize a 𝓜) : ImportedModelSize b 𝓜 :=
  ⟨hM.1.trans h, bounded_mono95 h hM.2.1, univariateCoefficientBound_mono6 h hM.2.2.1,
    fun f => univariateCoefficientBound_mono6 h (hM.2.2.2.1 f), fun β => bounded_mono95 h (hM.2.2.2.2 β)⟩

private theorem label_bounded_by_of_is_bounded {Φ B : Type} {s l c W A b : ℕ} {κ : FrameExponentData Φ B s}
    (hκ : κ.Admissible3 l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : labelBoundedBy b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem place_sum_conclusion_of_auxiliaries : placeSumConclusionStep := by
  intro hTransfer G G' hGG' hRatCase hModelEstimate γ Φ B _ _ _ s 𝓜 I g δ C hs htSpec hModelData hGen hgMulLower hC2
  have hG := hGG'.1
  obtain ⟨D, c₀, hDBound, hDSpec8⟩ := hRatCase γ Φ B s 𝓜 g hs hGen
  obtain ⟨l, hlDef⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, hW2, hn, hBuild⟩ := hDSpec8 l
  obtain ⟨g₁, hG1Def⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have hModelG1 : ImportedModelSize g₁ 𝓜 := importedModelSize_mono3 (by omega) hGen
  have hCLeG1 : C ≤ g₁ := hC2.trans (by rw [hG1Def]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, heSpec⟩ := hModelEstimate γ Φ B s 𝓜 I n k g₁ C htSpec hModelData hModelG1 hn (by omega) hCLeG1
  have hsg : s ≤ G^[0] g := by have := hGen.1; simp only [Function.iterate_zero_apply]; omega
  have hCardLe : Fintype.card Φ ≤ G^[0] g := by
    have := hGen.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have hDLe : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := hlDef ▸ le_growth_iterate_of_le_of_le hG (mul_le_growth_iterate_max_succ hG hgg (add_le_growth_iterate_max_succ hG
    (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG
      (add_le_growth_iterate_max_succ hG hDLe hcg) hsg) (three_le_growth_twice hG g)) hCardLe) hgg)
    ((by omega : 2 ≤ 3).trans (three_le_growth_twice hG g)))) (by norm_num) le_rfl
  have hGLe : G (g + l) ≤ G^[10] g :=
    le_growth_iterate_of_le_of_le hG (apply_le_iterate_succ_of_le hG (add_le_growth_iterate_max_succ hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    hG1Def ▸ le_growth_iterate_of_le_of_le hG (add_le_growth_iterate_max_succ hG hgg hGLe) (by norm_num) le_rfl
  refine ⟨e, he.trans ((le_growth_iterate_of_le_of_le hG (apply_le_iterate_succ_of_le hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hdLe : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have hG0_2 : g' ≤ G^[0] g' := le_rfl
  have hgLe : g ≤ G^[0] g' := hgg'
  have h3 := three_le_growth_twice hG g'
  have hW' : W ≤ G^[10] g' :=
    le_growth_iterate_of_le_of_le hG (((by omega : W ≤ n + W + k).trans hW2).trans hGLe) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    le_growth_iterate_of_le_of_le hG (((by omega : k ≤ n + W + k).trans hW2).trans hGLe) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := le_growth_iterate_of_le_of_le hG (add_le_growth_iterate_max_succ hG
    (mul_le_growth_iterate_max_succ hG hW' hdLe) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := le_growth_iterate_of_le_of_le hG (add_le_growth_iterate_max_succ hG
    (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG ((by omega : 2 ≤ 3).trans h3) hgLe)
      hdLe) hgLe) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, hgTwoDef⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := hgTwoDef ▸ le_growth_iterate_of_le_of_le hG (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG
    (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG
      (add_le_growth_iterate_max_succ hG (le_growth_iterate_of_le_of_le hG hg₁ le_rfl hgg') (le_growth_iterate_of_le_of_le hG hl le_rfl hgg'))
      (le_growth_iterate_of_le_of_le hG hDLe le_rfl hgg')) (add_le_growth_iterate_max_succ hG hk' hA')) hdLe)
      (add_le_growth_iterate_max_succ hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') hG0_2) (by norm_num) le_rfl
  have hGgTwoLe : G g₂ ≤ G' g' :=
    (le_growth_iterate_of_le_of_le hG (apply_le_iterate_succ_of_le hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have hWdLe : W * d + 1 ≤ G' g' :=
    (le_growth_iterate_of_le_of_le hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hMaxCLeG : max C 0 ≤ g := max_le hC2 (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast hGen.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left hMaxCLeG (by positivity)
    have hLDeltaEq : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [hlDef]; push_cast; ring
    rw [hLDeltaEq]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) hgMulLower)
  have hCountLe : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ hMaxCLeG (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', hRhoMem, hRhoSpec⟩ := heSpec {κ | κ.Admissible3 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (hCountLe.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => label_bounded_by_of_is_bounded hκ (by omega) (by omega)) (hBuild (W * d + 1) I htSpec)
  have hWdPos : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hGNonneg : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have hRhoPos : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hGNonneg]
    refine le_min ?_ ?_
    · exact hRhoMem.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hGgTwoLe) hRhoPos.le)
    · rw [mul_one_div, le_div_iff₀ hWdPos, one_mul]
      exact_mod_cast hWdLe
  intro F _ _ hd J c t ϑ v hDiscr hSetup hc hComparisonStep hv hDNe hW hELocal a b hSumAux
  have hUnit : IsUnit (evaluationHom2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDNe
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (htSpec F c t ϑ v hSetup hUnit hW hELocal).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hBound⟩ :=
    hTransfer γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at hBound
  have hdOne : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min hRhoPos (by positivity)
  have hMinLeInv : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hWdPos]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hOneLeMinJ : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hOneLeJ : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have hLogHeightBound : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hv f
    simp only [StatementData.ht, hd] at h
    have hdPos : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hdPos] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hdPos.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => hLogHeightBound f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hRatioNonneg : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hRatioLeOne : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hWdPos]; push_cast; linarith
  have hScaledSumLe : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hRatioNonneg
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) hRatioLeOne
  have hDiscrLeJ : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hWdNonneg : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left hDiscr hWdNonneg
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right hMinLeInv (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 hWdNonneg
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) hRatioLeOne
    linarith
  have hdJNonneg : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hSumAux (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' hdJNonneg
  have hMulLe := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hRhoSpec F hd J c t ϑ v u a' b' (hDiscr.trans ?_) hSetup (fun g => (hc g).trans ?_) hComparisonStep hv ?_
    hDNe hW hELocal (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at hBound
    have hJLeDJ : J ≤ d * J := le_mul_of_one_le_left (by linarith) hdOne
    linarith

end ArithmeticCore.V.Vojta.TransferCertificate
