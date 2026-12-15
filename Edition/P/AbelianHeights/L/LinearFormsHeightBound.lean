/- Reading edition
Proves a height bound for number field points satisfying integer linear relations, with
explicit dependence on degree, discriminant, coefficient size and the number of forms.
-/

module
public import P.AbelianHeights.P.ProjectionLiftConeConstruction
public import P.Arithmetic.H.HeightOfRootsWithHomogeneousCoefficients

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open NumberField Height Module Fintype

public theorem heightBoundFromLinearForms_holds : heightBoundFromLinearForms := by
  intro F _ _ ι α β γ _ _ _ r ρ s₀ m x θ u v t ℓ D ε C hD hθ hu hv hm hε hEpsAux hC hℓ ht H
  obtain ⟨a, ha⟩ := hθ
  obtain ⟨i, hi⟩ : ∃ i, x (u i) ≠ 0 := Function.ne_iff.mp hu
  have hXThetaNe : x ∘ θ ≠ 0 := fun h => ha (congrFun h a)
  haveI : Nonempty (β × α × α) := ⟨(i, a, a)⟩
  set σ : β × α × α → F := fun q => x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2) with hSigmaDef
  have hSigmaNe : σ ≠ 0 := fun h => by
    have := congrFun h (i, a, a)
    simp [σ, hi, ha] at this
  have hσ : logHeight σ = logHeight (x ∘ u) + (ρ + 1) * logHeight (x ∘ θ) := by
    have hXThetaPowNe : (x ∘ θ) ^ ρ ≠ 0 := fun h => by
      have := congrFun h a
      simp [ha] at this
    have e : σ = fun q : β × (α × α) => (x ∘ u) q.1 * (fun p : α × α => ((x ∘ θ) ^ ρ) p.1 * (x ∘ θ) p.2) q.2 := by
      funext q; simp [σ, mul_assoc]
    have hProdNe : (fun p : α × α => ((x ∘ θ) ^ ρ) p.1 * (x ∘ θ) p.2) ≠ 0 := fun h => by
      have := congrFun h (a, a)
      simp [ha] at this
    rw [e, logHeight_fun_mul_eq hu hProdNe, logHeight_fun_mul_eq hXThetaPowNe hXThetaNe, logHeight_pow]
    ring
  have hcard : 1 ≤ card (β × α × α) := Fintype.card_pos_iff.2 ⟨(i, a, a)⟩
  have hOneLeCard : (1 : ℝ) ≤ card (β × α × α) * (s₀ + 1) := by
    have : (1 : ℝ) ≤ card (β × α × α) := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)]
  set A : Fin r × (β × α × α) → F := fun idx35 => (ℓ idx35.1 idx35.2 : F) with hADef
  have htA : t = fun j => ∑ q, A (j, q) * σ q := by
    funext j; rw [ht j]
  have hA : ∀ (w : AbsoluteValue F ℝ) (idx35 : Fin r × (β × α × α)), w (ℓ idx35.1 idx35.2 : F) ≤ s₀ + 1 := by
    intro w idx35
    refine (HeightUnderFieldExtension.absolute_value_int_cast_le w _).trans ?_
    have h1 : |ℓ idx35.1 idx35.2| ≤ (s₀ : ℤ) + 1 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (hℓ idx35.1 idx35.2).trans (Nat.le_add_right _ 1)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hmul : mulHeight t ≤ ((card (β × α × α) : ℝ) * (s₀ + 1)) ^ totalWeight F * mulHeight σ ^ 1 := by
    refine HeightUnderFieldExtension.mul_height_le_of_local_bounds4 hSigmaNe hOneLeCard (fun w j => ?_) (fun w hw j => ?_)
    · haveI : Nonempty (Fin r) := ⟨j⟩
      rw [htA, pow_one]
      show w (∑ q, A (j, q) * σ q) ≤ _
      refine (Finite.le_ciSup (fun j => w (∑ q, A (j, q) * σ q)) j).trans
        ((AbsoluteValue.iSup_abv_linearMap_apply_le w A σ).trans ?_)
      rw [Nat.card_eq_fintype_card, mul_assoc, mul_assoc]
      gcongr
      all_goals first | exact Real.iSup_nonneg_of_nonnegHomClass w _ | exact ciSup_le fun idx35 => hA w idx35 | positivity
    · haveI : Nonempty (Fin r) := ⟨j⟩
      rw [htA, pow_one]
      show w (∑ q, A (j, q) * σ q) ≤ _
      refine (Finite.le_ciSup (fun j => w (∑ q, A (j, q) * σ q)) j).trans
        ((hw.iSup_abv_linearMap_apply_le A σ).trans ?_)
      exact mul_le_of_le_one_left (Real.iSup_nonneg_of_nonnegHomClass w _)
        (ciSup_le fun idx35 : Fin r × (β × α × α) =>
          hw.apply_intCast_le_one (n := ℓ idx35.1 idx35.2) (by simp) w.map_one (fun a => w.map_neg a))
  have hLogHeightT : logHeight t ≤ finrank ℚ F * (Real.log (card (β × α × α)) + Real.log (s₀ + 1)) + logHeight σ := by
    have h := Real.log_le_log (mulHeight_pos _) hmul
    rw [pow_one, Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow, totalWeight_eq_finrank,
      Real.log_mul (by positivity) (by positivity)] at h
    exact h
  have hL : (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) =
      ((D ^ 2) • fun f : γ × α => (x ∘ v) f.1 * (x ∘ θ) f.2) ^ m := by
    funext f; simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Function.comp]; ring
  rw [hL, logHeight_pow, logHeight_smul_eq_logHeight _ (pow_ne_zero _ hD), logHeight_fun_mul_eq hv hXThetaNe] at H
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hHeightMul : (m : ℝ) * (logHeight (x ∘ v) + logHeight (x ∘ θ)) ≤
      (m + ε) * logHeight t + Real.log |(discr F : ℝ)| + finrank ℚ F * C := by
    have e : (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) =
        ((m + ε) * logHeight t + Real.log |(discr F : ℝ)| + finrank ℚ F * C) / finrank ℚ F := by
      field_simp <;> ring
    rw [e] at H
    exact (div_le_div_iff_of_pos_right hFinrankPos).1 H
  have hB := mul_le_mul_of_nonneg_left (hLogHeightT.trans_eq (by rw [hσ])) (by positivity : (0 : ℝ) ≤ m + ε)
  have lc : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have hLogS0Nonneg : 0 ≤ Real.log ((s₀ : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)])
  have hu0 := logHeight_nonneg (x ∘ u)
  have hLogHeightNonneg := logHeight_nonneg (x ∘ θ)
  have hEpsLeOne : ε ≤ 1 := by nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
  have P0 : 0 ≤ (finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1)) := by positivity
  have h1 : ε * ((finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1))) ≤
      m * ((finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1))) :=
    mul_le_mul_of_nonneg_right (by linarith) P0
  have h2 : (finrank ℚ F : ℝ) * C ≤ m * ((finrank ℚ F : ℝ) * C) := le_mul_of_one_le_left (by positivity) hM
  have h3 : ε * logHeight (x ∘ u) ≤ logHeight (x ∘ u) := mul_le_of_le_one_left hu0 hEpsLeOne
  have h4 : ε * (ρ + 1) * logHeight (x ∘ θ) ≤ logHeight (x ∘ θ) := mul_le_of_le_one_left hLogHeightNonneg hEpsAux
  have goal : (logHeight (x ∘ v) - (logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1)))) * m ≤
      logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)| := by
    nlinarith [hHeightMul, hB, h1, h2, h3, h4]
  have := (le_div_iff₀ (by linarith : (0 : ℝ) < m)).2 goal
  linarith

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
