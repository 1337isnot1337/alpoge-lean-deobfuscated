/- Reading edition
Lifts level-two characteristic pairs to quarter characteristics at level 4m and expresses
the resulting theta constants as nonzero multiples of shifted level-two theta values,
proving the monomial nonvanishing reduction.
-/

module

public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma exp_quadratic_shift_split {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b scaleK v : Fin g → ℂ} (hw : w = u + α') (hb : scaleK = β' + b)
    (hWitness : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ scaleK)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb hWitness
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma quarter_index_lt {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def scaledBinaryCharacteristic {m : ℕ} (hm : 0 < m) (e h : ThetaCharacteristic g 2) :
    ThetaCharacteristic g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), quarter_index_lt hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), quarter_index_lt hm _ _⟩)

private def quarterCharShift (τ : Matrix (Fin g) (Fin g) ℂ) (e : ThetaCharacteristic g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma quarterParity_lift {m : ℕ} (hm : 0 < m) (e h : ThetaCharacteristic g 2) :
    quarterCharacteristicParity (4 * m) (scaledBinaryCharacteristic hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma lift_isQuarterCharacteristic {m : ℕ} (hm : 0 < m) (e h : ThetaCharacteristic g 2) :
    isQuarterCharacteristic (4 * m) (scaledBinaryCharacteristic hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [scaledBinaryCharacteristic] <;> ring

private lemma theta_constant_eq_mul_shifted_theta_series {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : ThetaCharacteristic g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ thetaConstant (4 * m) τ (scaledBinaryCharacteristic hm e h) =
      K * thetaSeries 2 τ (quarterCharShift τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold thetaConstant thetaSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => exp_quadratic_shift_split hτ ?_ ?_ ?_
  · funext j
    simp only [scaledBinaryCharacteristic, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [scaledBinaryCharacteristic, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [quarterCharShift, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem monomial_nonzero_reduction : monomialNonzeroReduction := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose selectionMatrix hRep using fun e : ThetaCharacteristic g 2 => H g τ hτ (quarterCharShift τ e)
  refine ⟨Finset.univ.image fun e => scaledBinaryCharacteristic hm e (selectionMatrix e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact lift_isQuarterCharacteristic hm e (selectionMatrix e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [quarterParity_lift]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [quarterParity_lift, quarterParity_lift, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : ThetaCharacteristic g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨scaledBinaryCharacteristic hm e (selectionMatrix e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [quarterParity_lift]
  · simp only [characteristicMonomial, map_prod, eval_X, thetaConstantVector]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := theta_constant_eq_mul_shifted_theta_series hm hτ.1 e (selectionMatrix e)
    rw [hθ]
    exact mul_ne_zero hK (hRep e)

end ArithmeticCore.AbelianHeights2
