/- Reading edition
Proves holomorphy and cocycle properties of slash-type quotients of modular forms by
automorphy-factor determinants, with bounds above an imaginary floor. These ingredients
combine to reduce norm-transfer statements to the lattice determinant bounds.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section

namespace Siegel2.AnalyticInputs2

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem differentiableOn_finset_prod3 {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem differentiableOn_det {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiableOn_finset_prod3 _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem differentiableOn_matrix_mul_entry {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem differentiableOn_inv_entry {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((differentiableOn_det hM).inv hd).mul (differentiableOn_det fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem differentiableOn_affine_entry2 (P Q : CoordinateFamily g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : GramDeterminantBounds)
include hL

private theorem action_mem3 (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 γ.1 τ ∈ siegelProof g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem action_mul9 (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  have hm : intToRat (δ * γ).1 = intToRat δ.1 * intToRat γ.1 := by
    simpa [intToRat] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem den_det_ne_zero (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem den_mul2 (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    den (δ * γ).1 τ = den δ.1 (act2 γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def slashAction3 (k : ℕ) (h : CoordinateFamily g → ℂ) (γ : SubFamily g) (τ : CoordinateFamily g) : ℂ :=
  h (act2 γ.1 τ) / (den γ.1 τ).det ^ k

section Helpers4

variable (hL : GramDeterminantBounds) {k : ℕ} {h : CoordinateFamily g → ℂ}
include hL

private theorem slash_action_comp (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    slashAction3 k h γ (act2 δ.1 τ) = (den δ.1 τ).det ^ k * slashAction3 k h (γ * δ) τ := by
  have h₁ := den_det_ne_zero hL δ hτ
  have h₂ := den_det_ne_zero hL γ (action_mem3 hL δ hτ)
  rw [slashAction3, slashAction3, action_mul9 hL γ δ hτ, den_mul2 hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem slash_invariant_left {Γ' : Subgroup (SubFamily g)} (hh : IsForm2 Γ' k h) {η : SubFamily g} (hη : η ∈ Γ')
    (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : slashAction3 k h (η * γ) τ = slashAction3 k h γ τ := by
  have h₁ := den_det_ne_zero hL γ hτ
  have h₂ := den_det_ne_zero hL η (action_mem3 hL γ hτ)
  rw [slashAction3, slashAction3, action_mul9 hL η γ hτ, hh.inv η hη _ (action_mem3 hL γ hτ), den_mul2 hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem slash_eq_zero_iff2 {γ : SubFamily g} {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    slashAction3 k h γ τ = 0 ↔ h (act2 γ.1 τ) = 0 := by
  simp [slashAction3, den_det_ne_zero hL γ hτ]

private theorem differentiableOn_slash {Γ' : Subgroup (SubFamily g)} (hh : IsForm2 Γ' k h) (γ : SubFamily g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => slashAction3 k h γ (of τ))
      {τ | of τ ∈ siegelProof g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ siegelProof g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => den_det_ne_zero hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ siegelProof g} := fun i j => differentiableOn_affine_entry2 _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => act2 γ.1 (of τ) i j)
      {τ | of τ ∈ siegelProof g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_matrix_mul_entry (fun a b => differentiableOn_affine_entry2 _ _ _ a b)
      (differentiableOn_inv_entry hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (act2 γ.1 (of τ)))
      {τ | of τ ∈ siegelProof g} :=
    hh.holo.comp hact fun τ hτ => action_mem3 hL γ hτ
  have hDiffOn : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ siegelProof g} := (differentiableOn_det hden).pow k
  simp_rw [slashAction3, div_eq_mul_inv]
  exact hcomp.mul (hDiffOn.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem slash_bounded_above_floor {Γ' : Subgroup (SubFamily g)} (hh : IsForm2 Γ' k h) (γ γ₀ : SubFamily g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ siegelProof g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖slashAction3 k h γ (act2 γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [den_mul2 hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, action_mul9 hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (act2 γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (den_det_ne_zero hL γ (action_mem3 hL γ₀ hτ))) k
  rw [slashAction3, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end Helpers4

end Siegel2.AnalyticInputs2

open Siegel2 Siegel2.AnalyticInputs2 Complex in
theorem Siegel2.AnalyticInputs2.reduction_of_hypotheses : Siegel2.GramDeterminantBounds → Siegel2.integralFractionGeneratorBounds := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → SubFamily g := fun q => ((Quotient.out q : Γ) : SubFamily g)⁻¹
  have key : ∀ (x : Γ) (τ : CoordinateFamily g), τ ∈ siegelProof g →
      slashAction3 k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = slashAction3 k h (x : SubFamily g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have hInvMem : ((η : Γ) : SubFamily g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact slash_invariant_left hL hh hInvMem _ hτ
  refine ⟨fun τ => ∏ q, slashAction3 k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact differentiableOn_finset_prod3 _ fun q _ => differentiableOn_slash hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, slashAction3 k h (rep q) (act2 δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * slashAction3 k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [slash_action_comp hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, slashAction3 k h (rep q) τ := by
          have hProdEq : ∏ q, slashAction3 k h (rep (d⁻¹ • q)) τ = ∏ q, slashAction3 k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, hProdEq]
  · intro γ₀ c hc
    choose C hC using fun q => slash_bounded_above_floor hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖slashAction3 k h (rep q) (act2 γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (slash_eq_zero_iff2 hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, slash_eq_zero_iff2 hL hτ]
      simpa using h₀
