/- Reading edition
Defines Frobenius depth lifts on Witt coordinate polynomials and iteratively reduces
coordinate depths in large characteristic to produce a nonzero homogeneous polynomial
whose Frobenius lift lies in a bounded-order derivative ideal.
-/

module
public import P.CoordinateModels.T.TopCoordinateEliminationByDerivatives
import P.CoordinateModels.E.EliminationEmbeddingOfShallowerCoordinates
import P.CoordinateModels.E.EliminatingTopCoordinateVariable

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep depPrime : ι → ℕ} {K : Type}
  [Field K]

variable (p K dep depPrime) in
def frobeniusDepthLift : CoordPolynomial K depPrime →ₐ[K] CoordPolynomial K dep := ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) (wittVariables p dep K))

variable (p K dep) in
def wittFrobeniusSubstitution : MvPolynomial ι K →ₐ[K] CoordPolynomial K dep := aeval fun l => (wittVariables p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem diff_mem_derivative_ideal {c : ℝ} {Q R : CoordPolynomial K dep} (h : R ∈ derivativeIdeal p c Q) (I : WittMultiIndex dep) :
    D p K I R ∈ derivativeIdeal p (c + indexWeight p 1 I) Q :=
  PolynomialElimination.D_mem_of_mem_eliminationSpace h I

theorem derivative_ideal_le_of_mem {c c' : ℝ} {Q R : CoordPolynomial K dep} (h : R ∈ derivativeIdeal p c Q) : derivativeIdeal p c' R ≤ derivativeIdeal p (c + c') Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, hx⟩ => hx ▸ PolynomialElimination.eliminationSpace_mono (by linarith) Q (diff_mem_derivative_ideal h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_depth_lift_X [CharP K p] (h : ∀ l, depPrime l ≤ dep l) (v : CoordIndex depPrime) :
    frobeniusDepthLift p dep depPrime K (X v) = X (PolynomialElimination.genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1) := by
  rw [frobeniusDepthLift, ev_X, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff]
  exact congrArg (· ^ _) (PolynomialElimination.witt_variable_coeff_of_lt (p := p) (PolynomialElimination.genericFiberProjection h v))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem frobenius_lift_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    wittFrobeniusSubstitution p dep K (X l) = X (PolynomialElimination.map_const_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X]
  exact congrArg (· ^ _) (PolynomialElimination.witt_variable_coeff_of_lt (p := p) (PolynomialElimination.map_const_bot h0 l))

theorem depth_lift_mem_derivative_ideal [CharP K p] (h : ∀ l, depPrime l ≤ dep l) {c : ℝ} {Q R : CoordPolynomial K depPrime}
    (hR : R ∈ derivativeIdeal p c Q) : frobeniusDepthLift p dep depPrime K R ∈ derivativeIdeal p c (frobeniusDepthLift p dep depPrime K Q) :=
  PolynomialElimination.map_mem_eliminationSpace (frobenius_depth_lift_X h) hR

theorem depth_lift_frobenius_lift [CharP K p] (h : ∀ l, depPrime l ≤ dep l) (h0 : ∀ l, 1 ≤ depPrime l)
    (f : MvPolynomial ι K) : frobeniusDepthLift p dep depPrime K (wittFrobeniusSubstitution p depPrime K f) = wittFrobeniusSubstitution p dep K f := by
  show ((frobeniusDepthLift p dep depPrime K).comp (wittFrobeniusSubstitution p depPrime K)) f = wittFrobeniusSubstitution p dep K f
  refine AlgHom.congr_fun (algHom_ext fun l => ?_) f
  rw [AlgHom.comp_apply, frobenius_lift_X h0, map_pow, frobenius_depth_lift_X h, frobenius_lift_X fun l => (h0 l).trans (h l), ← pow_mul,
    ← pow_add]
  congr 2
  exact tsub_add_tsub_cancel (h l) (h0 l)

theorem homogeneous_lift_exactWeight (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    wittFrobeniusSubstitution p dep K f ∈ exactWeight p dep K 1 δ := by
  rw [mem_exactWeight_iff]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support (frobenius_lift_X h0) hb
  rw [PolynomialElimination.indexWeight_up_base h0, hf (mem_support_iff.1 ha)]

theorem descend_of_top_coord_absent [CharP K p] [Infinite K] {y : CoordIndex dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0) {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ)
    (hs : Q ∈ supported K {u : CoordIndex dep | u ≠ y}) :
    ∃ (Q' : CoordPolynomial K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ exactWeight p _ K 1 γ' ∧
      γ' ≤ γ ∧ frobeniusDepthLift p dep _ K Q' ∈ derivativeIdeal p 1 Q := by
  obtain ⟨R, γ', hR, hRAux, hγ', hGammaBound, hRs, hElimResult⟩ := PolynomialElimination.exists_block_pderiv_zero_elimination hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    rw [Function.update_apply]; split_ifs with hl <;> (try subst hl) <;> omega
  have hwy : ∀ w : CoordIndex dep, w.1.1 = y.1.1 → y.1.2 ≤ w.1.2 → w = y := fun w hl hj =>
    Subtype.ext (Prod.ext hl (by have hw := w.2; rw [hl] at hw; omega))
  obtain ⟨Q', hQ', hQR⟩ := PolynomialElimination.exists_preimage_exactWeight (frobenius_depth_lift_X hle) hRAux
    (fun b hb w hw => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self] at hw
        rw [hwy w hl hw]
        exact PolynomialElimination.mem_supported_ne_iff.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        exact absurd w.2 (not_lt.2 hw))
    (fun b hb w => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact PolynomialElimination.dvd_exponent_of_pderiv_eq_zero (hElimResult w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  exact ⟨Q', γ', fun h0 => hR (hQR.symm.trans (h0 ▸ map_zero _)), hQ', hγ', hQR ▸ hGammaBound⟩

omit [DecidableEq ι] in
private theorem exists_homogeneous_lift_depth_one (h1 : ∀ l, dep l = 1) {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      wittFrobeniusSubstitution p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  have hbot : ∀ w : CoordIndex dep, PolynomialElimination.map_const_bot h0 w.1.1 = w := fun w => by
    have hw := w.2
    rw [h1] at hw
    exact Subtype.ext (Prod.ext rfl (show 0 = w.1.2 by omega))
  obtain ⟨h, hh, hs⟩ := PolynomialElimination.exists_preimage_of_support_in_range (frobenius_lift_X (p := p) h0) (R := Q) fun b _ =>
    PolynomialElimination.exists_up_of_ne_zero (fun l l' e => congrArg (fun w : CoordIndex dep => w.1.1) e)
      (fun w hw => (hw ⟨w.1.1, hbot w⟩).elim) fun l => by simp [h1]
  have hHNeZero : h ≠ 0 := fun e => hQ (hh.symm.trans (e ▸ map_zero _))
  have hWeightEq : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha =>
    (PolynomialElimination.indexWeight_up_base (p := p) h0 a).symm.trans (mem_exactWeight_iff.1 hγ _ (hs a ha))
  obtain ⟨a, ha⟩ := support_nonempty.2 hHNeZero
  exact ⟨h, _, hHNeZero, fun b hb => Nat.cast_injective ((hWeightEq b (mem_support_iff.2 hb)).trans
    (hWeightEq a ha).symm), hWeightEq a ha, hh⟩

private theorem descend_one_depth_step [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : CoordPolynomial K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : CoordPolynomial K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ exactWeight p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ frobeniusDepthLift p dep _ K Q' ∈ derivativeIdeal p 2 Q := by
  let y : CoordIndex dep := ⟨(l, dep l - 1), by show dep l - 1 < dep l; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by show dep l - 1 + 1 = dep l; omega
  have hy0 : y.1.2 ≠ 0 := by show dep l - 1 ≠ 0; omega
  obtain ⟨Q₁, γ₁, hQ₁, hGammaQ, hle₁, hBoundQ, hs₁⟩ :=
    exists_eliminant_top_coord hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := descend_of_top_coord_absent hy hy0 hQ₁ hGammaQ hs₁
  have hsq : (γ + 1) * γ ≤ ((N₁ : ℝ) + 1) * N₁ :=
    mul_le_mul (by linarith) hN (PolynomialElimination.weight_nonneg_of_ne_zero hQ hγ) (by positivity)
  refine ⟨Q', γ', hQ', hγ', by push_cast; linarith, ?_⟩
  exact (by norm_num : (1 : ℝ) + 1 = 2) ▸ derivative_ideal_le_of_mem hBoundQ hD'

theorem exists_bounded_homogeneous_lift (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hS) l (Finset.mem_univ l)
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_lift_depth_one h1 hQ hγ
    exact ⟨h, δ, hh, hδ, by exact_mod_cast hUpper8.trans_le hN, PolynomialElimination.self_mem_eliminationSpace (by norm_num) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_lift_depth_one h1 hQ hγ
      refine ⟨h, δ, hh, hδ, le_max_of_le_left ?_, PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
      exact_mod_cast hUpper8.trans_le hN
    push_neg at h1
    obtain ⟨l, hl⟩ := h1
    have hDepGeTwo : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      descend_one_depth_step hDepGeTwo hQ hγ hN (lt_of_le_of_lt (le_max_left _ _) hp)
    obtain ⟨hle, hDepthBound, hS'⟩ := PolynomialElimination.decrement_depth_props h0 hDepGeTwo hS
    obtain ⟨h, δ, hh, hδ, hHSpec, hb⟩ :=
      hκ p (lt_of_le_of_lt (le_max_right _ _) hp) K ι _ Q' γ' hDepthBound hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hHSpec.trans (le_max_right _ _), ?_⟩
    have key := derivative_ideal_le_of_mem hD (depth_lift_mem_derivative_ideal hle hb)
    rw [depth_lift_frobenius_lift hle hDepthBound h] at key
    convert key using 2; push_cast; ring

theorem mem_span_derivative_products {c γ δ : ℝ} {Q R : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K 1 γ) (hR : R ∈ exactWeight p dep K 1 δ)
    (h : R ∈ derivativeIdeal p c Q) :
    R ∈ Submodule.span K
      {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧ ∃ A ∈ weightAtMost p dep K 1 δ, x = D p K I Q * A} := by
  simpa only [mul_one, PolynomialElimination.comp_same_of_exactWeight hR] using PolynomialElimination.comp_mul_mem_span_of_elimination (δ := δ) hQ h 1

end AuxiliaryTheory.CoordinateModels.WittPolynomials
