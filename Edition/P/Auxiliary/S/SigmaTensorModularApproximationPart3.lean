/- Reading edition
Defines word tensors as products of a family along a word and their sigma packaging, then
shows controlled integral approximations of word tensors assemble into a modular
approximation of powers of the sigma tensor.
-/

module

public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ApproximationBounds3
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

def wordTensor (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def wordSigmaTensor {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  sigmaTensor (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem word_sigma_tensor_apply (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι)
    (x : ∀ s, Fin n → X s) : wordSigmaTensor B (fun s k => ⟨w k, x s k⟩) = B w x :=
  sigmaTensor_mk B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem common_word_or_zero (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, wordSigmaTensor B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, scale2 n (sigmaTensor (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := exists_mk_of_sigmaTensor_ne_zero h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k => exists_mk_of_sigmaTensor_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (e k) s⟩

omit [∀ s, Fintype (X s)] in
theorem sigma_tensor_pow_apply (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    scale2 n (sigmaTensor (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = wordTensor a w x :=
  prod_congr rfl fun k _ => sigmaTensor_mk a (w k) fun s => x s k

omit [Nonempty P] in
theorem word_sigma_tensor_val_le {Q : Type} (F : TensorValuation Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ)
    (p : P → Q) {s : ℝ} (hB : ∀ w, B w ≠ 0 → F.val (mkLabeled (B w) p) ≤ s) (h0 : wordSigmaTensor B ≠ 0) :
    F.val (mkLabeled (wordSigmaTensor B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := not_lt.1 fun hs => h0 (funext fun z => by
    simp [wordSigmaTensor, sigmaTensor, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.nonneg2 _).trans (hB w hw))])
  have hr : RatRestricts (wordSigmaTensor B) (sigmaTensor B) :=
    RatRestricts.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
  refine (F.upper_companion hr p).trans ((F.val_pi_le _ p hs fun w => ?_).trans_eq ?_)
  · exact (eq_or_ne (B w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) (hB w)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

def ControlledApprox (F : Flat) (p : P → EuclideanPlane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (mkLabeled B p) ≤ s)

theorem controlled_approx_sigma_tensor_pow {F : Flat} {p : P → EuclideanPlane} {a : ι → (∀ s, X s) → ℚ}
    {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ} {N : ℚ} {E s : ℝ}
    (h : ∀ w, ControlledApprox F p (wordTensor a w) (B w) N E s) :
    ControlledApprox F p (scale2 n (sigmaTensor (X := fun _ => X) a)) (wordSigmaTensor B) N E
      (s + Flat.halfSupportIntegral p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => Integral.sigmaTensor (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · rcases common_word_or_zero z with ⟨w, x, rfl⟩ | h0
    · rw [word_sigma_tensor_apply]; exact (h w).2.1 x
    · simp [h0.1 B, Real.exp_nonneg]
  · rcases common_word_or_zero z with ⟨w, x, rfl⟩ | h0
    · rw [sigma_tensor_pow_apply, word_sigma_tensor_apply]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [h0.1 B, h0.2 a]⟩
  · rw [← F.g_eq_half_support_integral p]; exact word_sigma_tensor_val_le F.toTensorValuation B p (fun w => (h w).2.2.2) h0

theorem modular_approx_sigma_tensor {F : Flat} (hF : F.PositivelyHomogeneous) (p : P → EuclideanPlane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (hExistsWitness2 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, ControlledApprox F p (wordTensor a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (hMonotone3 : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(wordTensor a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.ModularTensorApproximation (mkLabeled (sigmaTensor (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.halfSupportIntegral p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using hExistsWitness2
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => wordSigmaTensor (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := controlled_approx_sigma_tensor_pow (hB m hm ℓ hℓ)
    exact ⟨h.1, h.2.1, h.2.2.1, fun h0 => (hF (mkLabeled (wordSigmaTensor (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (h.2.2.2 h0) ht).trans_eq (by ring))⟩
  · rcases common_word_or_zero z with ⟨w, x, rfl⟩ | h0
    · simp only [mkLabeled, sigma_tensor_pow_apply]; exact hMonotone3 m hm w x
    · simp only [mkLabeled, h0.2 a, Rat.cast_zero, abs_zero, zero_mul]
      exact prod_nonneg fun _ _ => by positivity

end AuxiliaryTheory.PlanarValuation.ApproximationBounds3
