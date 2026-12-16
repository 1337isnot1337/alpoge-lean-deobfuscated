/- Reading edition
Collects norm bounds for sums and products, properties of a constant extension monomial
and joined rays, rank subadditivity, and a final contradiction from low-rank
near-half-identity approximations.
-/

module
public import P.Auxiliary.K.KernelContractionControlledApprox
import P.Auxiliary.W.WeightPushforwardAndRankBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

lemma norm_sum_le_pow_two {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → LaurentPoly} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm2 D (f i) ≤ 2 ^ b) : norm2 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (norm_sum_le2 _ _).trans (sum_norm_le_of_card_bound ha hb)

lemma norm_prod_le_pow_two {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → LaurentPoly} (hb : ∀ i, norm2 D (f i) ≤ 2 ^ b) :
    norm2 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc norm2 D (∏ i, f i) ≤ ∏ i, norm2 D (f i) := norm_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => normOf_nonneg _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma norm_mul_le_pow_add {D a b : ℕ} {u v : LaurentPoly} (hu : norm2 D u ≤ 2 ^ a) (hWitness : norm2 D v ≤ 2 ^ b) :
    norm2 D (u * v) ≤ 2 ^ (a + b) := by
  exact SignedSumProduct.norm_mul_le_pow_add hu hWitness

lemma norm_mul_sign_le_pow_two {D a : ℕ} {u v : LaurentPoly} (hu : norm2 D u ≤ 2 ^ a) (hWitness : IsSign v) : norm2 D (u * v) ≤ 2 ^ a := by
  exact norm_mul_le2.trans (by simpa using mul_le_mul hu hWitness.norm_from_zero_le (normOf_nonneg _ _) (by positivity))

lemma norm_pow_two_mono {D a b : ℕ} {u : LaurentPoly} (hu : norm2 D u ≤ 2 ^ a) (h : a ≤ b) : norm2 D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma norm_sign_le_pow_two {D a : ℕ} {u : LaurentPoly} (hu : IsSign u) : norm2 D u ≤ 2 ^ a := by
  exact hu.norm_from_zero_le.trans (one_le_pow₀ (by norm_num))

def zeroVarMonomial (h : ℕ) : LaurentPoly := monomialOf (Finsupp.single 0 (h : ℤ))

lemma vars_in_range_zero_monomial (h : ℕ) : VarsInRange 0 1 (zeroVarMonomial h) := by
  refine supportedIn_monomial fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma norm_zero_monomial_le {D : ℕ} (hD : 0 < D) (h : ℕ) : norm2 D (zeroVarMonomial h) ≤ 2 ^ (h / D + 1) := by
  have hl : exponentWeight (Finsupp.single 0 (h : ℤ)) = h := by simp [exponentWeight, Finsupp.sum_single_index]
  rw [zeroVarMonomial, norm_monomial, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ CellAssignment O T LeftIndex Col : Type} [Fintype Γ] [Fintype CellAssignment] {B : ℕ} (e : Fin B → (CellAssignment ≃ O × T))
  {Ll : Γ → LeftIndex → CellAssignment → LaurentPoly} {Lr : Γ → Col → CellAssignment → LaurentPoly} {squareSlot : Fin B → Γ × O × O → T → T → LaurentPoly}

lemma mul_line_family (w : LaurentPoly) (xl : LeftIndex) (rightPoint : Col) :
    w * joinedRays e Ll Lr squareSlot xl rightPoint = joinedRays e (fun γ x s => w * Ll γ x s) Lr squareSlot xl rightPoint := by
  simp only [joinedRays, mul_sum, mul_assoc]

lemma vars_in_range_line_family {i : ℕ} (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (Lr γ x s))
    (hExpEqPow2 : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b)) (xl : LeftIndex) (rightPoint : Col) : VarsInRange 0 i (joinedRays e Ll Lr squareSlot xl rightPoint) := by
  exact VarsInRange.sum2 fun γ _ => VarsInRange.sum2 fun sg _ => (VarsInRange.mul (e1 _ _ _) (e2 _ _ _)).mul (VarsInRange.abelianProd fun c _ => hExpEqPow2 _ _ _ _)

lemma norm_line_family_le {D m g : ℕ} (n1 : ∀ γ x s, norm2 D (Ll γ x s) ≤ 2 ^ m) (hRightNorm : ∀ γ x s, norm2 D (Lr γ x s) ≤ 2 ^ m)
    (hSquareNorm : ∀ j z a b, norm2 D (squareSlot j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) (xl : LeftIndex) (rightPoint : Col) :
    norm2 D (joinedRays e Ll Lr squareSlot xl rightPoint) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → CellAssignment), norm2 D (Ll γ xl (sg 0) * Lr γ rightPoint (sg (.last B)) *
      ∏ c, squareSlot c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (norm_mul_le_pow_add (norm_mul_le_pow_add (n1 _ _ _) (hRightNorm _ _ _)) (norm_prod_le_pow_two fun c => hSquareNorm c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → CellAssignment) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → CellAssignment) = card CellAssignment ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := CellAssignment)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (norm_sum_le_pow_two hΓ fun γ => norm_sum_le_pow_two hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {Frame2 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma kernel_approx_reindex {Φ Φ' : Z → T → T → LaurentPoly} (H : kernelApprox Frame2 h i k c Φ Φ') (r : Z' → Z) :
    kernelApprox Frame2 h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.weighted_sum_reindex2 (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => IsSign.one2.varsInRange) fun _ _ _ => by simp
  exact (H'.reindex_endpoints (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma kernel_approx_diagonal {f f' : Z → LaurentPoly} (H : kernelApprox Frame2 h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    kernelApprox Frame2 h i k c (fun z (a b : T) => f z * indicator2 (a = b)) fun z a b => f' z * indicator2 (a = b) := by
  have H' := H.weighted_sum_reindex2 (m := 0) (T' := T) (A := Unit) (fun _ a b _ => indicator2 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (IsSign.indicator2 _).varsInRange) fun _ _ _ => by simpa using norm_indicator_le_one _
  exact (H'.reindex_endpoints (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma matrix_rank_add_le2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rho_mono (Frame2 : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : Frame2.ρ h i ≤ Frame2.ρ h j := by
  exact Frame2.rho_mono_stage h hij

lemma combine_half_identity_approximations {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, IsNearInteger (2 * k₀ / 2 ^ s) (indicator2 (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : IsCompatible2 s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, IsNearInteger (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : IsCompatible2 s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, IsNearInteger (2 * r / 2 ^ s) (indicator2 (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast matrix_rank_add_le2 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).add_right2 (D₁ x y))).trans
      ((hc₂ x y).add_right2 (D₁ x y))
    have c' := c.add_right2 (-A₄ x y)
    rw [show indicator2 (x = y) / 2 + A₄ x y + -A₄ x y = indicator2 (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma no_low_rank_half_identity_approx {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, IsNearInteger (2 * r / 2 ^ s) (indicator2 (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (auxiliary_structure_of_components : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, IsNearInteger (1 / (16 * card X)) (indicator2 (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := card_le_rank_mul_of_close_half_id A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have hTwoPowLeRankMul : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA hTwoPowLeRankMul
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast auxiliary_structure_of_components
  push_cast at hg
  have hRankUpper := hTwoPowLeRankMul.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hRankUpper
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := hRankUpper
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
