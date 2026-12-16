/- Reading edition
Defines rank-controlled approximation of kernel contractions after prefix truncation,
proves monotonicity, transitivity, flat and gadget steps, and chains them along line
families and bounded product expansions into near-integer low-rank estimates.
-/

module

public import P.Auxiliary.L.LowRankTensorDecompositions
import P.Auxiliary.T.TransferRecursionAndWeightedPathSums
import P.Auxiliary.T.TriStateIndicatorSums

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (Frame2 : Frame) (h i : ℕ) : ℝ := 2 * (2 * (Frame2.D * h) + 1) ^ i

section
variable {Z T LeftIndex Col : Type} [Fintype Z] [Fintype T]
structure KernelTestBounds (D i c : ℕ) (n : ℝ) (L : LeftIndex → Col → Z → T → T → LaurentPoly) : Prop where
  varsInRange : ∀ xl rightPoint z hTLeL tr, VarsInRange 0 i (L xl rightPoint z hTLeL tr)
  norm : ∀ xl rightPoint, ∑ z, ∑ hTLeL, ∑ tr, norm2 D (L xl rightPoint z hTLeL tr) ≤ 2 ^ c
  left : HasRankAtMost n fun (p : LeftIndex × T) (q : Col × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : HasRankAtMost n fun (p : LeftIndex × Z × T) (q : Col × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def contractKernel (L : LeftIndex → Col → Z → T → T → LaurentPoly) (Φ : Z → T → T → LaurentPoly) (xl : LeftIndex) (rightPoint : Col) : LaurentPoly :=
  ∑ z, ∑ hTLeL, ∑ tr, L xl rightPoint z hTLeL tr * Φ z hTLeL tr
end

def IsCompatible2 {LeftIndex Col : Type} [Fintype Col] (s h k : ℕ) (r : ℝ) (A B : LeftIndex → Col → ℚ) : Prop :=
  ∃ Db : Matrix LeftIndex Col ℚ, (Db.rank : ℝ) ≤ r ∧ (∀ x y, |Db x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, IsNearInteger (2 * k / 2 ^ s) (A x y) (B x y + Db x y)

namespace IsCompatible2
variable {LeftIndex Col : Type} [Fintype Col] {s h k k' : ℕ} {r r' : ℝ} {A B C : LeftIndex → Col → ℚ}
lemma mono (H : IsCompatible2 s h k r A B) (e : r ≤ r') : IsCompatible2 s h k r' A B := by
  obtain ⟨Db, h1, h2, h3⟩ := H
  exact ⟨Db, h1.trans e, h2, h3⟩
lemma of_entrywise_approx (hr : 0 ≤ r) (H : ∀ x y, IsNearInteger (2 * k / 2 ^ s) (A x y) (B x y)) : IsCompatible2 s h k r A B :=
    by
  exact ⟨0, by simpa using hr, fun _ _ => by rw [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_pointwise_eq (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : IsCompatible2 s h k r A B := by
  exact of_entrywise_approx hr fun x y => by rw [H]; exact IsNearInteger.refl2 (by positivity) _
lemma congr {A' B' : LeftIndex → Col → ℚ} (H : IsCompatible2 s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    IsCompatible2 s h k r A' B' := by
  obtain ⟨Db, h1, h2, h3⟩ := H
  exact ⟨Db, h1, h2, fun x y => by rw [e, e']; exact h3 x y⟩
lemma trans (H : IsCompatible2 s h k r A B) (H' : IsCompatible2 s h k' r' B C) : IsCompatible2 s h (k + k') (r + r') A C := by
  obtain ⟨D1, r1, hFirstEstimate, c1⟩ := H
  obtain ⟨D2, r2, hSecondEstimate, c2⟩ := H'
  refine ⟨D1 + D2, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (matrix_rank_add_le D1 D2)).trans (by push_cast; exact add_le_add r1 r2)
  · rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := hFirstEstimate x y
    have := hSecondEstimate x y
    push_cast
    linarith
  · convert (c1 x y).trans ((c2 x y).add_right2 (D1 x y)) using 1
    all_goals first | (rw [Matrix.add_apply]; ring) | (push_cast; ring)
end IsCompatible2

lemma Frame.rho_mono_stage (Frame2 : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : Frame2.ρ h i ≤ Frame2.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

section
variable {Z T LeftIndex Col : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : LeftIndex → Col → Z → T
    → T → LaurentPoly}
  {Φ : Z → T → T → LaurentPoly}
lemma KernelTestBounds.mono (H : KernelTestBounds D i c n L) (e : i ≤ i') (e' : c ≤ c') : KernelTestBounds D i' c' n L := by
  exact ⟨fun _ _ _ _ _ => (H.varsInRange _ _ _ _ _).mono le_rfl e,
    fun xl rightPoint => (H.norm xl rightPoint).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma KernelTestBounds.nonneg2 (H : KernelTestBounds D i c n L) : 0 ≤ n := by
  exact H.left.nonneg2
private lemma KernelTestBounds.correction_rank_bound_nonneg (H : KernelTestBounds D i c n L) (Frame2 : Frame) (h j k : ℕ) :
    0 ≤ k * Frame2.ρ h j * n * card T / 2 ^ Frame2.Δ := by
  have := H.nonneg2
  unfold Frame.ρ
  positivity
lemma KernelTestBounds.contract_support_bound (H : KernelTestBounds D i c n L) (e : i ≤ i') (he : ∀ z a b, VarsInRange 0 i' (Φ z a b)) (xl rightPoint) :
    VarsInRange 0 i' (contractKernel L Φ xl rightPoint) := by
  unfold contractKernel
  exact VarsInRange.sum2 fun z _ => VarsInRange.sum2 fun a _ => VarsInRange.sum2 fun b _ => ((H.varsInRange _ _ _ _ _).mono le_rfl e).mul
      (he z a b)
lemma KernelTestBounds.norm_contract_le (H : KernelTestBounds D i c n L) (hn : ∀ z a b, norm2 D (Φ z a b) ≤ 2 ^ m) (xl rightPoint) :
    norm2 D (contractKernel L Φ xl rightPoint) ≤ 2 ^ (c + m) := by
  unfold contractKernel
  refine ((norm_sum_le2 _ _).trans (sum_le_sum fun z _ => (norm_sum_le2 _ _).trans
    (sum_le_sum fun a _ => norm_sum_le2 _ _))).trans ?_
  have := sum_norm_mul_le_pow_add (D := D) (L := fun a : Z × T × T => L xl rightPoint a.1 a.2.1 a.2.2)
    (M := fun a (_ : Unit) => Φ a.1 a.2.1 a.2.2)
    (by simpa only [Fintype.sum_prod_type] using H.norm xl rightPoint) fun a => by simpa using hn _ _ _
  simpa [Fintype.sum_prod_type] using this
private lemma contract_sum_mul_eq_sum_prod {Y : Type} [Fintype Y] (M G : Z → T → T → Y → LaurentPoly) (xl rightPoint) :
    contractKernel L (fun z a b => ∑ y, M z a b y * G z a b y) xl rightPoint = ∑ q : (Z × T × T) × Y,
      L xl rightPoint q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 :=
          by
  simp only [contractKernel, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma KernelTestBounds.sum_norm_mul_le_two_pow_add {Y : Type} [Fintype Y] (H : KernelTestBounds D i c n L) {M : Z → T → T → Y → LaurentPoly}
    (hn : ∀ z a b, ∑ y, norm2 D (M z a b y) ≤ 2 ^ m) (xl rightPoint) : ∑ q : (Z × T × T) × Y,
      norm2 D (L xl rightPoint q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_norm_mul_le_pow_add (L := fun a : Z × T × T => L xl rightPoint a.1 a.2.1 a.2.2)
    (M := fun a y => M a.1 a.2.1 a.2.2 y) (by simpa only [Fintype.sum_prod_type] using H.norm xl rightPoint)
    fun a => hn _ _ _
private lemma KernelTestBounds.contract_separation_left {n' : ℝ} (H : KernelTestBounds D i c n L) (hl : HasRankAtMost n' fun a (q : Z × T) => Φ q.1 a q.2)
    :
    HasRankAtMost (n * n') (contractKernel L Φ) := by
  refine ((H.left.mul (hl.comp Prod.snd Prod.snd)).sum2).congr fun x y => ?_
  simp only [contractKernel, Fintype.sum_prod_type]
  exact sum_comm
private lemma KernelTestBounds.contract_separation_right {n' : ℝ} (H : KernelTestBounds D i c n L) (hr : HasRankAtMost n' fun (q : Z × T) b => Φ q.1 q.2
    b) :
    HasRankAtMost (n * n') (contractKernel L Φ) := by
  refine ((H.right.mul (hr.comp Prod.snd Prod.snd)).sum2).congr fun x y => ?_
  simp only [contractKernel, Fintype.sum_prod_type]
private lemma KernelTestBounds.filtered_contract_rank_and_abs_le [Fintype LeftIndex] [Fintype Col] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : KernelTestBounds D i c n L) (hD
    : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, VarsInRange 0 i (Φ z a b)) (hn : ∀ z a b, norm2 D (Φ z a b) ≤ 2 ^ m) (hc : c +
        m ≤ h)
    (hw : HasRankAtMost n' (contractKernel L Φ)) :
    ((Matrix.of fun x y => frameEval H i (contractKernel L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |frameEval H i (contractKernel L Φ x y)| ≤ 2 ^ h := by
  have hContractSupport := fun x y => hL.contract_support_bound le_rfl he x y
  have nb : ∀ x y, norm2 D (contractKernel L Φ x y) ≤ 2 ^ h := fun x y =>
    (hL.norm_contract_le hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => by exact_mod_cast (abs_truncEval_le_norm hi (hContractSupport x y)).trans (nb x y)⟩
  have := rank_filtered_matrix_le (PrefixBounded H i) _ hw hContractSupport fun x y e he => stage_sequence_length_le hD (nb x y) he
  push_cast at this
  exact this
end

section
variable {Z Z' T T' A LeftIndex Col : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D
    i c m : ℕ}
  {n : ℝ} {L : LeftIndex → Col → Z' → T' × T → T' × T → LaurentPoly} {M : Z' → T' → T' → A → LaurentPoly}
private def pushforwardTestKernel (L : LeftIndex → Col → Z' → T' × T → T' × T → LaurentPoly) (M : Z' → T' → T' → A → LaurentPoly)
    (r : Z' → T' → T' → A → Z) (xl : LeftIndex) (rightPoint : Col) (z : Z) (a b : T) : LaurentPoly :=
  weightPushforward (fun q : (Z' × T' × T') × A => L xl rightPoint q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma contract_eq_contract_pushforward (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → LaurentPoly) (xl rightPoint) :
    contractKernel L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl rightPoint = contractKernel (pushforwardTestKernel L M
        r) Φ xl rightPoint := by
  refine (contract_sum_mul_eq_sum_prod (L := L) (fun z a b y => M z a.1 b.1 y) (fun z a b y => Φ (r z a.1 b.1 y) a.2
      b.2)
    xl rightPoint).trans ?_
  rw [sum_extract_paired_coordinates]
  conv_rhs => rw [contractKernel, sum_rotate_three]
  simp only [pushforwardTestKernel, sum_weight_pushforward_mul]

private lemma KernelTestBounds.weighted_sum_reindex2 (H : KernelTestBounds D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, VarsInRange 0 i (M z a
    b y))
    (hn : ∀ z a b, ∑ y, norm2 D (M z a b y) ≤ 2 ^ m) : KernelTestBounds D i (c + m) (card T' * n) (pushforwardTestKernel L M r) :=
        by
  refine ⟨fun xl rightPoint z a b => support_range_weight_pushforward (fun q => (H.varsInRange _ _ _ _ _).mul (he _ _ _ _)) _ _, fun xl rightPoint =>
      ?_, ?_, ?_⟩
  · unfold pushforwardTestKernel
    rw [sum_rotate_three]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_norm_weight_pushforward_le _ _).trans ?_
    have := H.sum_norm_mul_le_two_pow_add (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl rightPoint
    rw [sum_extract_paired_coordinates] at this
    exact this
  · refine (HasRankAtMost.pairing_radical_bound fun t : T' => ((H.left.comp (fun x : LeftIndex × T => (x.1, (t, x.2)))
      fun y : (Col × Z × T) × (Z' × T' × A) => (y.1.1, y.2.1, (y.2.2.1, y.1.2.2))).mul_right2
      fun y => M y.2.1 t y.2.2.1 y.2.2.2 * indicator2 (y.1.2.1 = r y.2.1 t y.2.2.1
          y.2.2.2)).sum_right_coordinate).congr
      fun x y => ?_
    simp only [pushforwardTestKernel, weightPushforward, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · refine (HasRankAtMost.pairing_radical_bound fun t : T' => ((H.right.swap.comp (fun y : Col × T => (y.1, (t, y.2)))
      fun x : (LeftIndex × Z × T) × (Z' × T' × A) => (x.1.1, x.2.1, (x.2.2.1, x.1.2.2))).mul_right2
      fun x => M x.2.1 x.2.2.1 t x.2.2.2 * indicator2 (x.1.2.1 = r x.2.1 x.2.2.1 t
          x.2.2.2)).sum_right_coordinate.swap).congr
      fun x y => ?_
    simp only [pushforwardTestKernel, weightPushforward, Fintype.sum_prod_type]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

def kernelApprox (Frame2 : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → LaurentPoly) :
    Prop :=
  ∀ (LeftIndex Col : Type) [Fintype LeftIndex] [Fintype Col] (n : ℝ) (L : LeftIndex → Col → Z → T → T → LaurentPoly), KernelTestBounds Frame2.D i c n L
      →
    IsCompatible2 Frame2.s h k (k * Frame2.ρ h (i + k) * n * card T / 2 ^ Frame2.Δ)
      (fun xl rightPoint => frameEval Frame2.H i (contractKernel L Φ xl rightPoint)) fun xl rightPoint => frameEval Frame2.H (i + k) (contractKernel L Φ' xl rightPoint)

namespace kernelApprox
variable {Frame2 : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' thirdMap : Z → T → T → LaurentPoly}
lemma refl2 (Φ : Z → T → T → LaurentPoly) : kernelApprox Frame2 h i 0 c Φ Φ := by
  intro _ _ _ _ _ _ _
  exact IsCompatible2.of_pointwise_eq (by simp) fun _ _ => rfl
lemma mono (H : kernelApprox Frame2 h i k c Φ Φ') (e : c' ≤ c) : kernelApprox Frame2 h i k c' Φ Φ' := by
  intro _ _ _ _ n L hL
  exact H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ leftMap2} (H : kernelApprox Frame2 h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, leftMap2 z a b
    = Φ' z a b) :
    kernelApprox Frame2 h i k c Ψ leftMap2 := by
  rwa [funext₃ e, funext₃ e']
lemma trans (H : kernelApprox Frame2 h i k c Φ Φ') (H' : kernelApprox Frame2 h (i + k) k' c Φ' thirdMap) : kernelApprox Frame2 h i (k + k') c Φ thirdMap
    := by
  intro LeftIndex Col _ _ n L hL
  have h1 := H LeftIndex Col n L hL
  have h2 := H' LeftIndex Col n L (hL.mono (Nat.le_add_right _ _) le_rfl)
  rw [← add_assoc]
  refine (h1.trans h2).mono ?_
  have := hL.nonneg2
  have := Frame2.rho_mono_stage h (Nat.le_add_right (i + k) k')
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
lemma trivial_extension2 {h'} (hF : Frame2.Flat i (i + k) h') (he : ∀ z a b, VarsInRange 0 i (Φ z a b)) : kernelApprox Frame2 h i k c Φ Φ :=
    by
  intro _ _ _ _ n L hL
  exact IsCompatible2.of_pointwise_eq (hL.correction_rank_bound_nonneg Frame2 h _ k) fun x y => (evaluation_eq_of_flat_interval hF (hL.contract_support_bound le_rfl he x
      y)).symm
lemma step_of_flat_evaluation {m h'} (hF : Frame2.Flat i (i + 1) h') (hE : ∀ z a b, AgreesOffVar i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, VarsInRange 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, norm2 Frame2.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + Frame2.s ≤ h') :
    kernelApprox Frame2 h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  refine IsCompatible2.of_entrywise_approx (hL.correction_rank_bound_nonneg Frame2 h _ 1) fun x y => ?_
  have e : AgreesOffVar i (contractKernel L Φ' x y) (contractKernel L Φ x y) := by
    unfold contractKernel
    exact AgreesOffVar.sum2 fun z _ => AgreesOffVar.sum2 fun a _ => AgreesOffVar.sum2 fun b _ => (AgreesOffVar.refl2 _).mul (hE z a b)
  have := e.frameEval (H := Frame2.H) 1
  rw [one_mul, one_mul] at this
  rw [← this]
  refine (trunc (s := Frame2.s) (hL.contract_support_bound (Nat.le_succ i) he x y) (hL.norm_contract_le hn x y) ?_).mono ?_
  · rw [hF.2.2 i le_rfl (Nat.lt_succ_self i)]; omega
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    norm_num
lemma split_gadget_step {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : GadgetParams} (hF : Frame2.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → LaurentPoly) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → TriState → LaurentPoly)
    (hL : ∀ z a b y, VarsInRange 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, norm2 Frame2.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, IsSplitGadget Frame2.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + Frame2.s ≤ h') (hp : p.AdmissibleScale h' u σ) :
    kernelApprox Frame2 h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, indicator2 (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n paddedTensor hC
  obtain ⟨hWidthLower2, hSlotBound5, hGaugeSpec⟩ := hF.height_bounds le_rfl (Nat.lt_succ_self i)
  refine IsCompatible2.of_entrywise_approx (hC.correction_rank_bound_nonneg Frame2 h _ 1) fun x y => ?_
  rw [contract_sum_mul_eq_sum_prod, contract_sum_mul_eq_sum_prod]
  exact (filtered_truncation_mod_one (fun q : (Z × T × T) × Y => paddedTensor x y q.1.1 q.1.2.1 q.1.2.2 * L q.1.1 q.1.2.1 q.1.2.2
      q.2)
    (fun q => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2) hWidthLower2 hSlotBound5 hGaugeSpec
    (fun q => (hC.varsInRange _ _ _ _ _).mul (hL _ _ _ _)) (hC.sum_norm_mul_le_two_pow_add hn x y) (fun q => hg _ _ _ _) hU
        (by omega) hp).mono
    (by simp)
lemma drop {m : ℕ} {dropPoly right2 : Z → T → T → LaurentPoly} (hF : Frame2.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + dropPoly z a b + right2 z a b)
    (he : ∀ z a b, VarsInRange 0 i (Φ' z a b) ∧ VarsInRange 0 i (dropPoly z a b) ∧ VarsInRange 0 i (right2 z a b))
    (hn : ∀ z a b, norm2 Frame2.D (dropPoly z a b) ≤ 2 ^ m ∧ norm2 Frame2.D (right2 z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : HasRankAtMost (card T / 2 ^ Frame2.Δ) fun a (q : Z × T) => dropPoly q.1 a q.2)
    (hr : HasRankAtMost (card T / 2 ^ Frame2.Δ) fun (q : Z × T) b => right2 q.1 q.2 b) : kernelApprox Frame2 h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  obtain ⟨l1, hLeftSpec⟩ := hL.filtered_contract_rank_and_abs_le Frame2.D_pos hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1)
      hc
    (hL.contract_separation_left hl)
  obtain ⟨r1, r2⟩ := hL.filtered_contract_rank_and_abs_le Frame2.D_pos hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2)
      hc
    (hL.contract_separation_right hr)
  refine ⟨Matrix.of (fun x y => frameEval Frame2.H i (contractKernel L dropPoly x y)) + Matrix.of fun x y => frameEval Frame2.H i
      (contractKernel L right2 x y),
    ?_, fun x y => ?_, fun x y => ?_⟩
  · have h3 : 0 ≤ n * (card T / 2 ^ Frame2.Δ) := mul_nonneg hL.nonneg2 (by positivity)
    calc _ ≤ ((Matrix.of fun x y => frameEval Frame2.H i (contractKernel L dropPoly x y)).rank : ℝ) +
          (Matrix.of fun x y => frameEval Frame2.H i (contractKernel L right2 x y)).rank := by
          exact_mod_cast matrix_rank_add_le _ _
      _ ≤ _ := add_le_add l1 r1
      _ = Frame2.ρ h i * (n * (card T / 2 ^ Frame2.Δ)) := by unfold Frame.ρ; ring
      _ ≤ Frame2.ρ h (i + 1) * (n * (card T / 2 ^ Frame2.Δ)) :=
          mul_le_mul_of_nonneg_right (Frame2.rho_mono_stage h (Nat.le_succ i)) h3
      _ = _ := by ring
  · rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℚ) ^ h + 2 ^ h := add_le_add (hLeftSpec x y) (r2 x y)
      _ = _ := by push_cast; ring
  · have : contractKernel L Φ x y = contractKernel L Φ' x y + contractKernel L dropPoly x y + contractKernel L right2 x y := by
      simp only [contractKernel, e, mul_add, sum_add_distrib]
    dsimp only
    rw [evaluation_eq_of_flat_interval hF (hL.contract_support_bound le_rfl (fun z a b => (he z a b).1) x y), this]
    simp only [frameEval, weightedEval_add, Matrix.add_apply, Matrix.of_apply, add_assoc]
    exact IsNearInteger.refl2 (by positivity) _
lemma weighted_sum_reindex2 {A : Type} [Fintype A] {m : ℕ} (H : kernelApprox Frame2 h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    LaurentPoly)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, VarsInRange 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, norm2 Frame2.D (M z a b y) ≤ 2 ^ m) :
    kernelApprox Frame2 h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L hL
  have e : (k : ℝ) * Frame2.ρ h (i + k) * n * card (T' × T) / 2 ^ Frame2.Δ =
      k * Frame2.ρ h (i + k) * (card T' * n) * card T / 2 ^ Frame2.Δ := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [e]
  exact (H _ _ _ _ (hL.weighted_sum_reindex2 r he hn)).congr (fun x y => by rw [contract_eq_contract_pushforward r Φ])
    fun x y => by rw [contract_eq_contract_pushforward r Φ']
lemma reindex_endpoints (H : kernelApprox Frame2 h i k c Φ Φ') (e : T' ≃ T) :
    kernelApprox Frame2 h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro LeftIndex Col _ _ n L hL
  have hL' : KernelTestBounds Frame2.D i c n fun xl rightPoint z a b => L xl rightPoint z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.varsInRange _ _ _ _ _, fun xl rightPoint => Eq.trans_le (sum_congr rfl fun z _ => (sum_congr
        rfl fun a _ =>
      e.symm.sum_comp fun b => norm2 Frame2.D (L xl rightPoint z (e.symm a) b)).trans
      (e.symm.sum_comp fun a => ∑ b, norm2 Frame2.D (L xl rightPoint z a b))) (hL.norm xl rightPoint),
      hL.left.comp (fun p : LeftIndex × T => (p.1, e.symm p.2)) fun q : Col × Z × T => (q.1, q.2.1, e.symm
          q.2.2),
      hL.right.comp (fun p : LeftIndex × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : Col × T => (q.1,
          e.symm q.2)⟩
  rw [Fintype.card_congr e]
  refine (H _ _ n _ hL').congr (fun x y => ?_) fun x y => ?_ <;> simp only [contractKernel] <;> congr 1 <;>
    exact sum_congr rfl fun z _ => Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
        by simp
end kernelApprox

def joinedRays {Γ CellAssignment O T LeftIndex Col : Type} [Fintype Γ] [Fintype CellAssignment] {B : ℕ} (e : Fin B → (CellAssignment ≃ O × T))
    (Ll : Γ → LeftIndex → CellAssignment → LaurentPoly) (Lr : Γ → Col → CellAssignment → LaurentPoly) (squareSlot : Fin B → Γ × O × O → T → T → LaurentPoly) (xl : LeftIndex)
        (rightPoint : Col) : LaurentPoly :=
  ∑ γ, ∑ sg : Fin (B + 1) → CellAssignment, Ll γ xl (sg 0) * Lr γ rightPoint (sg (.last B)) *
    ∏ c, squareSlot c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ CellAssignment O T LeftIndex Col : Type} [Fintype Γ] [Fintype CellAssignment] [Fintype O] [Fintype T]
private def reindexCellKernel (e : CellAssignment ≃ O × T) (C : Γ × O × O → T → T → LaurentPoly) (γ : Γ) (s s' : CellAssignment) : LaurentPoly :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def endpointTestKernel (e : CellAssignment ≃ O × T) (Ll : Γ → LeftIndex → CellAssignment → LaurentPoly) (R : Γ → Col → CellAssignment → LaurentPoly) (xl : LeftIndex) (rightPoint :
    Col)
    (z : Γ × O × O) (a b : T) : LaurentPoly := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 rightPoint (e.symm (z.2.2, b))

private lemma sum_eq_sum_endpoint_states {K : Type} [AddCommMonoid K] (e : CellAssignment ≃ O × T) (G : Γ → CellAssignment → CellAssignment → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s
        s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private lemma contract_endpoint_test_eq (e : CellAssignment ≃ O × T) (Ll : Γ → LeftIndex → CellAssignment → LaurentPoly) (R : Γ → Col → CellAssignment → LaurentPoly)
    (C : Γ × O × O → T → T → LaurentPoly) (xl rightPoint) :
    contractKernel (endpointTestKernel e Ll R) C xl rightPoint = ∑ γ, ∑ s', (∑ s, Ll γ xl s * reindexCellKernel e C γ s s') * R γ rightPoint s' := by
  have := sum_eq_sum_endpoint_states e fun γ s s' => Ll γ xl s * R γ rightPoint s' * reindexCellKernel e C γ s s'
  simp only [reindexCellKernel, Equiv.apply_symm_apply, Prod.mk.eta] at this
  simp only [contractKernel, endpointTestKernel, reindexCellKernel, sum_mul]
  rw [this]
  exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by ring)

private lemma kernel_test_bounds_of_factor_bounds {D i g a b : ℕ} (e : CellAssignment ≃ O × T) {Ll : Γ → LeftIndex → CellAssignment → LaurentPoly} {R : Γ → Col → CellAssignment →
    LaurentPoly}
    (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (R γ x s)) (n1 : ∀ γ x s, norm2 D (Ll γ x
        s) ≤ 2 ^ a)
    (hRightNorm : ∀ γ x s, norm2 D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) :
    KernelTestBounds D i (g + g + g + (a + b)) (card (Γ × O)) (endpointTestKernel e Ll R) := by
  refine ⟨fun _ _ z _ _ => (e1 _ _ _).mul (e2 _ _ _), fun xl rightPoint => ?_,
    HasRankAtMost.index (fun (j : Γ × O) (p : LeftIndex × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
      (fun q : Col × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1,
          q.2.1.2.1),
    (HasRankAtMost.index (fun (j : Γ × O) (q : Col × T) => R j.1 q.1 (e.symm (j.2, q.2)))
      (fun p : LeftIndex × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
      fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _⟩
  refine (sum_eq_sum_endpoint_states e fun γ s s' => norm2 D (Ll γ xl s * R γ rightPoint s')).trans_le ?_
  have := sum_norm_le_of_card_bound (D := D) (f := fun p : Γ × CellAssignment × CellAssignment => Ll p.1 xl p.2.1 * R p.1 rightPoint p.2.2)
    (g := g + g + g) (m := a + b) (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact (Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS)).trans_eq (by ring))
    fun p => norm_mul_le_pow_add (n1 _ _ _) (hRightNorm _ _ _)
  simpa only [Fintype.sum_prod_type] using this

private lemma controlled_approx_chain_recursion {Frame2 : Frame} [Fintype LeftIndex] [Fintype Col] {B h i k c l m g : ℕ} (e : Fin B →
    (CellAssignment ≃ O × T))
    (Ll : Γ → LeftIndex → CellAssignment → LaurentPoly) (Lr : Γ → Col → CellAssignment → LaurentPoly) (squareSlot crossSlot : Fin B → Γ × O × O → T → T → LaurentPoly)
    (H : ∀ j, kernelApprox Frame2 h (i + j.1 * k) k c (squareSlot j) (crossSlot j))
    (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (Lr γ x s)) (hExpEqPow2 : ∀ j z a b, VarsInRange 0 i (squareSlot
        j z a b))
    (hPenaltyBound : ∀ j z a b, VarsInRange 0 (i + (j.1 + 1) * k) (crossSlot j z a b))
    (n1 : ∀ γ x s, norm2 Frame2.D (Ll γ x s) ≤ 2 ^ l) (hRightNorm : ∀ γ x s, norm2 Frame2.D (Lr γ x s) ≤ 2 ^ m)
    (hSquareNorm : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m) (hLiftBound9 : ∀ j z a b, norm2 Frame2.D (crossSlot j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    IsCompatible2 Frame2.s h (B * k) (B * k * Frame2.ρ h (i + B * k) * card Γ * card CellAssignment / 2 ^ Frame2.Δ)
      (fun xl rightPoint => frameEval Frame2.H i (∑ γ, ∑ s, Ll γ xl s * transfer2 (fun j => reindexCellKernel (e j) (squareSlot j) γ) (Lr γ
          rightPoint) s))
      fun xl rightPoint => frameEval Frame2.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * transfer2 (fun j => reindexCellKernel (e j) (crossSlot j) γ) (Lr γ rightPoint) s) := by
  induction B generalizing i l Ll with
  | zero => exact IsCompatible2.of_pointwise_eq (by simp) fun _ _ => by simp [transfer2]
  | succ B ih =>
    have hsg : card CellAssignment = card O * card T := by rw [Fintype.card_congr (e 0), Fintype.card_prod]
    have hZeroIndexCond : ∀ z a b, VarsInRange 0 (i + k) (crossSlot 0 z a b) := by simpa using hPenaltyBound 0
    have h0 := H 0 _ _ _ _ ((kernel_test_bounds_of_factor_bounds (e 0) (R := fun γ x => transfer2 (fun j => reindexCellKernel (e j.succ) (squareSlot
        j.succ) γ) (Lr γ x))
      e1 (fun γ x s => transfer_support_bounds (fun j _ _ => hExpEqPow2 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => transfer_norm_bound hS (fun j _ _ => hSquareNorm _ _ _ _) (hRightNorm γ x) s) hΓ hS).mono (Nat.le_add_right
          _ _)
      (by rw [add_one_mul] at hc; linarith))
    simp only [Fin.val_zero, zero_mul, add_zero] at h0
    have h1 := h0.congr (fun x y => by simp only [contract_endpoint_test_eq, sum_mul_transfer_succ])
      (A' := fun xl rightPoint => frameEval Frame2.H i (∑ γ, ∑ s, Ll γ xl s * transfer2 (fun j => reindexCellKernel (e j) (squareSlot j) γ)
          (Lr γ rightPoint) s))
      (B' := fun xl rightPoint => frameEval Frame2.H (i + k) (∑ γ, ∑ s', (∑ s, Ll γ xl s * reindexCellKernel (e 0) (crossSlot 0) γ s s')
          *
        transfer2 (fun j => reindexCellKernel (e j.succ) (squareSlot j.succ) γ) (Lr γ rightPoint) s')) fun x y =>
            by simp only [contract_endpoint_test_eq]
    have ih' := ih (i := i + k) (l := g + l + m) (e := fun j => e j.succ) (squareSlot := fun j => squareSlot j.succ)
      (crossSlot := fun j => crossSlot j.succ) (Ll := fun γ x s' => ∑ s, Ll γ x s * reindexCellKernel (e 0) (crossSlot 0) γ s s')
      (fun j => by
        have := H j.succ
        rwa [Fin.val_succ, show i + (j.1 + 1) * k = i + k + j.1 * k by ring] at this)
      (fun γ x s' => VarsInRange.sum2 fun s _ => ((e1 γ x s).mono le_rfl (Nat.le_add_right i k)).mul (hZeroIndexCond _ _
          _))
      (fun γ x s => (e2 γ x s).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => (hExpEqPow2 j.succ z a b).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => by
        have := hPenaltyBound j.succ z a b
        rwa [Fin.val_succ, show i + (j.1 + 1 + 1) * k = i + k + (j.1 + 1) * k by ring] at this)
      (fun γ x s' => (norm_sum_le2 _ _).trans ((sum_norm_le_of_card_bound hS fun s =>
        norm_mul_le_pow_add (n1 γ x s) (hLiftBound9 0 _ _ _)).trans_eq (by rw [add_assoc])))
      (fun j => hSquareNorm j.succ) (fun j => hLiftBound9 j.succ) (by rw [add_one_mul] at hc; linarith)
    rw [show i + (B + 1) * k = i + k + B * k by ring, show (B + 1) * k = k + B * k by ring]
    have hρ := Frame2.rho_mono_stage h (Nat.le_add_right (i + k) (B * k))
    have hY : (k : ℝ) * Frame2.ρ h (i + k) * ↑(card (Γ × O)) * card T / 2 ^ Frame2.Δ ≤
        k * Frame2.ρ h (i + k + B * k) * card Γ * card CellAssignment / 2 ^ Frame2.Δ :=
      calc _ = (k * (card Γ * card CellAssignment) / 2 ^ Frame2.Δ : ℝ) * Frame2.ρ h (i + k) := by
            rw [Fintype.card_prod, hsg]; push_cast; ring
        _ ≤ (k * (card Γ * card CellAssignment) / 2 ^ Frame2.Δ : ℝ) * Frame2.ρ h (i + k + B * k) := by gcongr
        _ = _ := by ring
    refine ((h1.trans ih').congr (fun _ _ => rfl) fun x y => by simp only [sum_mul_transfer_succ]).mono
      ((add_le_add hY le_rfl).trans_eq ?_)
    push_cast
    ring
end

theorem controlled_approx_line_family {Frame2 : Frame} {Γ CellAssignment O T LeftIndex Col : Type} [Fintype Γ] [Fintype CellAssignment] [Fintype O] [Fintype
    T] [Fintype LeftIndex]
    [Fintype Col] {B h i k c m g : ℕ} (e : Fin B → (CellAssignment ≃ O × T)) (Ll : Γ → LeftIndex → CellAssignment → LaurentPoly) (Lr : Γ → Col
        → CellAssignment → LaurentPoly)
    (squareSlot crossSlot : Fin B → Γ × O × O → T → T → LaurentPoly) (H : ∀ j, kernelApprox Frame2 h (i + j.1 * k) k c (squareSlot j) (crossSlot j))
    (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (Lr γ x s)) (hExpEqPow2 : ∀ j z a b, VarsInRange 0 i (squareSlot
        j z a b))
    (hPenaltyBound : ∀ j z a b, VarsInRange 0 (i + (j.1 + 1) * k) (crossSlot j z a b))
    (n1 : ∀ γ x s, norm2 Frame2.D (Ll γ x s) ≤ 2 ^ m) (hRightNorm : ∀ γ x s, norm2 Frame2.D (Lr γ x s) ≤ 2 ^ m)
    (hSquareNorm : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m) (hLiftBound9 : ∀ j z a b, norm2 Frame2.D (crossSlot j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    IsCompatible2 Frame2.s h (B * k) (B * k * Frame2.ρ h (i + B * k) * card Γ * card CellAssignment / 2 ^ Frame2.Δ)
      (fun xl rightPoint => frameEval Frame2.H i (joinedRays e Ll Lr squareSlot xl rightPoint))
      fun xl rightPoint => frameEval Frame2.H (i + B * k) (joinedRays e Ll Lr crossSlot xl rightPoint) := by
  refine (controlled_approx_chain_recursion e Ll Lr squareSlot crossSlot H e1 e2 hExpEqPow2 hPenaltyBound n1 hRightNorm hSquareNorm hLiftBound9 hΓ hS
    (le_trans (by rw [add_mul]; omega) hc)).congr (fun x y => ?_) fun x y => ?_ <;>
    simp only [joinedRays, ← path_sum_eq_transfer, reindexCellKernel]

def left_independent_input_proof {R : Type} [Fintype R] (component2 : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | component2 r = some j ∧ κ r = 1}

structure ProductExpansionParams where
  Frame2 : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def boundedProductExpansion (p : ProductExpansionParams) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → LaurentPoly) (component2 : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → LaurentPoly) : Prop :=
  (∀ r j, component2 r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → LaurentPoly, (∀ x, VarsInRange 0 p.i₀ (L x)) →
    ∑ x, norm2 p.Frame2.D (L x) ≤ 2 ^ p.c →
    IsNearInteger (2 * k / 2 ^ p.Frame2.s) (frameEval p.Frame2.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (frameEval p.Frame2.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace boundedProductExpansion
variable {p : ProductExpansionParams} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → LaurentPoly}
  {component2 : R → Option (ℕ × Bool)} {V : (R → F) → X → LaurentPoly}
lemma refl2 (f : X → LaurentPoly) : boundedProductExpansion p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simpa [left_independent_input_proof, indicator2] using IsNearInteger.refl2 le_rfl (frameEval p.Frame2.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
lemma trivial_extension2 (H : boundedProductExpansion p k f component2 V) (hF : p.Frame2.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, VarsInRange 0 (p.i₀ +
    k) (V κ x)) :
    boundedProductExpansion p (k + 1) f component2 V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨hWidthLower2, hSlotBound5, hGaugeSpec⟩ := hF.height_bounds (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, truncEval_succ_eq hWidthLower2 ?_ (hSlotBound5.trans hGaugeSpec)]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  · exact VarsInRange.sum2 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right _ _)).mul
      (VarsInRange.sum2 fun κ _ => (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun q _ => he _ _))
private lemma stage_count_extend {U B : Type} [Fintype U] [Fintype B] (component2 : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    left_independent_input_proof (Sum.elim component2 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      left_independent_input_proof component2 (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 :=
              by
  rcases j with ⟨rowIdx, hSum8⟩
  simp only [left_independent_input_proof, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
  congr 1
  by_cases h : rowIdx = n
  · subst h; simp [ite_and, -sum_boole]
  · simp [h, Ne.symm h]
private lemma extended_count_bound_iff {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, component2 r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, left_independent_input_proof (Sum.elim component2 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤
        σ) ↔
      (∀ j, ∑ q, left_independent_input_proof component2 (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have h0 : ∀ q c, left_independent_input_proof component2 (fun r => ω q (.inl r)) (n, c) = 0 := fun q c =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have hc : ∀ c, ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} = #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) =
      1} :=
    fun c => by simp only [card_filter, Fintype.sum_prod_type]
  simp only [stage_count_extend, sum_add_distrib]
  constructor
  · intro H'
    refine ⟨fun j => le_self_add.trans (H' j), fun c => ?_⟩
    simpa [h0, hc] using H' (n, c)
  · rintro ⟨h1, h2⟩ ⟨rowIdx, hSum8⟩
    by_cases hj : rowIdx = n
    · subst hj; simpa [h0, hc] using h2 hSum8
    · simpa [hj] using h1 (rowIdx, hSum8)
theorem exists_power_series_correction (H : boundedProductExpansion p k f component2 V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    GadgetParams}
    (hF : p.Frame2.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → LaurentPoly) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → TriState → LaurentPoly) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → LaurentPoly)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, indicator2 (I κ x a u))
    (hM : ∀ κ x a, VarsInRange 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, norm2 p.Frame2.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, IsSplitGadget p.Frame2.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.Frame2.s ≤ p.h) (ht : t.AdmissibleScale p.h
        (p.Q * u) p.σ) :
    boundedProductExpansion p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim component2 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨fun r j hr => ?_, fun Q _ hQ L hL hQLCond => ?_⟩
  · rcases r with r | ⟨u, c | b⟩ <;> simp at hr
    · exact (H.1 r j hr).imp_right Nat.lt_succ_of_lt
    · subst hr; simp
  obtain ⟨hWidthLower2, hSlotBound5, hGaugeSpec⟩ := hF.height_bounds (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  have hl : ∀ r j, component2 r = some j → j.1 < p.i₀ + k := fun r j h => (H.1 r j h).2
  have hS : ∀ (x : Q → X) (κ : Q → R → F) (α : Q → A),
      ∑ st : Q × U → TriState, indicator2 (boundedBranchCounts p.σ st) * ∏ v, g (κ v.1) (x v.1) (α v.1) v.2 (st v) =
        ∑ β : Q × U → Bool ⊕ B → F, indicator2 (∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
          ∏ v, g' (κ v.1) (x v.1) (α v.1) v.2 (β v) := fun x κ α =>
    sum_bounded_states_eq_sum_flags p.σ _ _ (fun v s => hg' _ _ _ _ s) fun v b => hz _ _ _ _ b
  have hO : ∀ x : Q → X, ∑ ω : Q → R ⊕ U × (Bool ⊕ B) → F,
      indicator2 (∀ j, ∑ q, left_independent_input_proof (Sum.elim component2 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ =>
              none) (ω q) j
        ≤ p.σ) * ∏ q, ∑ a, M (fun r => ω q (.inl r)) (x q) a *
          ∏ u, g' (fun r => ω q (.inl r)) (x q) a u (fun b => ω q (.inr (u, b))) =
      ∑ κ : Q → R → F, ∑ β : Q × U → Bool ⊕ B → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ p.σ) * indicator2 (∀ c,
          #{v : Q × U | β v (.inl c) = 1} ≤ p.σ) *
        ∑ α : Q → A, ∏ q, (M (κ q) (x q) (α q) * ∏ u, g' (κ q) (x q) (α q) u (β (q, u))) := fun x =>
            by
    rw [← sum_split_assignment]
    refine sum_congr rfl fun ω _ => ?_
    rw [extended_count_bound_iff hl, ← indicator_mul, ← sum_prod_pi]
  refine (IsNearInteger.trans (ε' := 2 / 2 ^ p.Frame2.s) (H.2 Q hQ L hL hQLCond) ?_).mono (le_of_eq
      (by push_cast; ring))
  convert filtered_truncation_mod_one (D := p.Frame2.D) (H := p.Frame2.H) (s := p.Frame2.s) (σ := p.σ) (u := p.Q * u) (c := p.c + p.Q
      * m)
      (p := t) (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * (indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (y.2.1 q)
          j ≤ p.σ) *
        ∏ q, M (y.2.1 q) (y.1 q) (y.2.2 q)))
      (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
      (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) hWidthLower2 hSlotBound5 hGaugeSpec
      (fun y => ((hL y.1).mono le_rfl (Nat.le_add_right _ _)).mul
        ((IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun q _ => hM _ _ _)))
      (by
        rw [Fintype.sum_prod_type]
        dsimp only
        refine sum_norm_mul_le_pow_add (L := L) (M := fun x (z : (Q → R → F) × (Q → A)) =>
          indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (z.1 q) j ≤ p.σ) * ∏ q, M (z.1 q) (x q) (z.2 q)) hQLCond fun x => ?_
        refine (sum_le_sum fun z _ => ?_).trans (sum_prod_norm_le_pow_mul (M := fun q κ a => M κ (x q) a) hQ
            fun q => hn (x q))
        exact norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _)).trans
            (norm_prod_le _ _)))
      (fun y v => hg _ _ _ _) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht using 2
  · simp only [hV, ← sum_prod_pi, prod_mul_distrib, mul_sum, Fintype.sum_prod_type,
      Fintype.prod_prod_type,
      mul_assoc]
  · simp only [Fintype.sum_prod_type, hS, hO, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun κ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_prod_type]
    ring
theorem rw (H : boundedProductExpansion p k f component2 V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → LaurentPoly) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, VarsInRange 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, norm2 p.Frame2.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    kernelApprox p.Frame2 h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n paddedTensor hC
  refine IsCompatible2.of_entrywise_approx (hC.correction_rank_bound_nonneg p.Frame2 h _ k) fun x y => ?_
  have := H.2 Q hQ (weightPushforward (fun q : (Z × T × T) × Y => paddedTensor x y q.1.1 q.1.2.1 q.1.2.2 * M q.1.1
      q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (support_range_weight_pushforward (fun q => (hC.varsInRange _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_norm_weight_pushforward_le _ _).trans ((hC.sum_norm_mul_le_two_pow_add hn x y).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_weight_pushforward_mul, sum_weight_pushforward_mul] at this
  rwa [contract_sum_mul_eq_sum_prod, contract_sum_mul_eq_sum_prod]
end boundedProductExpansion

end
end AuxiliaryTheory.SignedSumProduct
