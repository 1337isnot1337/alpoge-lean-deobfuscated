/- Reading edition
Extends a multiplicative tensor functional along an injection while preserving existing
distances and bounding new distances by averages over a finite family of retractions.
-/

module
public import Q.Analytic.F.FalseIndicatorVanishes

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : FiniteTensor K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma SubFamily.ext' (h : SubFamily φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : FiniteTensor K W → ℝ)
    (hBOne : B 1 = 1) (hMul14 : ∀ S T, B (S * T) = B S * B T)
    (hBound37 : ∀ (T : FiniteTensor K V) S, TensorRestricts (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : FiniteTensor K W → ℝ, SubFamily φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : FiniteTensor K V, φ T ≤ φ' (ofFunction (up f T.f)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FiniteTensor K W → ℝ, ∀ U, ψ U = sSup {r | ∃ (T : FiniteTensor K V) (S : FiniteTensor K W),
      0 < B S ∧ TensorRestricts (up f T.f) (U * S).f ∧ r = φ T / B S} := ⟨_, fun _ => rfl⟩
  have hMulTensor : ∀ U S : FiniteTensor K W, (U * S).f = tensor2 U.f S.f := fun _ _ => rfl
  have of : ∀ z, (1 : FiniteTensor K W).f z = 1 := fun _ => rfl
  have hBOnePos : 0 < B 1 := hBOne ▸ one_pos
  have e0 : ∀ U : FiniteTensor K W, TensorRestricts (up f (ofFunction (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : FiniteTensor K V) S, 0 < B S → TensorRestricts (up f T.f) (U * S).f → φ T / B S ≤ ψ U := by
    intro U T S hS hT
    rw [hψ]
    refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, hT, rfl⟩
    rintro _ ⟨T, S, hS, hT, rfl⟩
    rw [div_le_iff₀ hS, ← hMul14]
    exact hBound37 T _ hT
  have lo : ∀ U c, (∀ (T : FiniteTensor K V) S, 0 < B S → TensorRestricts (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := by
    intro U c H
    rw [hψ]
    exact csSup_le ⟨_, _, 1, hBOnePos, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn : ∀ U, 0 ≤ ψ U := fun U => (div_nonneg (h.nonneg2 _) hBOnePos.le).trans (hi U _ 1 hBOnePos (e0 U))
  have z0 : ∀ T : FiniteTensor K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : AsympRestriction ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (TensorRestricts.mul hU (TensorRestricts.refl2 S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        exact add_nonneg (nn _) (nn _)
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ w) = w then x (σ w) else x0) (y w)) * tensor2 F' S.f y
      have cr : ∀ F', TensorRestricts (up f (ofFunction (c F')).f) (ofFunction F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ w) = w then t else x0), fun z => by
          simp only [up, c]
          exact sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            split_ifs with hw <;> simp [hw])⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ w) = w then x (σ w) else x0
        simp [up, hσ, c, hMulTensor, tensor2, add_mul, mul_add, sum_add_distrib] at this ⊢
        exact this
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, hMulTensor, ofFunction, tensor2] using hA fun w => x (σ w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.toFamily2 (le_antisymm
      (lo 1 1 fun T S hS hT => by
        rw [div_le_iff₀ hS, one_mul]; simpa [hMul14, hBOne] using hBound37 T _ hT)
      (by simpa [h.one, hBOne] using
        hi 1 1 1 hBOnePos (TensorRestricts.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T : FiniteTensor K V, r = (φ T, 1, 1, ofFunction (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (hMul14 S' S ▸ mul_pos hS' hS)
          (hT.trans (TensorRestricts.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [hMulTensor, of, tensor2]; ring))
        rwa [hMul14, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.nonneg2 T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((TensorRestricts.mul (TensorRestricts.refl2 (up f T.f)) hT).trans
          (TensorRestricts.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [hMulTensor, of, ofFunction, tensor2]; ring)))
  exact ⟨φ', hφ', fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma TensorRestricts.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : TensorRestricts S T) :
    TensorRestricts (push σ S) (push σ T) := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨hyPos⟩⟩
  · exact ⟨0, fun z => by simp [TensorRestrictions.push, hA]⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else indicator2 (t w = hyPos), fun z => ?_⟩
  rw [TensorRestrictions.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else hyPos)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, hWitness, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ hyPos := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by ext v w; by_cases hWitness : σ w = v <;> simp_all⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp [hWitness, hw]))) _
  · beta_reduce
    rw [prod_comm]
    congr 1
    · refine prod_congr rfl fun w _ =>
        ((Fintype.prod_eq_single (σ w) fun v hWitness => ?_).trans (by simp)).symm
      simp [Ne.symm hWitness]
    · simp [TensorRestrictions.push]

theorem SubFamily.exists_extension_of_left_inverses (h : SubFamily φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : FiniteTensor K W → ℝ, SubFamily φ' ∧
      (∀ T : FiniteTensor K V, φ T ≤ φ' (ofFunction fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : FiniteTensor K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (ofFunction (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := ⟨_, fun _ => rfl⟩
  have p1 : ∀ s : W → V, φ (ofFunction (push s (1 : FiniteTensor K W).f)) = 1 := fun s =>
    le_antisymm (h.single_coordinate_le_one default fun _ => 1) (h.one_le_height _ (fun _ _ => ()) one_ne_zero)
  obtain ⟨φ', hφ', hle, hT⟩ := h.ext' f (σ 0) (hσ 0) B (by simp [hB, p1])
    (fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.nonneg2 _)
        (prod_nonneg fun _ _ => h.nonneg2 _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.sub2 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.sub2 (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl))
    fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.nonneg2 _) (prod_nonneg fun _ _ => h.nonneg2 _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.nonneg2 T) fun ω _ =>
          (h.sub2 (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.upper_companion (TensorRestricts.push (σ ω) hT))
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun hComparison u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using hComparison (f u) (f v)
  · exact le_of_two_rpow_le_two_rpow ((h.triple_eq_bool_eq_two_rpow u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.triple_eq_bool_eq_two_rpow (f u) (f v) (f v))))
  have pos : 0 < B (ofFunction (wittVariables K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.one_le_height _ default (by simp [push, wittVariables]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.nonneg2 _)
      (prod_le_prod₀ (fun _ _ => h.nonneg2 _) fun ω _ =>
        (congrArg (φ ∘ ofFunction) (by ext z; simp only [push, wittVariables, and_self, sum_indicator_eq_mul])).trans_le
          (h.exists_basis_rank_le_card_sq (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun (y : W → Bool) i => indicator2 (y a = i)) fun y i => indicator2 (i = y b))) (by positivity))
  simp only [one_mul, hφ'.triple_eq_bool_eq_two_rpow, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  exact le_of_two_rpow_le_two_rpow this

lemma SubFamily.sum_distance_two_cutoffs (h : SubFamily φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.d_self] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by ext; simp; omega]
  simp [Nat.cast_sub h1]

end TensorRestrictions
