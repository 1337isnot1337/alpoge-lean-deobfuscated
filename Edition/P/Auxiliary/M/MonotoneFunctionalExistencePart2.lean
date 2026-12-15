/- Reading edition
Asserts the existence of an asymptotically monotone functional dominated by the
exponential weight and bounding exponentiated valuations from below. Also asserts a
valuation extension to the enlarged index set controlled by the averaged valuation.
-/

module

public import P.Auxiliary.U.UpperRateSpectralFunctionalPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.ExtensionClass.ComparisonData
open FirstMomentExtension TensorRestrictions

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : ComparisonData P Z Ω)

private theorem push_ne_zero3 {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : AuxiliaryTheory.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [AuxiliaryTheory.push] using congrFun e fun _ => t)

theorem exists_separating_functional : ∃ ψ : FiniteTensor ℚ (P ⊕ Z) → ℝ, SubFamily ψ ∧
    (∀ W : FiniteTensor ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : LabeledTensor P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (ofFunction (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : FiniteTensor ℚ (P ⊕ Z), AsympRestricts D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (asympRestriction_nu (D := D)).toFamily2 (nu_one (D := D))
    ({r | ∃ W : FiniteTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : LabeledTensor P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, ofFunction (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : FiniteTensor ℚ (P ⊕ Z), AsympRestricts D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact nu_le_mul_of_forall (by rw [ComparisonData.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.upper_companion (RatRestricts.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).tensor_left W.f
    · rw [← le_inv_mul_iff₀ (D.phi_pos _)]
      exact nu_le_mul_of_forall (inv_pos.2 (D.phi_pos _)) fun r h =>
        (upperRate.cancel_factor (push_ne_zero3 x.y hx) (h.upper_companion (RatRestricts.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).upper_companion
            (RatRestricts.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact nu_le_mul_of_forall one_pos fun r h => by rw [one_mul]; exact h.of_asympRestricts hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, ComparisonData.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem exists_finite_firstMoment_extension : ∃ G : TensorValuation (P ⊕ Z), G.AsympMonotone D.O ∧ G.comap2 Sum.inl = D.F ∧
    ∀ x, G.val x ≤ mean2 D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, hPsiAux2⟩ := D.exists_separating_functional
  obtain ⟨F, hFVal⟩ := TensorValuation.exists_of_log_valuation hψ
  have up : ∀ x : LabeledTensor (P ⊕ Z), D.G * F.val x ≤ mean2 D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (firstMoment_nonneg _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero3 y hT)
    have h2 := hu (ofFunction (push y T)) (push_ne_zero3 y hT)
    rw [ComparisonData.u, if_neg (push_ne_zero3 y hT)] at h2
    rw [hFVal, ← firstMoment_push]
    exact (le_div_iff₀' D.G_pos).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.one_le_height _ t ht))).2 h2)
  refine ⟨F.scale_transfer_props D.G D.G_pos.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.G_pos.le
    cases isEmpty_or_nonempty V
    · rw [F.preservesRelation2 S y fun u => isEmptyElim u, F.preservesRelation2 T y fun u => isEmptyElim u]
    rw [hFVal, hFVal]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero3 y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.one_le_height _ t ht)) (hPsiAux2 _ _ (h.push y))
  have ext : ∀ A B : TensorValuation P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.firstMoment_inl_eq_val x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.G_pos.le (F.nonneg2 _))
  have hLabeledBound := hF (mkLabeled T y) hT
  show _ ≤ D.G * F.val (mkLabeled T (Sum.inl ∘ y))
  rw [hFVal, ← div_le_iff₀' D.G_pos, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hLabeledBound)]
  exact hLabeledBound

end AuxiliaryTheory.ExtensionClass.ComparisonData
