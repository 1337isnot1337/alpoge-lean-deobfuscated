/- Reading edition
Shows that regular top differential forms map to regular forms under a compatible base
change, and assembles model, chart and inverse data into the regular top form statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.P.ProperModelValuativeDomination
public import P.AbelianHeights.C.ChartsFromTranscendenceBases

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open NumberField Neron2

private theorem regularOn_map_of_base_change (h : TopFormBaseChange) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra AlgebraicNumbers3 F] {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} (hψ : IsScalarExtensionCompositum a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : RegularOn2 L O (tripleForm L φ x)) :
    RegularOn2 AlgebraicNumbers3 O' (tripleForm AlgebraicNumbers3 (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K AlgebraicNumbers3 F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, tripleForm, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, tripleForm, neg_add_eq_zero] using this

public theorem regular_top_form_model_assembly : TorsionPointBoundStep := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, cast_val_of_dvd, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, cast_val_of_dvd, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.dual_auxiliary_reduction K (algebraMap K AlgebraicNumbers3)).2.1 s
  have hPsi : ∀ d : K, ψ (algebraMap K _ d) = algebraMap AlgebraicNumbers3 F (algebraMap K AlgebraicNumbers3 d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, isFormNormAt s v (tripleForm AlgebraicNumbers3 (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.localSectionsAt z, v (ψ y) ≤ 1) → s.v (algebraMap K AlgebraicNumbers3 c) * t ≤ 1 := by
    rintro v _ z ⟨hWitness, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨hWitness, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, hPsi, hWitness.const]⟩
      (regularOn_map_of_base_change K₀.dual_foundation_step hψ le (by simpa [tripleForm, ImportedTopFormModel.formIn2, mul_smul] using hc z))
    simp only [tripleForm, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, exists_fourth_roots, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := faltingsComparisonAssembly.exists_chart_of_transcendence_basis K _ _ w O _ m.isTranscendenceBasis hO exists_fourth_roots
    obtain ⟨ν, v, j, hν, j₀, remaining_condition, hWitness, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.dual_foundation K _ _ _).2.2 ((K₀.dual_points_input K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.dual_foundation AlgebraicNumbers3 F _ _).2.2 fr.basis).1 (tripleForm AlgebraicNumbers3 (ψ m.coeff) fun j => ψ (m.coord j))
    have scale2 : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id AlgebraicNumbers3 F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 cast_val_of_dvd
    have fin : localFormNorm s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (scale2 j) remaining_condition ⟨hWitness, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨hWitness, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [localFormNorm, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := valuation_ring_dominates_local_ring K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, hPsi, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end ArithmeticCore.AbelianHeights2.Semistable2
