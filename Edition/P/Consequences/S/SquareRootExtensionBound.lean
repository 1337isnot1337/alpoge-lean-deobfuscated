/- Reading edition
Combines growth function estimates with the supplied hypotheses to bound data attached to
a square root in a quadratic field, under the stated iterated growth assumptions.
-/

module

public import P.Consequences.C.ConjugateProductsAndFourPointDistances
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open StatementData ArithmeticCore.V.Vojta

private theorem exceptional_mono {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional2 e t) (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem square_root_point_bound : ConjugateHeightFromProductBounds := by
  intro G G' hL hProdBound hCount g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.growth_le_step (hG.add_le_iterate 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.add_two_le_growth _)
  have hSixteenLe : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le_iterate g)) (by norm_num)
  have hIneq : 16 * G (g + 4) ≤ G' g := hL.le (hG.val_prod_le_add hSixteenLe hB) (by norm_num)
  have hgAux : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have hImageAux7 := height_automorphism_invariant F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans hIneq
    exact (hph i).trans this
  push Not at hz
  have hFAux6 : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have hImTauSub : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hIndexCard3 : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have hProdAux10 := hProdBound (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans hgAux)
    (by simpa [hImageAux7] using fun i => (hph i).trans hgAux) z hFAux6 (τ z) hImTauSub
  rcases hProdAux10 with hex | hProdAux10
  · exact Or.inl (exceptional_mono hex (by omega))
  right
  have hCountBound3 := hCount (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans hgAux) (fun i => by rw [hImageAux7]; exact (hph i).trans hgAux) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, hImageAux7] at hCountBound3
  rw [hcard, hIndexCard3, hImageAux7] at hProdAux10
  have hdiff : ∑ i, StatementData.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (ArithmeticResults.ht_sub_le z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have hEpsSmall : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := ArithmeticResults.ht_nonneg z
  have hHeightAux : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right hEpsSmall hh
  have hBReal : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast hIneq
  have hlog := Real.log_two_lt_d9
  push_cast at hProdAux10 hCountBound3 hfin
  linarith

end ArithmeticResults.HomogeneousMap
