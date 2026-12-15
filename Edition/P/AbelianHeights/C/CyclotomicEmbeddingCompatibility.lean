/- Reading edition
Shows that any two complex embeddings of a field containing primitive M²-th roots of unity
differ on them by raising the standard root to a power coprime to M.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Complex

private lemma rootOfUnityLevelSq_one (M : ℕ) :
    rootOfUnityLevelSq M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [rootOfUnityLevelSq]

private lemma isPrimitiveRoot_levelSq {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (rootOfUnityLevelSq M 1) (M ^ 2) := by
  rw [rootOfUnityLevelSq_one]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma exists_root_mapping_to_standard {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {rootFactor : L} (hRootPow4 : IsPrimitiveRoot rootFactor (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = rootOfUnityLevelSq M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i rootFactor) (M ^ 2) := hRootPow4.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (isPrimitiveRoot_levelSq hM).pow_eq_one
  have hMapPowEq : i (rootFactor ^ j) = rootOfUnityLevelSq M 1 := by rw [map_pow, hj]
  refine ⟨rootFactor ^ j, ?_, hMapPowEq⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [hMapPowEq]
  exact isPrimitiveRoot_levelSq hM

private lemma primitive_root_eq_standard_pow {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = rootOfUnityLevelSq M k := by
  obtain ⟨k, -, hk, hRootPowEq⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← hRootPowEq, rootOfUnityLevelSq, mul_div_assoc]

theorem cyclotomic_embedding_compatibility : CyclotomicEmbeddingCompatibility := by
  intro M hM L _ i s ⟨rootFactor, hRootPow4⟩
  obtain ⟨ζ, hζ, hZetaImage⟩ := exists_root_mapping_to_standard hM i hRootPow4
  obtain ⟨k, hk, hPowerEq⟩ := primitive_root_eq_standard_pow hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, hZetaImage⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans hZetaImage.symm), hPowerEq]

end ArithmeticCore.AbelianHeights2
