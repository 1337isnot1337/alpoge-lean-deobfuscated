/- Reading edition
Shows that integer polynomial evaluation preserves membership in a germ’s local ring and
commutes with specialization and field homomorphisms.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open MvPolynomial

private lemma map_aeval_int9 {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem germ_aeval_mem_and_map : PolynomialEvalCompatibility := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact map_aeval_int9 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => map_aeval_int9 j c P⟩
  have hValPhi : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [ArithmeticCore.V.RationalPoint2.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => hValPhi (c k) (hc k)
  rw [hcomp, hValPhi _ hmem, ← map_aeval_int9 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
