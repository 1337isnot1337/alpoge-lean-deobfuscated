/- Reading edition
Computes the dimension of the common kernel of minor ratio differentials from a normalized
spanning family for the corresponding frame entry equations.
-/

module
public import P.Consequences.D.DualTangentFramesAndMinorRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open Module

theorem finrank_of_coordinate_basis {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (hKronecker : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hSpan : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [hSpan v v.2, hSpan w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, hKronecker]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
  {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {ω : CotangentGenerators ρ} {Z : NormalizedFunctionField k r}

namespace NormalizedFunctionField

theorem finrank_ratio_kernel_of_entry_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hwAux7 : ∀ I, Z.ratio_const_of_sq_eq ω I₀ I = (Matrix.of fun i p => Z.tripleForm ω (I i) (δ p)).det)
    (hValEq14 : ∀ a p, Z.tripleForm ω a (δ p) = Z.ratio_const_of_sq_eq ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.tripleForm ω a (δ q)) = 0)
    (hKronecker : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hSpan : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ I)) with hM
  set N := derivationAnnihilator (fun p => δ p) fun mem_adjoin : Fin ω.g × Fin Z.n =>
    Z.tripleForm ω mem_adjoin.1 (δ mem_adjoin.2) with hN
  have hRealization : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← derivationEval_apply y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, derivationEval_apply, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, derivationEval_apply]
    rw [kills_ratios_iff_kills_entries (δ := ⇑δ) hwAux7 hValEq14 X, hN, mem_derivationAnnihilator_iff, Prod.forall]
    simp only [hRealization X]
  have hMapEq12 : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, hMapEq12]
  exact finrank_of_coordinate_basis N e σ (fun s => mem_derivationAnnihilator_iff.2 fun mem_adjoin => he s mem_adjoin.1 mem_adjoin.2)
    hKronecker fun u hu => hSpan u fun a q => mem_derivationAnnihilator_iff.1 hu (a, q)

end NormalizedFunctionField

end ArithmeticResults.GeneratedCotangent2
