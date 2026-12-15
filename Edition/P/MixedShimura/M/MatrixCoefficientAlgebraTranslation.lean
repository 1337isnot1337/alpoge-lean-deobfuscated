/- Reading edition
Builds the bilinear antisymmetric pairing on block vectors and shows the algebra of matrix
coefficients of a representation is stable under inversion and translations, via a
coproduct expansion f(γδ)=Σ uₖ(γ)wₖ(δ).
-/

import Mathlib
import P.MixedShimura.H.HeisenbergCocycleReductionStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def pairingBilin2 (R : Type) [Field R] : IsPowerProductForm g r R →ₗ[R] IsPowerProductForm g r R →ₗ[R] ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem pairing_bilin_apply {R : Type} [Field R] (x y : IsPowerProductForm g r R) : pairingBilin2 R x y = scaledBoxBudget x y := rfl
theorem pairing_antisymm3 {R : Type} [Field R] (x y : IsPowerProductForm g r R) : scaledBoxBudget x y = -scaledBoxBudget y x := (neg_sub _ _).symm
theorem pairing_self_eq_zero {R : Type} [Field R] (x : IsPowerProductForm g r R) : scaledBoxBudget x x = 0 := sub_self _
theorem cast_mul7 (R : Type) [CommRing R] (γ δ : SubFamily g) : repMatrix R (γ * δ) = repMatrix R γ * repMatrix R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem cast_one4 (R : Type) [CommRing R] : repMatrix R (1 : SubFamily g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem apply_eq_sum_single {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem exists_projection {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* SubFamily g}

omit [Group Γ] in
theorem sum_mem3 {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem const_mem_coeffAlgebra (a : ℚ) : (fun _ => a) ∈ coordinateAlgebra π := (coordinateAlgebra π).algebraMap_mem a
theorem mul_mem11 {f f' : Γ → ℚ} (h : f ∈ coordinateAlgebra π) (h' : f' ∈ coordinateAlgebra π) : (fun γ => f γ * f' γ) ∈ coordinateAlgebra π := mul_mem h h'
theorem add_mem7 {f f' : Γ → ℚ} (h : f ∈ coordinateAlgebra π) (h' : f' ∈ coordinateAlgebra π) : (fun γ => f γ + f' γ) ∈ coordinateAlgebra π := add_mem h h'
theorem sub_mem4 {f f' : Γ → ℚ} (h : f ∈ coordinateAlgebra π) (h' : f' ∈ coordinateAlgebra π) : (fun γ => f γ - f' γ) ∈ coordinateAlgebra π := sub_mem h h'
theorem mem_of_eq2 {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def CoordinatesInAlgebra (π : Γ →* SubFamily g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ coordinateAlgebra π
theorem rep_entries_mem_coeffAlgebra : CoordinatesInAlgebra π fun γ => repMatrix ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem const_matrix_entries_mem {m n : Type} (x : Matrix m n ℚ) : CoordinatesInAlgebra π fun _ => x := fun _ _ => const_mem_coeffAlgebra _
theorem CoordinatesInAlgebra.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : CoordinatesInAlgebra π x) (h' : CoordinatesInAlgebra π y) :
    CoordinatesInAlgebra π fun γ => x γ * y γ := fun i j => sum_mem3 fun l => mul_mem11 (h i l) (h' l j)
theorem CoordinatesInAlgebra.apply_mem {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : CoordinatesInAlgebra π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ coordinateAlgebra π) : (fun γ => μ γ (x γ)) ∈ coordinateAlgebra π := by
  classical
  exact mem_of_eq2 (sum_mem3 fun a : m × n => mul_mem11 (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => apply_eq_sum_single _ _
theorem CoordinatesInAlgebra.ratio_scalar_descends {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : CoordinatesInAlgebra π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ coordinateAlgebra π := h.apply_mem (μ := fun _ => μ) fun _ => const_mem_coeffAlgebra _

theorem exists_coproduct_expansion {f : Γ → ℚ} (hf : f ∈ coordinateAlgebra π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ coordinateAlgebra π ∧ w k ∈ coordinateAlgebra π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨hNLeMul3 g, inferInstance, fun k γ => repMatrix ℚ (π γ) a.1 k, fun k γ => repMatrix ℚ (π γ) k a.2,
      fun k => ⟨rep_entries_mem_coeffAlgebra _ _, rep_entries_mem_coeffAlgebra _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← cast_mul7, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨const_mem_coeffAlgebra _, const_mem_coeffAlgebra _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', hSumEq34, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, hSumEq34 k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', hSumEq34, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨mul_mem11 (h1 _).1 (hSumEq34 _).1, mul_mem11 (h1 _).2 (hSumEq34 _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem right_translate_mem {f : Γ → ℚ} (hf : f ∈ coordinateAlgebra π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ coordinateAlgebra π :=
  let ⟨_, _, _, _, h1, h2⟩ := exists_coproduct_expansion hf
  mem_of_eq2 (sum_mem3 fun k => mul_mem11 (h1 k).1 (const_mem_coeffAlgebra _)) fun γ => h2 γ δ
theorem left_translate_mem {f : Γ → ℚ} (hf : f ∈ coordinateAlgebra π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ coordinateAlgebra π :=
  let ⟨_, _, _, _, h1, h2⟩ := exists_coproduct_expansion hf
  mem_of_eq2 (sum_mem3 fun k => mul_mem11 (const_mem_coeffAlgebra _) (h1 k).2) fun γ => h2 δ γ
theorem inv_comp_mem {f : Γ → ℚ} (hf : f ∈ coordinateAlgebra π) : (fun γ => f γ⁻¹) ∈ coordinateAlgebra π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : CoordinatesInAlgebra π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (repMatrix ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((const_matrix_entries_mem _).mul fun i j => rep_entries_mem_coeffAlgebra j i).mul (const_matrix_entries_mem _)
    refine mem_of_eq2 (h a.1 a.2) fun γ => ?_
    have e : (repMatrix ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact const_mem_coeffAlgebra a
  | add x y _ _ hx hy => exact add_mem7 hx hy
  | mul x y _ _ hx hy => exact mul_mem11 hx hy
end

theorem co : TorsionPoints2 := fun _ _ _ _ f hf => by
  refine ⟨inv_comp_mem hf, fun δ δ' => left_translate_mem (right_translate_mem hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := exists_coproduct_expansion hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem freeze_coefficients_in_module_proof : FreezeCoefficientsInModule := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => exists_coproduct_expansion (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := exists_projection (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    mem_of_eq2 (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (sum_mem3 fun a => hmul _ (right_translate_mem (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine mem_of_eq2 (sum_mem3 fun i : Σ a, κ a => hmul _ (inv_comp_mem (right_translate_mem (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem coboundary_modulo_submodule_proof : CoboundaryModuloSubmodule := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := exists_projection K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : SymplecticIndex g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + repMatrix ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* SubFamily g} {b : Γ → IsPowerProductForm g r ℚ} {c : Γ → ReducedFourVertexData r ℚ} {B : Submodule ℚ (IsPowerProductForm g r ℚ)}
  {L : Sub r}

theorem vanishing_on (A : MinimalCocycleData π b c B L) {μ : Γ → IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ coordinateAlgebra π)
    (h : (fun γ => μ γ (b γ)) ∈ coordinateAlgebra π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : SymplecticIndex g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [apply_eq_sum_single]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.subfamily_of_twisted_relation _ (mem_of_eq2 (A := Subalgebra.toSubmodule (coordinateAlgebra π)) (freeze_coefficients_in_module_proof g Γ π _ (SymplecticIndex g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (coordinateAlgebra π).mul_mem hf hn)
    (fun n hn δ => right_translate_mem hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (mem_of_eq2 h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact mem_of_eq2 ((rep_entries_mem_coeffAlgebra.mul (const_matrix_entries_mem (b δ))) a.1 a.2) fun γ => by rw [A.spliceComm.entriesBounded_mul, Matrix.add_apply, add_sub_cancel_left]

theorem vanish_of_identity (A : MinimalCocycleData π b c B L) (l : ReducedFourVertexData r ℚ →ₗ[ℚ] ℚ) (q : IsPowerProductForm g r ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ coordinateAlgebra π) (hn : n ∈ coordinateAlgebra π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : IsPowerProductForm g r ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (scaledBoxBudget x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (pairingBilin2 ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, CoordinatesInAlgebra π fun γ => repMatrix ℚ (π γ) * b δ := fun δ => rep_entries_mem_coeffAlgebra.mul (const_matrix_entries_mem _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := vanishing_on A (μ := fun γ => β.flip (repMatrix ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => add_mem7 (sub_mem4 ((hy δ).ratio_scalar_descends (β x)) (right_translate_mem (hν x) δ)) (hν x))
      (mem_of_eq2 (sub_mem4 (sub_mem4 (add_mem7 ((hy δ).apply_mem (μ := fun γ => ν (γ * δ)) fun x => right_translate_mem (hν x) δ)
        (sub_mem4 (right_translate_mem hn δ) hn)) (const_mem_coeffAlgebra (l (c δ))))
        ((hy δ).apply_mem (μ := fun γ => q (repMatrix ℚ (π γ) * b δ)) fun x => (hy δ).ratio_scalar_descends (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.spliceComm.computable_nat_mul, A.spliceComm.entriesBounded_mul] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, cast_one4, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.subfamily_of_twisted_relation _ (mem_of_eq2 (sub_mem4 (hν x) (const_mem_coeffAlgebra (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, pairing_self_eq_zero, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (scaledBoxBudget x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [pairing_antisymm3 y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have hValuationDiffEq : ∀ γ δ, ν 1 (repMatrix ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.spliceComm.computable_nat_mul, A.spliceComm.entriesBounded_mul, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.diagonal_equalizer_stable γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (repMatrix ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.subfamily_of_twisted_relation (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (repMatrix ℚ (π γ)) - ν 1)
        (mem_of_eq2 (sub_mem4 (add_mem7 (const_mem_coeffAlgebra (n γ)) hn) (left_translate_mem hn γ)) fun δ => hValuationDiffEq γ δ) _ (A.mem δ).1
    linarith [hValuationDiffEq γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.commutator_eq_two_mul l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def hNPos4 (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ coordinateAlgebra π) ∧
    ∃ n ∈ coordinateAlgebra π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => const_mem_coeffAlgebra 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', hSumEq34, n', h2', hAddendSpec⟩ =>
    ⟨ν + ν', fun x => add_mem7 (h1 x) (hSumEq34 x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, hAddendSpec]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => mul_mem11 (const_mem_coeffAlgebra a) (h1 x), a • n, (coordinateAlgebra π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem indexWeight : BoundedDegreeAlgebraicRelations := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, CoordinatesInAlgebra π fun γ => repMatrix ℚ (π γ) * b δ := fun δ => rep_entries_mem_coeffAlgebra.mul (const_matrix_entries_mem _)
  let mm : (Fin r × Fin r) ⊕ (SymplecticIndex g × Fin r) × (SymplecticIndex g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (SymplecticIndex g × Fin r) × (SymplecticIndex g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, apply_eq_sum_single (l δ), apply_eq_sum_single (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := SymplecticIndex g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, apply_eq_sum_single (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := freeze_coefficients_in_module_proof g Γ π (hNPos4 π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => mul_mem11 hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => right_translate_mem (h1 x) δ, _,
        add_mem7 ((hy δ).apply_mem (μ := fun γ => ν (γ * δ)) fun x => right_translate_mem (h1 x) δ) (right_translate_mem h2 δ), fun γ => by
          simp only [h3, A.spliceComm.entriesBounded_mul, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (pairingBilin2 ℚ).flip (repMatrix ℚ (π γ) * b δ), fun x => (hy δ).ratio_scalar_descends ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ pairingBilin2 ℚ x),
            _, const_mem_coeffAlgebra (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.spliceComm.computable_nat_mul, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, pairing_bilin_apply, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (repMatrix ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (repMatrix ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => add_mem7 (mul_mem11 (hy δ _ _) (const_mem_coeffAlgebra _)) (mul_mem11 (hy δ _ _) (const_mem_coeffAlgebra _)),
            _, mul_mem11 (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.spliceComm.entriesBounded_mul, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact vanish_of_identity A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := vanishing_on A hμ (mem_of_eq2 (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem freeze_coefficients_from_algebra_proof : FreezeCoefficientsFromAlgebra := fun _ => freeze_coefficients_in_module_proof
theorem counting_to_relations_step_proof : CountingToRelationsStep := fun _ _ => indexWeight

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
