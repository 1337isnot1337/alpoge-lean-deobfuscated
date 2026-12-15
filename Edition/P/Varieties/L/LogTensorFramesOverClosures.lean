/- Reading edition
Defines a derivation-based frame property for field extensions, proves it over
algebraically closed characteristic-zero fields, and assembles integral log tensor frames
giving log tensors under potential good reduction.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Hypersurfaces.V.ValuationFramesFromLogDerivatives
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 Matrix

namespace ProjectiveVarieties2
namespace PotentialGoodReductionTensor
open SmoothHypersurfaces2.LogDerivativeFrames

def DerivationFrameProperty (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : MultiForm s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  IsNiceForm n d a b F → (∀ (D : Derivation k L L) Y, derivCoeffs2 D F = matrixAction2 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derivCoeffs2 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, GoodReduction3 (N - (n + 1)) d O (linearSubst4 (h j).val F) → ∃ (α : Fin p → CoordIndex s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((linearSubst4 (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (fun t => M' (I t)) ∈ O

theorem derivation_frame_property_of_alg_closed (ci : tensorInDifferentialFrames) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @DerivationFrameProperty ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem has_integral_log_tensor_frame_of_data {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (one2 τ i) * multilinearContract π (fun t => M' (I t)) ∈ O) : hasIntegralLogTensorFrame k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem eventual_form_representation3 (o : DirectionsIncluded) (nd : logTensorDescent) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : DerivationFrameProperty k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : MultiForm s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (hBPos7 : 0 < b')
    (hData23 : IsNiceForm n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → PotentialGoodReduction (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((linearSubst4 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → hasIntegralLogTensorExpansion k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have hBaseData := o.linearSubst4 s' N
  have sl := o.action3
  have hFieldAlg := ((o.combineInputs s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 hData23
  have hFieldSpec := (o.combineInputs s' N n d a' b' _ _).1 hFieldAlg
  obtain ⟨p, τ, g1, hTau, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F hFieldSpec.2.2
  obtain ⟨q, g, hs, hO⟩ := o.partialDiagonalSum s' N (N - (n + 1)) d k K F 𝒯 hData23.isMultihomogeneous_action fin mod
  have hPermAux := (hFieldSpec.1 g1).1
  clear hFieldSpec hFieldAlg
  generalize map (algebraMap K (AlgebraicClosure K)) F = poly11 at s1 hD hs hO hPermAux ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((linearSubst4 g1.val poly11).coeff α) := fun α => ((o.latticeInput k _).1 _ _).2 fun D h => by
    rw [← ((hBaseData _ (linearSubst4 g1.val poly11)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : one2 τ i = 1 := Fin.cases (motive := fun i => one2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold multilinearContract
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, linearSubst4 (g1⁻¹ * g j).val (linearSubst4 g1.val poly11) = linearSubst4 (g j).val poly11 := fun j => by
    rw [(hBaseData _ poly11).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, hPi, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (linearSubst4 g1.val poly11)
    (fun j => g1⁻¹ * g j) a0 hBPos7 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) hPermAux
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ poly11 g1 hTau s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : NormalizedFrame k ⊤ (linearSubst4 g1.val poly11) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, one_algebra_map] at core
  obtain ⟨r, f, hfSpec, hn⟩ := nd k K p m τ π hPi
  refine ⟨p, r, τ, f, g1, ind, hfSpec, alg, fun O hOValid => hn O _ ?_⟩
  rintro O' rfl
  have hOver : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact hOValid a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' hOver
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' hOver hT
    obtain ⟨α, M₁, M₂, hWidthBound, hM1, hM2⟩ := c2 j good
    choose c c1 hDistBound25 using hc
    refine has_integral_log_tensor_frame_of_data z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (hM1 D b).trans (hDistBound25 (α b) D)) hWidthBound hM2
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 hDistBound25 using fun b => o.valuationResult k K O' (y b) hOver
    refine has_integral_log_tensor_frame_of_data (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (hDistBound25 b D)).trans (sum_eq_sigma_sum_of_row c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem is_algebraic_adjoin_algebra_irrel {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end PotentialGoodReductionTensor

theorem log_tensor_potential_good_reduction_proof : DirectionsIncluded → tensorInDifferentialFrames → logTensorDescent → logTensorOfPotentialGoodReduction := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 hBPos7 hData23 fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := PotentialGoodReductionTensor.eventual_form_representation3 o nd ℚ K (PotentialGoodReductionTensor.derivation_frame_property_of_alg_closed ci _ _) s N n d a b F 𝒯 a0 hBPos7 hData23 fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => PotentialGoodReductionTensor.is_algebraic_adjoin_algebra_irrel _ _ _ _ (h3 α), h4⟩

end ProjectiveVarieties2
