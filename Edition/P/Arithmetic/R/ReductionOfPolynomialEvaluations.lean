/- Reading edition
Evaluates integral polynomials at a function and shows reduction commutes with evaluation,
giving nonvanishing for transcendental residues and a vanishing criterion via trace
polynomials against a basis.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.PolynomialTraceGeneration
open coordinateData.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def polyEvalHom (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem polyEvalHom_apply (f : L) (P : W[X]) : polyEvalHom W f P = aeval f (P.map (algebraMap W K)) := rfl

def adjoinEvalHom (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem coe_eval_at_eq (f : L) (P : W[X]) : (adjoinEvalHom W f P : L) = polyEvalHom W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem reduce_eval_polynomial (V : ResidualTranscendentalValuation L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    polyEvalHom W f P ∈ V.V ∧ V.reduce2 (polyEvalHom W f P) = aeval (V.reduce2 f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.residue_add2 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : polyEvalHom W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [polyEvalHom_apply, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.residue_mul2 ha (pow_mem hf n), V.reduce_pow5 hf, V.reduce_algebraMap3]

theorem sum_mem_and_residue_sum2 (V : ResidualTranscendentalValuation L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.reduce2 (∑ i ∈ s, g i) = ∑ i ∈ s, V.reduce2 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.residue_zero]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.residue_add2 h1 h2.1, h2.2]⟩

theorem reduced_eval_ne_zero_of_transcendental (V : ResidualTranscendentalValuation L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.reduce2 f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.reduce2 (polyEvalHom W f P) ≠ 0 := by
  rw [(reduce_eval_polynomial V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem residue_eq_zero_of_trace_coeffs_vanish {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', HasPolynomialTrace f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : ResidualTranscendentalValuation L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.reduce2 f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, HasPolynomialTrace f (w * β a) ((q a).map (algebraMap W K))) (hResidueZero4 : ∀ a, (q a).map (residue W) = 0) :
    V.reduce2 w = 0 := by
  classical
  set ι := adjoinEvalHom W f with hι
  have hTracePair : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (coe_eval_at_eq f _).symm)
  have hTraceW : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (coe_eval_at_eq f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← hTraceW, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, hTracePair, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have hMulVec : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have hAdjugate : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, hMulVec, hAdjugate]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : polyEvalHom W f p.det * w = ∑ a, polyEvalHom W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← coe_eval_at_eq, ← coe_eval_at_eq]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have hResidueZero : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, hResidueZero4]
  have hD' := reduce_eval_polynomial V hf p.det
  have hlhs := V.residue_mul2 hD'.1 hw
  rw [h3] at hlhs
  have hEvalMem : ∀ a, polyEvalHom W f (R a) * β a ∈ V.V ∧ V.reduce2 (polyEvalHom W f (R a) * β a) = 0 := fun a => by
    have hr := reduce_eval_polynomial V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.residue_mul2 hr.1 (hβ a), hr.2, hResidueZero, map_zero, zero_mul]
  rw [(sum_mem_and_residue_sum2 V _ _ fun a _ => (hEvalMem a).1).2, Finset.sum_eq_zero fun a _ => (hEvalMem a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (reduced_eval_ne_zero_of_transcendental V hf hT hD)

end ArithmeticCore.Pipeline.PolynomialTraceGeneration
