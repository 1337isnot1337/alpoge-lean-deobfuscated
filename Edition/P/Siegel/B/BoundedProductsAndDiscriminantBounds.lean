/- Reading edition
Shows a product over a multiset of bounded algebraic elements remains bounded with
multiplied degree and powered constant, and uses this to derive discriminant and resultant
bounds for minimal polynomials.
-/

import P.Siegel.D.DifferentialOperatorValuationEstimates

set_option autoImplicit false

noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

theorem multiset_prod_bounded {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, diagonalEqualizer T (f x) D B) (hn : s.card ≤ n) : diagonalEqualizer T (s.map f).prod (n * D) (B ^ n) := by
  refine diagonalEqualizer.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (diagonalEqualizer.one2 : diagonalEqualizer T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem of_minpolyLift (h3 : MinpolyLiftBound) (h4 : HeightBoundStatement4) : OrderDiscriminantBound := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (baseKernel T) L := normal_of_alg_closure
  have hi : IsIntegral (baseKernel T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, hPDeg, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (baseKernel T) u).map (algebraMap (baseKernel T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have hNatDeg : P.natDegree = indexWeight T u := by rw [hP, natDegree_map]; rfl
  have hRootsCard : P.roots.card ≤ indexWeight T u := hNatDeg ▸ card_roots' P
  have hPSeparable : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have hUMem : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, diagonalEqualizer T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := baseKernel T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.isAut_unipotent_real g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, diagonalEqualizer T (P.derivative.eval x) (indexWeight T u * D) ((2 * B) ^ indexWeight T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact multiset_prod_bounded h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).sub2 (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans hRootsCard)
  have hDerivativeEval : biquadratic_eval_difference_bounds T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, diagonalEqualizer T (s.map P.derivative.eval).prod (indexWeight T u ^ 2 * D) ((2 * B) ^ indexWeight T u ^ 2) := by
    intro s hs
    have := multiset_prod_bounded (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans hRootsCard)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : intPolyEval T (resultant p p.derivative (indexWeight T u) (indexWeight T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (indexWeight T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, hNatDeg] at this
    rw [← resultant_map_map, ← derivative_map, hPDeg, ← hP, this]
  refine ⟨hDerivativeEval ▸ hd u hUMem, resultant p p.derivative (indexWeight T u) (indexWeight T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact hPSeparable.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ aeval_mem (baseKernel T) (var_mem_adjoin T) _) (hm _ le_rfl)
    rwa [← eval_hom_injective hT.1 (e.trans hΔ.symm)]
  · rw [hDerivativeEval]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) hUMem).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (eval_hom_injective hT.1) (hq.trans hPDeg.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ indexWeight T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end Siegel2.FrobeniusProjectiveFiltration
