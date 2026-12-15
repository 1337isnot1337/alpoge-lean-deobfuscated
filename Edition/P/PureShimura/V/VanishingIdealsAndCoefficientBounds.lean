/- Reading edition
Proves that vanishing to order is stable under the subgroup action and that leading
monomials lie in the bounded ring. Elements of the bounded ring have power-series images
with coefficients in the valuation ring.
-/

import P.PureShimura.M.ModelReductionAndFrobeniusLiftSpecs
import P.PureShimura.V.ValuationIntegralityCriterion
import P.PureShimura.V.ValuationsAndPowerSeriesCoefficients
set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.SpanProof
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.AsympMonotone.T
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : LayeredIndex m} {τ : ExponentVector T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem ev_mem_of_wittFamily (h : m.CoordinateFamily V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem h.1) (m.mem_integral_iff.1 a).2
theorem lieCenter (h : m.CoordinateFamily V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.toFamily2 V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := exists_prime_of_valuation ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.ev_mem_of_coords_mem h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem wittFamily_smul_of_valuation_eq_one2 (h : m.CoordinateFamily V x) (v : V.valuation t.1 = 1) : m.CoordinateFamily V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.hOneLeZ2 i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.monomial_homogeneous c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem relfinrank_bounds_of_orbit_card (K : PrimeFieldClosure2 m V Δ) (h : m.CoordinateFamily V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.CoordinateFamily V (t • η • x) := wittFamily_smul_of_valuation_eq_one2 (((K η u).1.2 x).2 h) v
theorem vanishesToOrder_act (h : VanishesAtPoint V Δ x f) (u : η ∈ Δ) : VanishesAtPoint V Δ x (T.ρ η f) := fun g k t v => by
  rw [ev_rho, T.stabilizer_proj_eq_of_cond_indep, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem leadingMonomial_mem_boundedRing (G : TaggedIndex m V p) (c : m.κ →₀ ℕ) (I : LayeredIndex m) : logHeight2 m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.monomial_mem2 V c) (mul_mem (m.z_mem2 V _) (m.A_le_A_top (h.2.gen.1 I)))
theorem coeffsIn_of_mem_boundedRing {σ : Type} (τ : T.R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) (h : ∀ i, rescaleRange V (τ (m.z i))) (a : f ∈ m.A V ⊤) : rescaleRange V (τ f) :=
  (mem_coeffSubring_iff3 (S := V.toSubring)).1 (m.aLeM (S := (coeffSubring5 σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ coeffSubring5 σ _ from τ.commutes c ▸ C_mem_coeffSubring2 k) (fun i => show τ _ ∈ coeffSubring5 σ _ from mem_coeffSubring_iff3.2 (h i)) a)
theorem embed2 (h : m.CoordinatesIn AlgNumbers x) (f : T.R) : T.ev x f ∈ AlgNumbers := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ AlgNumbers := m.aLeM (S := AlgNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ AlgNumbers from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral AlgNumbers (T.ev x f) := (m.isIntegral_over_A_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgNumbers fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem modularAction (hbStep : DensePeriodSubspaceIsTop) (G : TaggedIndex m V p) (k : IsGoodPoint4 m V x I τ) (σ : ExponentVector T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, rescaleRange V (σ (m.z (I b)))) (f : T.R) : (rescaleRange V (τ f) → rescaleRange V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, rescaleRange V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (mem_coeffSubring_iff3 (S := V.toSubring)).1 (sub_mem (mem_coeffSubring_iff3.2 (i b)) (C_mem_coeffSubring2 (k.1.1 _)))
  rw [hbStep T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨coeff_subst_mem V.toSubring z i', fun h b => ?_⟩
  rw [coeff_single_subst z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => valuation_mul_lt_one_of_lt V (h a) (i' a _)
theorem exists_rescaled_family (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : ExponentVector T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.extendedDegree j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.indicatorWeight, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.indicatorWeight f) (τ : T.R →+* productCoeff T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* productCoeff T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, torusCoaction_eval, inv_smul_smul]
  · change (T.indicatorWeight f).eval₂ (τ : T.R →+* productCoeff T ℂ) _ = _
    rw [torusCoaction_homogeneous h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem translateWitt (G : TaggedIndex m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.toFamily2 V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.toFamily2 V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.exists_adapted_valuation
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine valuation_lt_one_of_monic_root ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.mem_hom_iff_intertwines u (k n) (coeff_prod_X_sub_C_mem (w.toSubring.comap T.ι) (fun i => u.int (m.isIntegral_rho (g i).2 (m.mem_integral_iff.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => valuation_coeff_prod_lt_one ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end PureShimura2.Lattice3.SpanProof
