/- Reading edition
Produces scaled monomial membership statements in powers of a generated submodule from a
transcendence basis built from multiplicative combinations, then assembles a frame from
controlled generators.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.V.ValuationBoundsToSubmodulePowers
import P.AdditionalResults.V.ValuativeSpanPowerBounds
import P.AdditionalResults.L.LaurentMonomialsAndFilteredJacobians

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ComputablePointCovers
open Set DerivationHeights.Frame2.J IntermediateField Submodule Filter
open UniformBounds2.AdaptedBasisBounds.Descent6

variable {F K κ : Type} [Field F] [Field K] [Algebra F K] {M n : ℕ} {x : Fin M → K}

theorem exists_scalar_mul_mem_pow {s : Fin n → K} (s0 : s ≠ 0) (g : RatiosGenerate F (range s)) (x : Fin M → K) : ∃ θ ≠ (0 : K), ∃ c, 0 < c ∧ ∀ i, θ * x i ∈ toFamily2 F s ^ c := by
  obtain ⟨o, (h : s o ≠ 0)⟩ := Function.ne_iff.1 s0
  have hAdjoinTop : adjoin F (range fun j => s j / s o) = ⊤ := top_le_iff.1 (g.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rw [← div_div_div_cancel_right₀ h]
    exact div_mem (subset_adjoin F (range fun j => s j / s o) ⟨i, rfl⟩) (subset_adjoin F (range fun j => s j / s o) ⟨j, rfl⟩))))
  obtain ⟨d, d0, e⟩ := ValuativePowerInclusions.den (Z := span F (range fun j => s j / s o)) (subset_span ⟨o, div_self h⟩) (fun i => subset_span ⟨i, rfl⟩) hAdjoinTop x
  obtain ⟨c, p, c0⟩ := (e.and (eventually_gt_atTop 0)).exists
  have le : span F {s o} * span F (range fun j => s j / s o) ≤ toFamily2 F s := by
    rw [span_mul_span]
    refine span_mono ?_
    rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (mul_div_cancel₀ _ h).symm⟩
  refine ⟨s o ^ c * d, mul_ne_zero (pow_ne_zero _ h) d0, c, c0, fun i => pow_le_pow_left' le c ?_⟩
  rw [mul_pow, mul_assoc]
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) c) (p i)

theorem exists_monomial_quotient_mem_pow [Fintype κ] {l : ℕ} {X : K} {e : Fin l → K} {h : κ → K} (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) (hXNeZero5 : X ≠ 0) (hX : X ∈ range x)
    (he : ∀ j, X * e j ∈ range x) (e0 : ∀ j, e j ≠ 0) (hMonomial3 : ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) (tb : IsTranscendenceBasis F h) (d : K) :
    ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a)) ∈ toFamily2 F x ^ A := by
  have hX' : X ∈ toFamily2 F x := subset_span hX
  have hMemSpan (j) : X * e j ∈ toFamily2 F x := subset_span (he j)
  choose A hA using hMonomial3
  obtain ⟨p, hp, q, hq, r⟩ := exists_fraction_repr3 hXNeZero5 o top (boundedRatioSubalgebra hX' hMemSpan) (fun i => ⟨1, 0, by
    simpa [hXNeZero5] using show x i ∈ toFamily2 F x from subset_span (mem_range_self i)⟩) d⁻¹
  obtain ⟨P, P0, w⟩ := exists_poly_mul_div_mem tb (boundedRatioSubalgebra hX' hMemSpan) (fun i => hA i ▸ prod_zpow_mem_boundedSubalgebra hX' hMemSpan e0 _) hp hq
  obtain ⟨γ, m⟩ := MvPolynomial.support_nonempty.2 P0
  obtain ⟨a, ν, t⟩ := mul_mem w (prod_mem (t := Finset.univ) fun i _ => pow_mem (show (h i)⁻¹ ∈ boundedRatioSubalgebra hX' hMemSpan by
    rw [hA, ← Finset.prod_inv_distrib]
    simpa only [Pi.neg_apply, zpow_neg] using prod_zpow_mem_boundedSubalgebra hX' hMemSpan e0 (-A i)) (γ i))
  refine ⟨P, γ, a + ∑ j, (∑ j, ν j - ν j), ∑ j, ν j, m, ?_⟩
  · rw [pow_add (toFamily2 F x)]
    convert Submodule.mul_mem_mul t (prod_pow_mul_pow_mem_pow hX' hMemSpan (fun j => ∑ j, ν j - ν j) le_rfl) using 1
    have : (∏ j, e j) ^ ∑ j, ν j = (∏ j, e j ^ ν j) * ∏ j, e j ^ (∑ j, ν j - ν j) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))]
    simp only [inv_pow, Finset.prod_inv_distrib]
    rw [this, ← r, div_eq_mul_inv, mul_inv, pow_add]
    ring

theorem frame_from_controlled_generators_proof (ch : UniformBounds2.LocalMonomialFactorization) : UniformBounds2.FrameFromControlledGenerators := by
  intro F K _ _ _ _ fg κ _ _ y D hD m m0 n s s0 kl g
  obtain ⟨Z₀, hZ0⟩ := id fg
  obtain ⟨oIdx, (n0 : s oIdx ≠ 0)⟩ := Function.ne_iff.1 s0
  have : Nonempty (Fin n) := ⟨oIdx⟩
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := ValuationSpanBounds.exists_bounded_monomial_family (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × Fin n)
    (fun O _ _ _ s => ValuativePowerInclusions.valuation_prod_le_prod_outside O s) (fun u => s u.2.2.2 ≠ 0 ∧ (∀ i, ∃ A : Fin u.1 → ℤ, u.2.2.1 i = ∏ j, u.2.1 j ^ A j) ∧
      s u.2.2.2 = (∏ j, u.2.1 j) * (map_log_jacobian_det D u.2.2.1 / ∏ c, u.2.2.1 c) ^ m)
    (fun u => range u.2.1 ∪ range fun j => s j / s u.2.2.2) (fun _ => (finite_range _).union (finite_range _)) (fun O hO => by
      obtain ⟨o, hoMax⟩ := Finite.exists_max fun j => O.valuation (s j)
      have p := ((Valuation.pos_iff _).2 n0).trans_le (hoMax oIdx)
      obtain ⟨l, e, h, hlSpec, q⟩ := ch F K fg κ y D hD m m0 _ ((Valuation.pos_iff _).1 p) (kl o) O hO
      exact ⟨⟨l, e, h, o⟩, ⟨(Valuation.pos_iff _).1 p, q⟩, union_subset (range_subset_iff.2 hlSpec) (range_subset_iff.2 fun j =>
        (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ p).2 (hoMax j))))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 hExpRepr using fun i => ValuationSpanBounds.pad_product_representation (hL i) (u i).2.1
  obtain ⟨N, hN⟩ := h3 (L + 2)
  obtain ⟨θ, t0, c, c0, hc⟩ := exists_scalar_mul_mem_pow s0 g x
  have top : adjoin F (range x) = ⊤ := top_le_iff.1 (hZ0.ge.trans (adjoin.mono _ _ _ ((subset_union_right.trans (subset_insert _ _)).trans h1)))
  have a1 (i) : X i ∈ range x := mul_one (X i) ▸ (h2 i).2.2 1 (.inl rfl)
  have a2 (i j) : X i * e i j ∈ range x := (h2 i).2.2 _ (insert_subset_insert subset_union_left (e1 i j))
  refine ⟨M, b, L, N, c, x, X, e, fun i => (u i).2.2.1, θ, ⟨(insert_subset_insert subset_union_left).trans h1, fun i =>
    ⟨(h2 i).2.1, a1 i, a2 i, (u i).2.2.2, (h2 i).1.1, fun j => ?_, ?_⟩, hN⟩, top, t0, c0, hc, fun i d _ => ?_⟩
  · rw [mul_div_assoc]
    exact (h2 i).2.2 _ (.inr (.inr ⟨j, rfl⟩))
  · rw [e2]
    exact (h2 i).1.2.2
  · obtain ⟨⟨p, q, r⟩, x0, -⟩ := h2 i
    rw [r, ← e2, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at p
    exact exists_monomial_quotient_mem_pow (h1 (.inl rfl)) top x0 (a1 i) (a2 i) (fun j => p.1 j (Finset.mem_univ j))
      (fun a => (q a).elim fun A hA => (hExpRepr i A).imp fun _ z => hA.trans z)
      (transcendence_basis_of_jacobian_ne_zero hD.tb fun z => p.2 (by rw [z, zero_div, zero_pow m0.ne'])) d

end UniformBounds2.ComputablePointCovers
