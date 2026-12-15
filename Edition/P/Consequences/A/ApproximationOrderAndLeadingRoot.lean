/- Reading edition
Bounds the minimal vanishing order by A/p, factors the approximation locally in the
j-coordinate, and identifies its leading coefficient as a polynomial root.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.G.GaloisConjugatesOfModularPolynomials
public import P.Consequences.L.LocalFactorizationByModularJ
public import P.Consequences.N.NormalizedRootsFromAnalyticFactorization

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups

private lemma good_approx_analytic_at_second {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) :
    AnalyticAt ℂ (fun z => R ψ τ₀ (ofComplex z)) τ₁ := by
  have hb : ∀ i, AnalyticAt ℂ (fun z => b i (ofComplex z)) τ₁ := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.1 (hR.expansion i).1).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ₁.2)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.pos.2.ne'
  have heq : (fun z => R ψ τ₀ (ofComplex z)) = fun z =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₀ * b i' (ofComplex z) := by
    funext z
    rw [← hR.tensor ψ τ₀ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [heq]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

private lemma nat_degree_eval_le_degree_of_one {S K : Type*} [CommRing S] [CommRing K] (f : S →+* K) (a : K)
    (P : MvPolynomial (Fin 2) S) :
    (MvPolynomial.eval₂ (C.comp f) ![C a, X] P).natDegree ≤ P.degreeOf 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← C_pow, ← mul_assoc, ← C_mul]
  exact (natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hs)

private lemma common_order_le_div_prime {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (hDominance5 : analyticOrderDominance t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : IsIsogenyAvoiding ψ τ₀ τ₁) (h0 : modularJ τ₁ ≠ 0) (h1728 : modularJ τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) :
    e ≤ A / p := by
  classical
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with hS
  have hmem : ∀ ψ', ψ' ∈ S ↔ ψ'.det = t := fun ψ' => by simp [hS]
  obtain ⟨Q, hQ, hDegEq31, hconj⟩ := ModularExpansionData.exists_monic_galois_polynomial hR
  obtain ⟨φ, -, hφ, hfac⟩ := hconj (RingEquiv.refl _)
  have hQMapEq : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomicIntegers p).subtype
      ![modularJ z₁, modularJ z₂]) = ∏ ψ' ∈ S, (X - C (R ψ' z₁ z₂)) := by
    intro z₁ z₂
    simpa [hφ rfl] using hfac z₁ z₂
  have hd : Q.natDegree = S.card := by
    have := congrArg natDegree (hQMapEq τ₀ τ₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at this
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨ψ, (hmem ψ).2 hψ⟩
  set c : ℂ[X] := MvPolynomial.eval₂ (C.comp (cyclotomicIntegers p).subtype) ![C (modularJ τ₀), X]
    (Q.coeff 0) with hc
  have hcEval : ∀ w, c.eval w =
      MvPolynomial.eval₂ (cyclotomicIntegers p).subtype ![modularJ τ₀, w] (Q.coeff 0) := by
    intro w
    rw [hc, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext i
      fin_cases i <;> simp
  have hfz : ∀ z : ℂ, c.eval (modularJ (ofComplex z)) = ∏ ψ' ∈ S, -R ψ' τ₀ (ofComplex z) := by
    intro z
    rw [hcEval, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, hQMapEq, coeff_zero_eq_eval_zero,
      eval_prod]
    simp
  have han : AnalyticAt ℂ (fun z => c.eval (modularJ (ofComplex z))) τ₁ := by
    simp_rw [hfz]
    exact Finset.analyticAt_fun_prod _ fun ψ' h => ((hle ψ' ((hmem ψ').1 h)).1).neg
  have hg : ∀ ψ' ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
      ∀ᶠ z in nhds (τ₁ : ℂ), R ψ' τ₀ (ofComplex z) = (z - τ₁) ^ e • g z := fun ψ' h =>
    (natCast_le_analyticOrderAt (hle ψ' ((hmem ψ').1 h)).1).1 (hle ψ' ((hmem ψ').1 h)).2
  choose! g hga hgEq5 using hg
  have hOrderLower : ((e * S.card : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z => (c.map (RingHom.id ℂ)).eval (modularJ (ofComplex z))) τ₁ := by
    rw [Polynomial.map_id]
    refine (natCast_le_analyticOrderAt han).2 ⟨fun z => ∏ ψ' ∈ S, -g ψ' z,
      Finset.analyticAt_fun_prod _ fun ψ' h => (hga ψ' h).neg, ?_⟩
    filter_upwards [(Filter.eventually_all_finset S).2 hgEq5] with z hz
    rw [hfz, Finset.prod_congr rfl fun ψ' h => by rw [hz ψ' h], smul_eq_mul, pow_mul,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ' _ => ?_
    rw [smul_eq_mul, mul_neg]
  have hdvd := linear_pow_dvd_of_j_analytic_order (RingHom.id ℂ) c τ₁ (modularJ τ₁) rfl h0 h1728 _ hOrderLower
  have hc0 : c ≠ 0 := by
    intro hc0
    have hEventuallyNe : ∀ ψ' ∈ S, ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, R ψ' τ₀ (ofComplex z) ≠ 0 := by
      intro ψ' h
      refine ((hle ψ' ((hmem ψ').1 h)).1.eventually_eq_zero_or_eventually_ne_zero).resolve_left
        fun hz => ?_
      exact (hDominance5 ψ ψ' τ₀ τ₁ hψ ((hmem ψ').1 h) hmo).1 (analyticOrderAt_eq_top.2 hz)
    obtain ⟨z, hz⟩ := ((Filter.eventually_all_finset S).2 hEventuallyNe).exists
    have h1 := hfz z
    rw [hc0, eval_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun ψ' h => neg_ne_zero.2 (hz ψ' h)) h1.symm
  have hOrderUpper : e * S.card ≤ S.card * A / p := by
    have h1 := natDegree_le_of_dvd hdvd hc0
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    have h2 := (hDegEq31 0).2
    rw [hd, Nat.sub_zero] at h2
    exact h1.trans ((nat_degree_eval_le_degree_of_one _ _ _).trans h2)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.le_div_iff_mul_le hp] at hOrderUpper ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hcard
  calc S.card * (e * p) = e * S.card * p := by ring
    _ ≤ S.card * A := hOrderUpper

theorem exists_local_j_factor_with_order_bound {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (hDominance5 : analyticOrderDominance t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : IsIsogenyAvoiding ψ τ₀ τ₁) (h0 : modularJ τ₁ ≠ 0) (h1728 : modularJ τ₁ ≠ 1728) :
    ∃ (e : ℕ) (H : ℂ → ℂ), AnalyticAt ℂ H τ₁ ∧ H τ₁ ≠ 0 ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) ∧
      e ≤ A / p := by
  have hPsiCompare := fun ψ' (hψ' : ψ'.det = t) => hDominance5 ψ ψ' τ₀ τ₁ hψ hψ' hmo
  have hOrderEq : analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁ =
      ((analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hPsiCompare ψ hψ).1).symm
  set e := (analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat with he
  obtain ⟨H, hHAnalytic, hHNe, hFactorEq⟩ :=
    exists_analytic_factor_modular_j_pow (good_approx_analytic_at_second hR ψ hψ τ₀ τ₁) h0 h1728 e hOrderEq.ge
  have hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁ := fun ψ' hψ' =>
    ⟨good_approx_analytic_at_second hR ψ' hψ' τ₀ τ₁, hOrderEq ▸ (hPsiCompare ψ' hψ').2⟩
  exact ⟨e, H, hHAnalytic, hFactorEq hOrderEq, hHNe, hle,
    common_order_le_div_prime hR hDominance5 ψ hψ τ₀ τ₁ hmo h0 h1728 e hle⟩

theorem coeff_dvd_and_leading_value_is_root {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (cyclotomicIntegers p))) (hQ : Q.Monic)
    (hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomicIntegers p).subtype
        ![modularJ z₁, modularJ z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)))
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : modularJ τ₁ ≠ 0)
    (h1728 : modularJ τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (hLocalForm2 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H z)
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomicIntegers p, x ∈ E) (x₀ x₁ : E) (hx₀ : (x₀ : ℂ) = modularJ τ₀)
    (hx₁ : (x₁ : ℂ) = modularJ τ₁) (hHMem13 : H τ₁ ∈ E) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specializeFirstVariable (cyclotomicToSubfield p E hE) Q x₀).coeff i) ∧
      (normalizedSpecialization2 (specializeFirstVariable (cyclotomicToSubfield p E hE) Q x₀) x₁ e).IsRoot ⟨H τ₁, hHMem13⟩ := by
  classical
  have hMappedMonic : (Q.map (MvPolynomial.map (cyclotomicToSubfield p E hE))).Monic := hQ.map _
  have hDegEq31 : (Q.map (MvPolynomial.map (cyclotomicToSubfield p E hE))).natDegree = Q.natDegree :=
    hQ.natDegree_map _
  have hMappedEval : specializeFirstVariable (RingHom.id E) (Q.map (MvPolynomial.map (cyclotomicToSubfield p E hE))) x₀ =
      specializeFirstVariable (cyclotomicToSubfield p E hE) Q x₀ := by
    simp only [specializeFirstVariable, Polynomial.map_map]
    congr 1
    ext <;> simp [cyclotomicToSubfield]
  have hMappedIdentity : ∀ z₁ z₂ : ℍ, (Q.map (MvPolynomial.map (cyclotomicToSubfield p E hE))).map
      ((MvPolynomial.eval ![modularJ z₁, modularJ z₂]).comp (MvPolynomial.map E.subtype)) =
      ∏ k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t}, (X - C (R k.1 z₁ z₂)) := by
    intro z₁ z₂
    have hcomp : ((MvPolynomial.eval ![modularJ z₁, modularJ z₂]).comp
        (MvPolynomial.map E.subtype)).comp (MvPolynomial.map (cyclotomicToSubfield p E hE)) =
        MvPolynomial.eval₂Hom (cyclotomicIntegers p).subtype ![modularJ z₁, modularJ z₂] := by
      ext <;> simp [cyclotomicToSubfield]
    rw [Polynomial.map_map, hcomp, hfac, Finset.prod_subtype
      (p := fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) _ (fun ψ => by simp)]
  obtain ⟨h1, h2⟩ := normalized_factor_is_root _ hMappedMonic
    (fun k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t} => R k.1) hMappedIdentity τ₀ τ₁ x₀ x₁ hx₀
    hx₁ h0 h1728 e fun k => hle k.1 k.2
  rw [hMappedEval, hDegEq31] at h1
  rw [hMappedEval] at h2
  exact ⟨h1, h2 ⟨ψ, hψ⟩ H hH hLocalForm2 hHMem13⟩

end ArithmeticResults.DegreeTheory
