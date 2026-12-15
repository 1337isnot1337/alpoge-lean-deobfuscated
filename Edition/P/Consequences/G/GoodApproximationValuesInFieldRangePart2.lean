/- Reading edition
For primes p ≥ 1000, combines modular function hypotheses to show that each approximation
value lies in an embedded field containing the cyclotomic integers and the relevant j and
Fricke values.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.M.ModularOrbitMatchingByConjugationPart2
public import P.Consequences.M.ModularActionOnFourierExpansionIndicesPart2
public import P.Consequences.M.ModularValuesOverFieldsContainingJPart2
public import P.Consequences.F.FixedElementsOfAlgebraicSubfields
public import P.Consequences.F.FrickeValuesAndPrincipalCongruenceOrbitsPart2
public import P.Consequences.G.GaloisCompatibilityOfJPolynomialSeriesPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev FrickeIndex (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem mulVec_map_ne_zero {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply hWitness
  have hDetModP : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, hDetModP, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance FrickeIndex.slMulAction (p : ℕ) :
    MulAction SL(2, ℤ) (FrickeIndex p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, mulVec_map_ne_zero g a.1.2⟩, a.2)
  one_smul a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 = a.1.1
    simp
  mul_smul g h a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private noncomputable def scaledFricke (p : ℕ) (a : FrickeIndex p) (τ : ℍ) : ℂ :=
  (frickeScale a.2 p : ℂ) * frickeFunction a.2 p a.1.1 τ

private theorem scaledFricke_smul (p : ℕ) (g : SL(2, ℤ)) (a : FrickeIndex p) (τ : ℍ) :
    scaledFricke p (g • a) τ =
      (frickeScale a.2 p : ℂ) * frickeFunction a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem HasShiftedQExpansion.exists_shifted_cyclotomic_coeffs {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ cyclotomicIntegers p) (hf : HasShiftedQExpansion p A f φ) (B : ℕ) :
    ∃ β : ℕ → cyclotomicIntegers p, HasShiftedQExpansion p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem isIntegral_of_monic_root_coeff_mem (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem ModularExpansionData.basis_value_mem_field_range (hOrbitIntegral : orbitPolynomialIntegral) (hPolyInput4 : jIntegralExpansion) (hFrickeInv2 : frickeInvariance)
    (hFrickeExpansion : frickeIntegralExpansion) (hWpUnits2 : wpDifferenceUnits) (hIndexJ : jSurjectiveOrbits) (hLatticeJ : latticeJEqJ)
    (hF : WeierstrassPFiberDescription) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 1000 ≤ p)
    (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ ι.fieldRange) (τ : ℍ) (hj : modularJ τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → frickeFunction k p v τ ∈ ι.fieldRange) (hL : ModularExpansionData t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, hTSpec, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.exists_equivariant_family_with_perm_lift
  have hSeqExists : ∀ a : T ⊕ FrickeIndex p, ∃ β' : ℕ → cyclotomicIntegers p,
      HasShiftedQExpansion p (A + p) (Sum.elim f (scaledFricke p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact HasShiftedQExpansion.exists_shifted_cyclotomic_coeffs (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, hPhiSpec⟩ := hFrickeExpansion w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact HasShiftedQExpansion.exists_shifted_cyclotomic_coeffs hφ hPhiSpec A
  choose β' hβ' using hSeqExists
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (scaledFricke p) (g • a) (g • τ') =
      Sum.elim f (scaledFricke p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change scaledFricke p (g • w) (g • τ') = scaledFricke p w τ'
      rw [scaledFricke_smul, hFrickeInv2]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ FrickeIndex p => Sum.elim f (scaledFricke p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have hMemSubfield : ∀ a, Sum.elim f (scaledFricke p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (scaledFricke p) a τ) := by
    intro a
    obtain ⟨P, hPSpec, hPc, hPe⟩ := exists_monic_polynomial_root_of_j_mem hOrbitIntegral (Sum.elim f (scaledFricke p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact isIntegral_of_monic_root_coeff_mem _ hPSpec hPc hPe
  have : Algebra.IsAlgebraic ι.fieldRange K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, rfl⟩; exact hint a)
  have halg : ∀ z ∈ K.toSubfield, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ k, P.coeff k ∈ ι.fieldRange) ∧
      P.eval z = 0 := by
    intro z hz
    have hi : IsIntegral ι.fieldRange (⟨z, hz⟩ : K) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    obtain ⟨q, hqm, hq⟩ := (IntermediateField.isIntegral_iff).1 hi
    refine ⟨q.map ι.fieldRange.subtype, (hqm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff k).2
    · rw [Polynomial.eval_map]
      exact hq
  have hBMem : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact hMemSubfield (Sum.inl (c i))
  refine mem_base_of_fixed_by_embeddings ι.fieldRange K.toSubfield hFE halg (b i τ) hBMem fun s hs => ?_
  obtain ⟨g, hg⟩ := exists_smul_matching_conjugate_values hOrbitIntegral hPolyInput4 (Sum.elim f (scaledFricke p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ hMemSubfield (hFE hj)
    (hs _ hj).symm
  have hFrickeInv : ∀ (k : Fin 3) v, v ≠ 0 →
      frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = frickeFunction k p v τ := by
    intro k v hWitness
    have hmem : (frickeScale k p : ℂ) *
        frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (mulVec_map_ne_zero g hWitness))
    have h3 : (frickeScale k p : ℂ) * frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (frickeScale k p : ℂ) * frickeFunction k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, hWitness⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', hGammaSpec, hGammaAux⟩ := congruence_orbit_of_fricke_eq hFrickeInv2 hWpUnits2 hIndexJ hLatticeJ hF hp τ g hFrickeInv
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, hGammaAux]
      _ = b i τ := hL.level γ' i hGammaSpec τ
  have he : (⟨b i τ, hBMem⟩ : K.toSubfield) =
      ⟨Sum.elim f (scaledFricke p) (g • Sum.inl (c i)) τ, hMemSubfield _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end ArithmeticResults
