/- Reading edition
Shows an element lies in the span of m-th powers of derivatives over a Dedekind model when
every valuation ring containing the model sees a suitable quotient, and records scalar
homogeneity of differential powers.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FiniteMassBound
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma mem_span_powers_of_valuation_subrings (hValuationData3 : DedekindOverringProperties) (A : Subalgebra E K) (hA : IsAffineDedekindModel A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.isDedekind
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have hSmulEq : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra hNonzero
  have hINeTop : I ≠ ⊤ := fun h => hNonzero (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hINeTop
  obtain ⟨a0, ha0, hTop, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ hTop
  obtain ⟨y, s, hsNeZero, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hsNeZero
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have hsMemI : s ∈ I := by
    rw [hI, hSmulEq]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have hCoeS : (algebraMap A K s : K) = s := rfl
      rw [e2, hCoeS] at e
      field_simp at e
      linear_combination -e
    rw [this, ← hSmulEq]
    exact hw _ ha0 y
  have hMaxNeBot : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle hsMemI))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, hMaxNeBot⟩
  let W := (v.valuation K).valuationSubring
  have hASubW : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W hASubW
  obtain ⟨s', hsMemA, hsMemW2, hsSpec4⟩ := ((hValuationData3 K A.toSubring hA.isDedekind hA.fraction).2.2 W hASubW).1 _ hW
  have hsMemIdeal : (⟨s', hsMemA⟩ : A) ∈ I := by
    rw [hI, hSmulEq]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', hsMemA⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, hsSpec4⟩
  have hmem : (⟨s', hsMemA⟩ : A) ∈ v.asIdeal := hle hsMemIdeal
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', hsMemA⟩).2 hmem
  have hsMemW : s' ∈ W := hASubW hsMemA
  have hunit : IsUnit (⟨s', hsMemW⟩ : W) := (W.valuation_eq_one_iff ⟨s', hsMemW⟩).2 hsMemW2
  have hsNeZero2 : s' ≠ 0 := by
    intro h; rw [h, map_zero] at hsMemW2; exact zero_ne_one hsMemW2
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', hsMemW⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have hInvValLe : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hsNeZero2, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hInvValLe (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma power_smul3 (m : ℕ) (c : K) (ω : Ω[K⁄E]) : power2 E m (c • ω) = c ^ m • power2 E m ω := by
  unfold power2
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FiniteMassBound
