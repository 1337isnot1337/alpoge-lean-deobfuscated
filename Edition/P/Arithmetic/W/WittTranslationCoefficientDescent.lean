/- Reading edition
Shows that linear functionals commute with integer polynomial substitutions and uses this
compatibility with Witt translations to deduce submodule membership for every coefficient.
-/

import P.Arithmetic.T.TranslatedWittColumnVanishingCriteria

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

private def mapCoeffsLinear2 {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_map_coeffs2 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (mapCoeffsLinear2 L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_aeval_map_coeffs {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (mapCoeffsLinear2 L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : mapCoeffsLinear2 L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_map_coeffs2, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : mapCoeffsLinear2 L (f + g) = mapCoeffsLinear2 L f + mapCoeffsLinear2 L g := by
      ext b
      simp only [coeff_map_coeffs2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem nat_cast_add_witt_var_eq_map {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (CoordPolynomial R fun _ : ι => m + 1)) + wittVariables p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (CoordPolynomial ℤ fun _ : ι => m + 1)) + wittVariables p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [wittVariables, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def integerWittTranslationCoord {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : CoordIndex fun _ : ι => m + 1) : CoordPolynomial ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (CoordPolynomial ℤ fun _ : ι => m + 1)) + wittVariables p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem eval_natCast_add_wittVariables {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : CoordPolynomial R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (CoordPolynomial R fun _ : ι => m + 1)) + wittVariables p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (integerWittTranslationCoord p m a v)) G := by
  simp only [ev, nat_cast_add_witt_var_eq_map (R := R), WittVector.map_coeff]
  rfl

theorem all_coeff_mem_of_translation_bounds : TranslatedWittSubmoduleReduction := by
  intro hPeriodInput3 hGridPoint p _ m B d K A ι _ _ _ _ _ Z G hB hd hLow4 hInitialBound γ
  by_contra hγ
  obtain ⟨L, hL, hDataZ⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have hLocMap2 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [hDataZ, Submodule.mem_bot] at this
  let f : CoordPolynomial K fun _ : ι => m + 1 := mapCoeffsLinear2 L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_map_coeffs2 L G
  have key := hPeriodInput3 hGridPoint p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply hLow4
    intro hbAux11
    exact (mem_support_iff.mp hb) (by rw [hcoeff, hLocMap2 _ hbAux11])
  · intro a ha c hc
    apply hInitialBound a ha c
    intro hCardAux8
    rw [mem_support_iff, eval_natCast_add_wittVariables, coeff_aeval_map_coeffs, ← eval_natCast_add_wittVariables] at hc
    exact hc (hLocMap2 _ hCardAux8)

end ArithmeticCore.FixedDegree2
