/- Reading edition
Transports frame solutions and ideal vanishing along ring homomorphisms; proves
Witt-vector lemmas for Verschiebung and Frobenius, units and simple roots from
coefficient `0`, and truncation agreement. For a monic polynomial over
`MvPolynomial (Fin s) k`, normalizes its irreducible factors to monic irreducible
factors whose product is the polynomial, with the product of all but one factor as
cofactor. Bounds total degrees after substitution, constant-parameter specialization,
and `optionEquivLeft`. Transports irreducibility along a retraction, and hence sends
each normalized factor, for `0 < n`, to an irreducible polynomial over the level field.
Lifts a residue root of the specialized equation to a Witt frame realization when the
specialized denominator does not vanish at the residue coordinates, and replaces a
realization by one with truncated auxiliary coordinates.
Warning: `exists_glb_finite_approx` asserts no greatest lower bound;
`eval_specializedEquation` is about an arbitrary polynomial, not
`specializedEquation`; `constantSpecialization` and `totalDegree_constant_eval_le`
specialize only the parameter variables to constants, leaving the remaining variables;
`normalizedFactor` is proved monic and irreducible only under `q.Monic`; `hThetaEval`
is coefficient agreement below `n`, not an evaluation.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import P.ExplicitBounds.W.WittRootLiftingByVerschiebung

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels.ResidueLifting
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section ImportedGeneralCase
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_eval_parameters2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalParamsAndVars c x) = evalParamsAndVars (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalParamsAndVars]
  · intro i; cases i <;> simp [evalParamsAndVars]

theorem map_eval_parameters2 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalParamsAndVars c x f) = evalParamsAndVars (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_eval_parameters2]; rfl

theorem map_eval_univariate2 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalAtRoot c x Θ a) = evalAtRoot (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalAtRoot, Polynomial.hom_eval₂, comp_eval_parameters2]

theorem ideal_vanishing_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : vanishesOnIdeal I c) : vanishesOnIdeal I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem map_point2 {Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittPerturbations.IsFrameSolution 𝓜 c T Θ v) :
    WittPerturbations.IsFrameSolution 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_eval_parameters2]; exact h1.map φ, by rw [← map_eval_univariate2, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_eval_parameters2, ← map_eval_univariate2, ← map_mul, h3 f]

end ImportedGeneralCase

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem iterate_verschiebung_mul2 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem coeff_zero_iterate_frobenius2 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eq_zero_of_mul_eq_zero_of_unit_coeff_zero2 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, iterate_verschiebung_mul2]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, coeff_zero_iterate_frobenius2, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem eq_of_simple_root_of_coeff_zero_eq [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_unit_coeff_zero2 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem is_unit_of_coeff_zero_is_unit [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem agreeUpTo_of_truncate_eq {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : Construction6.coeffsAgreeBelow n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem truncate_eq_of_agreeUpTo {n : ℕ} {a b : WittVector p R} (h : Construction6.coeffsAgreeBelow n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def factorList (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def normalizedFactor (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorList q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (factorList q).get i * Polynomial.C (Ring.inverse ((factorList q).get i).leadingCoeff)

def productExceptFactor (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorList q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, normalizedFactor q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem factor_dvd (i : Fin (factorList q).length) : (factorList q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem factor_irreducible (i : Fin (factorList q).length) :
    Irreducible ((factorList q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem is_unit_leading_coeff_factor_of_monic (hq : q.Monic) (i : Fin (factorList q).length) :
    IsUnit ((factorList q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := factor_dvd i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem isUnit_C_inverse_leadingCoeff (hq : q.Monic) (i : Fin (factorList q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((factorList q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (is_unit_leading_coeff_factor_of_monic hq i).unit ▸
    (is_unit_leading_coeff_factor_of_monic hq i).unit⁻¹.isUnit)

theorem normalizedFactor_monic (hq : q.Monic) (i : Fin (factorList q).length) :
    (normalizedFactor q i).Monic := by
  have hu := is_unit_leading_coeff_factor_of_monic hq i
  unfold normalizedFactor Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem normalizedFactor_irreducible (hq : q.Monic) (i : Fin (factorList q).length) :
    Irreducible (normalizedFactor q i) :=
  (associated_mul_unit_right ((factorList q).get i) _ (isUnit_C_inverse_leadingCoeff hq i)).irreducible_iff.mp
    (factor_irreducible i)

theorem prod_normalizedFactor (hq : q.Monic) : ∏ i, normalizedFactor q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => normalizedFactor_monic hq i) hq ?_
  have h1 : Associated (∏ i, normalizedFactor q i) (∏ i, (factorList q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnit_C_inverse_leadingCoeff hq i)
  have h2 : ∏ i, (factorList q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, factorList, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem normalizedFactor_mul_cofactor (hq : q.Monic) (i : Fin (factorList q).length) :
    normalizedFactor q i * productExceptFactor q i = q := by
  rw [productExceptFactor, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_normalizedFactor hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem total_degree_aeval_le_of_degree_le_one2 {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem totalDegree_constant_eval_le {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (evalParamsAndVars
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : evalParamsAndVars (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [evalParamsAndVars, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact total_degree_aeval_le_of_degree_le_one2 _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem totalDegree_optionEquiv_le {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aeval_optionEquivLeft_symm {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducible_map_of_retraction {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hMapMapEq : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have hMapLeadingCoeffNeZero : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hMapLeadingCoeffNeZero
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hMapMapEq] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hMapMapEq]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section CombinationSystem
variable (k : Type) [Field k] (s n : ℕ)

abbrev LevelRing : Type := CoordPolynomial k fun _ : Fin s => n

abbrev LevelField : Type := FractionRing (LevelRing k s n)

def baseCoordinate (hn : 0 < n) (l : Fin s) : CoordIndex fun _ : Fin s => n := ⟨(l, 0), hn⟩

def renameZeroCoords (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] LevelRing k s n :=
  rename (baseCoordinate s n hn)

def levelRetraction : LevelRing k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : CoordIndex (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem retraction_comp_embedding (hn : 0 < n) :
    (levelRetraction k s n).toRingHom.comp (renameZeroCoords k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (levelRetraction k s n).comp (renameZeroCoords k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, renameZeroCoords, rename_X, levelRetraction, aeval_X]
      simp [baseCoordinate]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem levelEmbedding_injective (hn : 0 < n) : Function.Injective (renameZeroCoords k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [baseCoordinate] using congrArg (fun v : CoordIndex (fun _ : Fin s => n) => v.1.1) h

def toLevelField2 (hn : 0 < n) : MvPolynomial (Fin s) k →+* LevelField k s n :=
  (algebraMap (LevelRing k s n) (LevelField k s n)).comp (renameZeroCoords k s n hn).toRingHom

def liftedFactor (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (factorList q).length) : Polynomial (LevelField k s n) :=
  (normalizedFactor q i).map (toLevelField2 k s n hn)

theorem liftedFactor_irreducible {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (factorList q).length) : Irreducible (liftedFactor k s n q hn i) := by
  rw [liftedFactor, toLevelField2, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((normalizedFactor_monic hq i).map _)).mp
    (irreducible_map_of_retraction _ _ (retraction_comp_embedding k s n hn) (normalizedFactor_monic hq i)
      (normalizedFactor_irreducible hq i))

end CombinationSystem

section WittEval
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p))

def constantSpecialization : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (PrimeFieldClosure p) :=
  evalParamsAndVars (fun g => C ((c g).coeff 0)) X

def specializedDenominator2 : MvPolynomial (Fin s) (PrimeFieldClosure p) := constantSpecialization (s := s) c 𝓜.dl

def specializedEquation : Polynomial (MvPolynomial (Fin s) (PrimeFieldClosure p)) := 𝓜.W.map (constantSpecialization c)

theorem specializedEquation_monic : (specializedEquation 𝓜 c).Monic := 𝓜.monic.1.map _

theorem comp_C_coeff_zero {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) :
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem evalAlgHom_specialization {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParamsAndVars (fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (constantSpecialization c f) := by
  have h := map_eval_parameters2 (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [comp_C_coeff_zero] at h
  rw [constantSpecialization]
  exact h.symm

theorem eval_specializedEquation {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalAtRoot (fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (constantSpecialization c)).map (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, evalAtRoot, constantSpecialization, comp_eval_parameters2,
      comp_C_coeff_zero]
  rfl

abbrev liftedConstants (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)

theorem constantCoeff_liftedConstants (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] :
    WittVector.constantCoeff ∘ liftedConstants c S = fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def residueEval {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S) :
    MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S :=
  aeval fun l => (T l).coeff 0

theorem constantCoeff_eval_specialization {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (evalParamsAndVars (liftedConstants c S) T f).coeff 0 = residueEval T (constantSpecialization c f) := by
  have h := map_eval_parameters2 WittVector.constantCoeff (liftedConstants c S) T f
  rw [constantCoeff_liftedConstants] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => residueEval T (X l) := by
    funext l; simp [residueEval]
  rw [← WittVector.constantCoeff_apply, h, hx, evalAlgHom_specialization]

theorem constantCoeff_evalAtRoot {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (T : CoordinateFamily p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (evalAtRoot (liftedConstants c S) T θ a).coeff 0 =
      ((a.map (constantSpecialization c)).map (residueEval T : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S)).eval
        (θ.coeff 0) := by
  have h := map_eval_univariate2 WittVector.constantCoeff (liftedConstants c S) T θ a
  rw [constantCoeff_liftedConstants] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => residueEval T (X l) := by
    funext l; simp [residueEval]
  rw [← WittVector.constantCoeff_apply, h, hx, eval_specializedEquation, WittVector.constantCoeff_apply]

variable {c}

theorem exists_lift_of_residue_root {I : Ideal (MvPolynomial γ ℤ)} (hM : satisfiesFrameIdentities 𝓜 I)
    (hc : vanishesOnIdeal I c) {F : Type} [Field F] [Algebra (PrimeFieldClosure p) F] (T : CoordinateFamily p (Fin s) F) (r :
        F)
    (hd : residueEval T (specializedDenominator2 𝓜 c) ≠ 0)
    (hr : ((specializedEquation 𝓜 c).map (residueEval T : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : CoordinateFamily p Φ F), Θ.coeff 0 = r ∧ isWittFrameRealization 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) F).injective p
  have hClosed17 : vanishesOnIdeal I (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0)) :=
    ideal_vanishing_map ((algebraMap (PrimeFieldClosure p) F).comp WittVector.constantCoeff) hc
  have hEvalDlIsUnit : IsUnit (evalParamsAndVars (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0))
      (fun l => residueEval T (X l)) 𝓜.dl) := by
    rw [evalAlgHom_specialization]; exact hd.isUnit
  have hEvalAtRoot : evalAtRoot
      (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0)) (fun l => residueEval T (X l)) r
      𝓜.W = 0 := by
    rw [eval_specializedEquation]; exact hr
  have hSpec24 := (hM F _ _ r (fun f => ↑hEvalDlIsUnit.unit⁻¹ * evalAtRoot (fun g => algebraMap (PrimeFieldClosure p) F
    ((c g).coeff 0)) (fun l => residueEval T (X l)) r (𝓜.el f)) hClosed17 hEvalDlIsUnit hEvalAtRoot
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [eval_specializedEquation] at hSpec24
  obtain ⟨Θ, hΘ, hThetaCoeffAgreeBelowOne⟩ := WittPerturbations.witt_root_lifting p F 1 (𝓜.W.map (evalParamsAndVars
      (liftedConstants c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (evalAtRoot (liftedConstants c F) T _ 𝓜.W).coeff 0 = 0
      rw [constantCoeff_evalAtRoot, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((evalAtRoot (liftedConstants c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [constantCoeff_evalAtRoot, WittVector.teichmuller_coeff_zero]
      exact hSpec24)
  have hdl : IsUnit (evalParamsAndVars (liftedConstants c F) T 𝓜.dl) :=
    is_unit_of_coeff_zero_is_unit (by rw [constantCoeff_eval_specialization]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalAtRoot (liftedConstants c F) T Θ (𝓜.el f),
    (hThetaCoeffAgreeBelowOne 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def truncateCoords {F : Type} [CommRing F] (n : ℕ) (T : CoordinateFamily p (Fin s) F) : CoordinateFamily p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem exists_glb_finite_approx {I : Ideal (MvPolynomial γ ℤ)} (hM : satisfiesFrameIdentities 𝓜 I)
    (hc : vanishesOnIdeal I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (PrimeFieldClosure p) F]
    {T : CoordinateFamily p (Fin s) F} {Θ : WittVector p F} {v : CoordinateFamily p Φ F} (h : isWittFrameRealization 𝓜 p c T Θ v) :
    ∃ (theta3 : WittVector p F) (v' : CoordinateFamily p Φ F), isWittFrameRealization 𝓜 p c (truncateCoords n T) theta3 v' ∧
      theta3.coeff 0 = Θ.coeff 0 ∧ ∀ f, Construction6.coeffsAgreeBelow n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) F).injective p
  obtain ⟨hdl, hW, hPointAux⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ truncateCoords n T = tr ∘ T := funext fun l =>
    truncate_eq_of_agreeUpTo fun j hj => by simp [truncateCoords, hj]
  have hClosed17 : vanishesOnIdeal I (liftedConstants c F) :=
    ideal_vanishing_map (WittVector.map (algebraMap (PrimeFieldClosure p) F)) hc
  have hTruncateEval : ∀ θ a, tr (evalAtRoot (liftedConstants c F) (truncateCoords n T) θ a) =
      tr (evalAtRoot (liftedConstants c F) T θ a) := fun θ a => by
    rw [map_eval_univariate2, map_eval_univariate2, hT]
  have hat : ∀ f, tr (evalParamsAndVars (liftedConstants c F) (truncateCoords n T) f) =
      tr (evalParamsAndVars (liftedConstants c F) T f) := fun f => by
    rw [map_eval_parameters2, map_eval_parameters2, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    agreeUpTo_of_truncate_eq h 0 hn
  have hSpec24 := (hM _ (liftedConstants c F) T Θ v hClosed17 hdl hW hPointAux).1
  obtain ⟨theta3, hThetaAuxSpec, hThetaEval⟩ := WittPerturbations.witt_root_lifting p F n
    (𝓜.W.map (evalParamsAndVars (liftedConstants c F) (truncateCoords n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply agreeUpTo_of_truncate_eq
      change tr (evalAtRoot (liftedConstants c F) (truncateCoords n T) Θ 𝓜.W) = tr 0
      rw [hTruncateEval, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((evalAtRoot (liftedConstants c F) (truncateCoords n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (hTruncateEval Θ _)]
      exact hSpec24.map WittVector.constantCoeff)
  have hDlIsUnit : IsUnit (evalParamsAndVars (liftedConstants c F) (truncateCoords n T) 𝓜.dl) :=
    is_unit_of_coeff_zero_is_unit (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have hTruncateThetaEq : tr theta3 = tr Θ := truncate_eq_of_agreeUpTo hThetaEval
  refine ⟨theta3,
      fun f => ↑hDlIsUnit.unit⁻¹ * evalAtRoot (liftedConstants c F) (truncateCoords n T) theta3 (𝓜.el f),
    ⟨hDlIsUnit, by rw [Polynomial.eval_map] at hThetaAuxSpec; exact hThetaAuxSpec,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hThetaEval 0 hn, fun f => ?_⟩
  apply agreeUpTo_of_truncate_eq
  apply (hdl.map tr).mul_left_cancel
  have e1 : evalParamsAndVars (liftedConstants c F) (truncateCoords n T) 𝓜.dl * (↑hDlIsUnit.unit⁻¹ *
      evalAtRoot (liftedConstants c F) (truncateCoords n T) theta3 (𝓜.el f)) =
        evalAtRoot (liftedConstants c F) (truncateCoords n T) theta3 (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (evalAtRoot (liftedConstants c F) (truncateCoords n T) theta3 (𝓜.el f)) =
      tr (evalAtRoot (liftedConstants c F) T Θ (𝓜.el f)) := by
    rw [map_eval_univariate2, map_eval_univariate2, hT, hTruncateThetaEq]
  calc tr (evalParamsAndVars (liftedConstants c F) T 𝓜.dl) * tr (↑hDlIsUnit.unit⁻¹ *
        evalAtRoot (liftedConstants c F) (truncateCoords n T) theta3 (𝓜.el f)) =
        tr (evalParamsAndVars (liftedConstants c F) (truncateCoords n T) 𝓜.dl * (↑hDlIsUnit.unit⁻¹ *
          evalAtRoot (liftedConstants c F) (truncateCoords n T) theta3 (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (evalAtRoot (liftedConstants c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (evalParamsAndVars (liftedConstants c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, hPointAux f]

end WittEval

end ArithBounds.ProjectiveEstimates.OrderedLevels.ResidueLifting
