import RationalAbc.Elimination.GridSubstitution

/-!
# Negative digit filtration pulled back along Witt translation

Original mathematics: Alpöge–Anonymous–Claude, project 11,
P.M04901:36–54 and P.M28137:267–327. Retain the original
difference bound and translated filtration, sharing the digit-weight
identity with the existing positive filtration.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

section Difference
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    {Φ : Filtration S} {m : ℕ} {σ : Type}

-- Project 11 · P.M04901 · lines 36–54 · adapted
theorem weight_of_aeval_difference (hm : Monotone Φ.F)
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, DegreeBound Φ 0 m (c i))
    (hu : ∀ i, DegreeBound Φ γ m (u i - c i))
    (P : MvPolynomial σ ℤ) :
    DegreeBound Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, DegreeBound Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (DegreeBound.zero (Φ := Φ) (γ := γ) (m := m) (p := p))
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) =
        (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have h0 : DegreeBound Φ 0 m (aeval c P) := by
      simpa using weight_of_totalDegree hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).congr (add_zero γ)).add
      ((h0.mul (hu i)).congr (zero_add γ))

end Difference

section TranslatedFiltration
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M28137 · lines 267–272
variable (dep K) in
def translatedNegativeDigitFiltration [DecidableEq ι] (n : ℕ) (T : Finset ι)
    (y : WittFamily p ι K) : Filtration (WittCoordinatePolynomial K dep) where
  F x := ((weightFiltration K fun v : WittCoordIdx dep =>
    -(digitWeight p n T v : ℤ)).F x).comap
      (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial K dep).toAddMonoidHom
  one := by
    simpa using (weightFiltration K fun v : WittCoordIdx dep =>
      -(digitWeight p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (weightFiltration K fun v : WittCoordIdx dep =>
      -(digitWeight p n T v : ℤ)).mul ha hb

-- Project 11 · P.M28137 · lines 297–312
private theorem translate_difference_coeff (y : WittFamily p ι K) (l : ι) {j : ℕ}
    (hj : j < dep l) :
    translateWitt dep K y ((wittVariables p dep K l -
      mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l).coeff j) =
      X (⟨(l, j), hj⟩ : WittCoordIdx dep) := by
  have hC : WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
      WittCoordinatePolynomial K dep) (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l) =
      mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l := by
    ext1 i
    simp only [mapFamily, WittVector.map_coeff]
    exact (translateWitt dep K y).commutes _
  have hu : WittVector.truncate (dep l)
      (WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial K dep) (wittVariables p dep K l)) =
      WittVector.truncate (dep l) (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l +
        wittVariables p dep K l) :=
    truncate_eval_variables (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y +
      wittVariables p dep K) l
  have htr : WittVector.truncate (dep l)
      (WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial K dep) (wittVariables p dep K l -
          mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l)) =
      WittVector.truncate (dep l) (wittVariables p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htr
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    Coord.coeff_lt_depth hj] at hj'
  exact hj'

-- Project 11 · P.M28137 · lines 314–327
theorem translated_variable_weight [DecidableEq ι] {n : ℕ} (T : Finset ι)
    (y : WittFamily p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    DegreeBound (translatedNegativeDigitFiltration (dep := dep) (K := K) n T y)
      (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (wittVariables p dep K l - mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(digitWeight p n T (⟨(l, j), hj⟩ : WittCoordIdx dep) : ℤ) := by
    rw [digitWeight_eq n T l hj]
    split_ifs <;> ring
  have hX := variable_mem (R := K)
    (fun v : WittCoordIdx dep => -(digitWeight p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change translateWitt dep K y _ ∈
    (weightFiltration K fun v : WittCoordIdx dep => -(digitWeight p n T v : ℤ)).F _
  rw [translate_difference_coeff y l hj]
  exact hX

end TranslatedFiltration


end RationalAbcReading.Elimination
