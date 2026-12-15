/- Reading edition
Proves monotonicity and computability of prime thresholds and combines degree bounds,
off-diagonal nonvanishing and weight raising to show these thresholds suffice for explicit
forms.
-/

module
public import P.AbelianHeights.C.ConeFormStatements
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial SlotRelation

theorem rootData_iff_exists_prime_bound (𝒞 : Cone) (g e b : ℕ) :
    𝒞.hasSeparableRootPresentations g e b ↔ ∃ p₁, 𝒞.hasSeparableRootAtlases g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem rootData_mono_prime {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.hasSeparableRootAtlases g e b p₁) : 𝒞.hasSeparableRootAtlases g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem formsExist_mono_bound {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.RegularFunctionsWithPrimeBound g e b p₁) : 𝒞.RegularFunctionsWithPrimeBound g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem integralBound_mono {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.hasWeightZeroDegreeBound c) :
    𝒞.hasWeightZeroDegreeBound c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem exists_integralBound (𝒞 : Cone) : ∃ c, 𝒞.hasWeightZeroDegreeBound c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem integralBound_of_isBounded {𝒞 : Cone} {s : ℕ} (h : 𝒞.HasComplexityAtMost s) :
    𝒞.hasWeightZeroDegreeBound (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem primeThreshold_mono {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    maxWithSum p₁ b c ≤ maxWithSum p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem primrec_primeThreshold : Primrec fun x : ℕ × ℕ × ℕ => maxWithSum x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem computable_primeThreshold2 : Computable fun x : ℕ × ℕ × ℕ => maxWithSum x.1 x.2.1 x.2.2 :=
  primrec_primeThreshold.to_comp

theorem primrec_squaredThreshold :
    Primrec fun x : ℕ × ℕ × ℕ => boundedConePrimeThreshold x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem computable_squaredThreshold :
    Computable fun x : ℕ × ℕ × ℕ => boundedConePrimeThreshold x.1 x.2.1 x.2.2 :=
  primrec_squaredThreshold.to_comp

theorem lt_mul_thetaFrameExponent_sub_two {g : ℕ} (hg : 0 < g) : g < g * thetaFrameExponent g - 2 := by
  have h : 5 ≤ thetaFrameExponent g := by
    unfold thetaFrameExponent
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem exists_forms_after_weight_shift (formDegreeBound : formDegreeBoundStatement) (hoff : offDiagonalNonvanishingStatement)
    (weightRaise : weightRaiseStatement) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.hasWeightZeroDegreeBound c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.IsPoint2 (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (hCases17 : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → CoordPolynomial k 𝒞.depth}
    (hP : 𝒞.RegularWittPolynomialFamily x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → CoordPolynomial k 𝒞.depth, 𝒞.RegularWittPolynomialFamily x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → CoordPolynomial k 𝒞.depth, 𝒞.RegularWittPolynomialFamily x g (p * e + b') Q := by
    rcases hCases17 with rfl | hCases17
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine hCases17.imp (fun h0 hdvd => ?_) fun hAlt => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left hAlt (Fact.out : p.Prime).pos
        omega
    have h := weightRaise 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.weightedDeg_le f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', hIndexWeightEq⟩ := formDegreeBound 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (hIndexWeightEq f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem prime_threshold_suffices (coneInput3 : wittNonvanishingFamilyExists) (hAssociated : rootFiberFormsStatement)
    (formDegreeBound : formDegreeBoundStatement) (hoff : offDiagonalNonvanishingStatement) (weightRaise : weightRaiseStatement) :
    regularFunctionsFromDegreeBound maxWithSum := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, hqRoot, hq, hSep, hA⟩ hc hb hCases17 d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := coneInput3 𝒞
  obtain ⟨hsep, hDisc⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := hAssociated 𝒞 p _ root q g (p * e + b) c₀ hqRoot hq hSep hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := hDisc ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, hIndexWeightEq⟩ := exists_forms_after_weight_shift formDegreeBound hoff weightRaise hc hx hb hCases17
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, hIndexWeightEq f, h.weightedDeg_le f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem squared_threshold_suffices (h : regularFunctionsFromDegreeBound maxWithSum) :
    regularFunctionsFromConeBound boundedConePrimeThreshold :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (integralBound_of_isBounded hs)

theorem explicit_threshold_assembly (formDegreeBound : formDegreeBoundStatement) (hoff : offDiagonalNonvanishingStatement)
    (weightRaise : weightRaiseStatement) : regularFunctionsWeightIncrease maxWithSum := by
  intro 𝒞 g e b b' c p₁ hS hc hb hCases17 d p _ hp x hx
  obtain ⟨P, hIndexWeightEq, hPNeZero, hPSpec⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, hIndexWeightEq⟩ := exists_forms_after_weight_shift formDegreeBound hoff weightRaise hc hx hb hCases17
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (hIndexWeightEq f).1, fun f => (hIndexWeightEq f).2.2, hPNeZero,
      fun S _ _ y hy => (hPSpec S y hy).1, fun S _ _ y hy => (hPSpec S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, hIndexWeightEq f, h.weightedDeg_le f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end ArithmeticCore.AbelianHeights2.WittVectors2
