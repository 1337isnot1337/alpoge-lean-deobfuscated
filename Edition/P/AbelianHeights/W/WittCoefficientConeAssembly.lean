/- Reading edition
Computes the zeroth and first Witt coefficients of products with a unit whose zeroth
coefficient is one, and assembles these into the uniform cone bound.
-/

module
public import P.AbelianHeights.C.ConeWittPresentationReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem coeff_zero_pow_mul_of_coeff_one {t : WittVector p S}
    (ht : t.coeff 0 = 1) (n : ℕ) (w : WittVector p S) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem coeff_one_mul_of_coeff_zero_one [CharP S p] (hW : WittSecondCoeffPDerivation)
    {t : WittVector p S} (ht : t.coeff 0 = 1) (w : WittVector p S) :
    (t * w).coeff 1 = w.coeff 1 + t.coeff 1 * w.coeff 0 ^ p := by
  have h := (hW p S).map_mul t w
  simp only [WittVector.constantCoeff_apply, ht, one_pow, one_mul] at h
  rw [h]
  ring

theorem cone_bound_assembly : nonvanishingFromInputs := by
  intro hW hAux hL hS 𝒞
  obtain ⟨c, hc⟩ := hL 𝒞
  refine ⟨c, fun p _ k _ _ _ J 𝒮 𝒜 w ⟨ρ⟩ hg hRhoAux D _ x hx hxJ => ?_⟩
  have hLift : ∀ j, ∃ (x' : 𝒮.Red →ₐ[k] k) (f : 𝒮.Frame),
      (∀ l, x' (ρ.projection2 (X l)) = (x j l).coeff 0) ∧ 𝒜.Regular2 (x' : 𝒮.Red →+* k) ∧
        x' (𝒮.red (𝒮.jacobian f)) ≠ 0 := by
    intro j
    obtain ⟨hI, α, hα⟩ := hx j
    obtain ⟨x', -, -, hX, hG, -⟩ := hAux p k 𝒞 J 𝒮 𝒜 ρ k (x j) hI (hxJ j)
    obtain ⟨hreg, f, hf⟩ := ρ.regular x' α (by rw [hG]; exact hα.ne_zero)
    exact ⟨x', f, hX, hreg, hf⟩
  choose x' f hX hreg hJac using hLift
  obtain ⟨P, hP, hPSpec⟩ := hS p k 𝒮 𝒜 D (fun _ => k) x'
    (fun j i => (x j (.inl (ρ.final_consequence (f j) i))).coeff 1) f hreg hJac
  have hcoeff : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ (P f).coeff I ∈ 𝒮.grade d := by
    intro f I
    refine (hP.coeff_mem f I).imp_right fun ⟨d, hd, hmem⟩ => ⟨d, ?_, hmem⟩
    rw [hRhoAux] at hd
    exact_mod_cast hd
  choose Q hQHomogeneous hDegBound2 hDegreeLe6 hEvalEq61 using fun f => hc p k J 𝒮 𝒜 ρ f w (P f) (hcoeff f)
  have hExtend : ∀ f, Function.extend ρ.index Q 0 (ρ.index f) = Q f :=
    ρ.index.injective.extend_apply Q 0
  have hout : ∀ φ, φ ∉ Set.range ρ.index → Function.extend ρ.index Q 0 φ = 0 :=
    fun φ h => Function.extend_apply' _ _ _ h
  refine ⟨Function.extend ρ.index Q 0, fun φ => ?_, fun j => ⟨ρ.index (f j), ?_⟩, ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      rw [hExtend]
      exact ⟨hQHomogeneous f, hDegBound2 f, (hDegreeLe6 f).trans (hP.totalDegree_le f)⟩
    · rw [hout φ h]
      exact ⟨isWeightedHomogeneous_zero _ _ _, by rw [totalDegree_zero]; exact Nat.zero_le _,
        by rw [weightedTotalDegree_zero]; exact bot_le⟩
  · rw [hExtend, hEvalEq61 (f j) k (x j) (x' j) (hX j)]
    exact hPSpec j
  intro A _ _ y hy hyAux
  obtain ⟨hI, α, hα⟩ := hy
  obtain ⟨xA, δ, hδ, hX', hG, hXSpec⟩ := hAux p k 𝒞 J 𝒮 𝒜 ρ A y hI hyAux
  have hcov := ρ.covers A xA α (by simp only [AlgHom.coe_toRingHom, hG]; exact hα)
  have hFrameEq : ∀ f, 𝒮.value2 xA δ f (P f) = ev k _ y (Q f) := by
    intro f
    rw [hEvalEq61 f A y xA hX', ProductCompatibility.value2]
    congr 1
    funext i
    rw [ρ.frame_eq, hXSpec, aeval_X]
  have hOffRange : ∀ φ, φ ∉ Set.range ρ.index → (aeval y (𝒞.W φ)).coeff 0 ^ (p * 𝒮.dim) = 0 := by
    intro φ h
    rw [← hG, ρ.redToBase, ρ.mapSpec φ h, map_zero]
    exact zero_pow (Nat.mul_pos (Fact.out : p.Prime).pos hg).ne'
  refine ⟨fun φ φ' => ?_, fun φ t ht => ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · by_cases h' : φ' ∈ Set.range ρ.index
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        have := hP.cross A xA δ hcov hδ f f'
        rw [hFrameEq, hFrameEq, ρ.jacobianEq, ρ.jacobianEq] at this
        simp only [AlgHom.coe_toRingHom, hG] at this
        rw [hExtend, hExtend]
        exact this
      · rw [hout φ' h', map_zero, mul_zero, hOffRange φ' h', zero_mul]
    · rw [hout φ h, map_zero, mul_zero, hOffRange φ h, zero_mul]
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      have hCoeff : ∀ l, xA (ρ.projection2 (X l)) = (t ^ 𝒞.lossWeight l * y l).coeff 0 := fun l => by
        rw [coeff_zero_pow_mul_of_coeff_one ht, hX']
      rw [hExtend, hEvalEq61 f A _ xA hCoeff, hEvalEq61 f A y xA hX']
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact Subsingleton.elim _ _
      have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      refine Eq.trans ?_ (hP.translate f A xA (fun i => (y (.inl (ρ.final_consequence f i))).coeff 1)
        (t.coeff 1))
      congr 1
      funext i
      simp only [Cone.lossWeight, Sum.elim_inl, pow_one, coeff_one_mul_of_coeff_zero_one hW ht,
        AlgHom.coe_toRingHom, ρ.frame_eq, hG, aeval_X]
    · rw [hout φ h, map_zero, map_zero]

end ArithmeticCore.AbelianHeights2.SlotRelation
