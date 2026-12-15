/- Reading edition
Shows models representing the same form share finite log norms and relative heights,
scaling preserves regularity, and assembles these into equality of theta heights from norm
formulas.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria
public import P.AbelianHeights.I.ImportedModelInvariants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain MvPolynomial

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma fin_log_norm_eq_of_same_form (hF : formInEqOfTripleEq) (m m' : ImportedTopFormModel L K g)
    (hSameForm : m.representsSameForm m') : m.finLogNorm2 = m'.finLogNorm2 := by
  funext w
  unfold ImportedTopFormModel.finLogNorm2 ImportedTopFormModel.logNormSet2
  simp only [hF g L K m m' hSameForm]

private lemma rel_height_eq_of_same_form (hF : formInEqOfTripleEq) (m m' : ImportedTopFormModel L K g)
    (hSameForm : m.representsSameForm m') (hArchEq : ∀ s, m.archSqNorm2 s = m'.archSqNorm2 s) :
    m.relFaltingsHeight2 = m'.relFaltingsHeight2 := by
  unfold relFaltingsHeight2 ImportedTopFormModel.finLogNormSum2
  simp only [fin_log_norm_eq_of_same_form hF m m' hSameForm, hArchEq]

omit [NumberField L] in
private lemma regular_smul2 (hS : archSqNormSmul) (m : ImportedTopFormModel L K g) (c : L) (hc : c ≠ 0)
    (hm : m.Regular2) : (m.smul c hc).Regular2 := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have hSNe : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using hSNe
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end ImportedTopFormModel

theorem theta_height_eq_of_norm_formulas : thetaHeightEqOfNormFormulas := by
  intro hCardIter hMinimalInput hBase9 hMulClosure hNormAux hStep32 hFormTransfer hModelReg g
  obtain ⟨M₁, hM₁, hA⟩ := hCardIter g
  obtain ⟨M₂, hM₂, hB⟩ := hMinimalInput g
  obtain ⟨M₃, hM3Pos, hC⟩ := hBase9 g
  obtain ⟨M₄, hM4Pos, hD⟩ := hNormAux g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hAux F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have hM4Dvd : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, hASpec⟩ := hA M hM d₁ τ hτ L i y hy hζ hAux F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ hAux F ρ hρ m' hm'
  have hCSpec := hC M hM d₃ τ hτ L i y hy hζ hAux F ρ hρ m' hm'
  have hValFinite : ∀ w, m'.finLogNorm2 w ≠ ⊤ ∧ m'.finLogNorm2 w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), hCSpec w⟩
  have hp : (m'.smul a ha).Regular2 := ImportedTopFormModel.regular_smul2 hModelReg m' a ha hm'
  have hSameForm : m.representsSameForm (m'.smul a ha) := by
    change m.tripleForm = (m'.smul a ha).tripleForm
    rw [hStep32, hASpec]
  have hArchEq : ∀ s, m.archSqNorm2 s = (m'.smul a ha).archSqNorm2 s :=
    hD M hM hM4Dvd τ hτ L i y hy hζ hAux F ρ hρ m (m'.smul a ha) hp hSameForm
  rw [ImportedTopFormModel.rel_height_eq_of_same_form hFormTransfer m (m'.smul a ha) hSameForm hArchEq,
    ImportedTopFormModel.relFaltingsHeight_smul2 hMulClosure m' a ha hfin hValFinite hm']

end ArithmeticCore.AbelianHeights2
