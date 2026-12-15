/- Reading edition
States the reduction chain for bounding logarithmic derivative denominators in Henselian
discretely valued extensions, and proves the bound from tower, tame step and prime-degree
step hypotheses.
-/

module
public import P.AbelianHeights.G.GaussValuationAndDlogDenominators

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def HasScaledLogDerivBound {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def LogDerivDenominatorBound : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def DenominatorBoundGivesDerivationBound : Prop :=
  LogDerivDenominatorBound → derivationDenominatorBound

def HenselianTowerExtension : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (valuationRing2 : ValuationSubring N) (valuationRing6 : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      valuationRing2.comap (algebraMap K' N) = O ∧
      (∀ z : K', valuationRing6 (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, valuationRing6 y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (valuationRing2.comap (algebraMap E N)) ∧
          HenselianLocalRing (valuationRing2.comap (algebraMap E N))

def TameStepPreservesBound : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    HasScaledLogDerivBound O D F ((l : K) ^ c) → HasScaledLogDerivBound O D M ((l : K) ^ c)

def PrimeDegreeStepBound : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    HasScaledLogDerivBound O D F ((l : K) ^ c) → HasScaledLogDerivBound O D M ((l : K) ^ (c + 1))

def DerivationBoundAssembly : Prop :=
  DenominatorBoundGivesDerivationBound → HenselianTowerExtension →
    TameStepPreservesBound → PrimeDegreeStepBound → derivationDenominatorBound

private theorem logDeriv_denominator_bound
    (hT : HenselianTowerExtension) (hm : TameStepPreservesBound)
    (hw : PrimeDegreeStepBound) : LogDerivDenominatorBound := by
  intro L' K' _ _ _ _ δ l hl F O hDVR hValuationAux hfin hδ hValNat hValBound D hDF hDSpec x hx
  obtain ⟨N, _, _, _, _, valuationRing2, valuationRing6, T, k, M, hTBound, hDN, hNormBound, hNormAux6, hNormSpec, hMAux11, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O hDVR hValuationAux hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ valuationRing2 ↔ z ∈ O := by
    intro z; rw [← hTBound]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have hlMem : (l : N) ∈ valuationRing2 := hcast ▸ (hmem _).2 hValNat
  have hInvNotMem : (l : N)⁻¹ ∉ valuationRing2 := by
    rw [← hcast, ← map_inv₀, hmem]; exact hValBound
  have hbase : HasScaledLogDerivBound valuationRing2 valuationRing6 (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have hz0 : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact hDSpec z hz hz0
  have hF := hE _ le_rfl
  have hStep := hm L' N l 0 hl _ T valuationRing2 hNormBound hF.1 hF.2 hNormAux6 hlMem hInvNotMem valuationRing6 (hDE _ le_rfl) (hDE T hNormBound)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      HasScaledLogDerivBound valuationRing2 valuationRing6 (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [hNormSpec]; exact ⟨hNormBound, hStep⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, hIhBound⟩ := ih (by omega)
      obtain ⟨hMSq, hrank⟩ := hMAux11 i (by omega)
      have hEAt := hE _ hle
      exact ⟨hle.trans hMSq, hw L' N l i hl (M i) (M (i + 1)) valuationRing2 hMSq hEAt.1 hEAt.2 hrank hlMem hInvNotMem
        valuationRing6 (hDE _ hle) (hDE _ (hle.trans hMSq)) hIhBound⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have hkLe : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel hkLe, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem hValNat _) htop

theorem derivation_bound_assembly2 : DerivationBoundAssembly :=
  fun hCont hT hm hw => hCont (logDeriv_denominator_bound hT hm hw)

def HenselianDVRUpwardClosed : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (valuationRing2 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (valuationRing2.comap (algebraMap F N)) →
    HenselianLocalRing (valuationRing2.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (valuationRing2.comap (algebraMap E N)) ∧
        HenselianLocalRing (valuationRing2.comap (algebraMap E N))

def UpwardClosureGivesTower : Prop :=
  HenselianDVRUpwardClosed → HenselianTowerExtension

def HenselizationReduction : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def HenselizationGivesBound : Prop :=
  HenselizationReduction → DenominatorBoundGivesDerivationBound

def DVRUpwardClosed : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (valuationRing2 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (valuationRing2.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (valuationRing2.comap (algebraMap E N))

def HenselianUpwardClosed : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (valuationRing2 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (valuationRing2.comap (algebraMap F N)) →
    HenselianLocalRing (valuationRing2.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (valuationRing2.comap (algebraMap E N))

theorem henselian_dvr_upward_closed (hD : DVRUpwardClosed)
    (hH : HenselianUpwardClosed) : HenselianDVRUpwardClosed :=
  fun L' N _ _ _ _ F valuationRing2 hfin hDVR hValuationAux E hE =>
    ⟨hD L' N F valuationRing2 hfin hDVR E hE, hH L' N F valuationRing2 hfin hDVR hValuationAux E hE⟩

def HenselianValuationUnique : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def UniquenessGivesHenselianUpward : Prop :=
  HenselianValuationUnique → HenselianUpwardClosed

def HenselizationExists : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (valRing2 : ValuationSubring M) (E : IntermediateField L' M)
      (derivation5 : Derivation L' E E),
      valRing2.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((derivation5 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (valRing2.comap (algebraMap E M)) ∧
      HenselianLocalRing (valRing2.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * derivation5 y : E) : M) ∈ valRing2

def HenselizationExistsReduces : Prop := HenselizationExists → HenselizationReduction

def NoConflictingHenselianValuations : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def NoConflictGivesUniqueness : Prop :=
  NoConflictingHenselianValuations → HenselianValuationUnique

end ArithmeticCore.AbelianHeights2
