/- Reading edition
Constructs equivalences splitting original and scaled boxes into coordinate pairs and
remaining coordinates, then verifies compatibility with shears and extraction.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.B.BalancedStackFilteredShift
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.ZeroEstimates.I.IndependentFiltrationBoxSums
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.PairedBoxDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

abbrev hScale10 : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : PairDecomposition Unit Empty hScale10 := Equiv.refl _

section Blocks

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  [DecidableEq Rest] (e : PairDecomposition Pl Rest σ)

def inj (π : Pl) (α : hScale10) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ Rest)) (fun x : Empty => x.elim) α)

abbrev AlgNumbers (Q : σ → ℕ) (π : Pl) : hScale10 → ℕ := fun α => Q (inj e π α)

theorem complexify_add_inj (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : hScale10) :
    e.scaledModuli a Q (inj e π α) = e₂.scaledModuli a (AlgNumbers e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [PairDecomposition.scaledModuli, inj, e₂, AlgNumbers]
  · exact x.elim

instance instNeZeroScaledPairModulus (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.scaledModuli a Q α)] (π : Pl) (α : hScale10) :
    NeZero (e₂.scaledModuli a (AlgNumbers e Q π) α) :=
  ⟨by rw [← complexify_add_inj]; exact NeZero.ne _⟩

def SignedDigitExpansion (Q : σ → ℕ) : Pl ⊕ Rest → Type :=
  Sum.elim (fun π => Box (AlgNumbers e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def scaledBlock (a : ℕ) (Q : σ → ℕ) : Pl ⊕ Rest → Type :=
  Sum.elim (fun π => Box (e₂.scaledModuli a (AlgNumbers e Q π))) (fun i => ZMod (e.scaledModuli a Q (e (Sum.inr i))))

instance instFintypeBlock (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (SignedDigitExpansion e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance instFintypeScaledBlock (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.scaledModuli a Q α)] : ∀ β, Fintype (scaledBlock e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def splitBox (Q : σ → ℕ) (X : Box Q) : ∀ β, SignedDigitExpansion e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def joinBlocks (Q : σ → ℕ) (Z : ∀ β, SignedDigitExpansion e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (AlgNumbers e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def boxBlockEquiv (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, SignedDigitExpansion e Q β where
  toFun := splitBox e Q
  invFun := joinBlocks e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [joinBlocks, splitBox, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [joinBlocks, splitBox, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [joinBlocks, splitBox, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [joinBlocks, splitBox, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem val_natCast_val_of_eq {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def splitScaledBlocks (a : ℕ) (Q : σ → ℕ) (X' : Box (e.scaledModuli a Q)) : ∀ β, scaledBlock e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.scaledModuli a (AlgNumbers e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def joinScaledBlocks (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, scaledBlock e a Q β) : Box (e.scaledModuli a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) (.inl ((), i))).val : ZMod (e.scaledModuli a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.scaledModuli a Q (e (Sum.inr i)))).val : ZMod (e.scaledModuli a Q α))

def scaledBoxBlockEquiv (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.scaledModuli a Q α)] : Box (e.scaledModuli a Q) ≃ ∀ β, scaledBlock e a Q β where
  toFun := splitScaledBlocks e a Q
  invFun := joinScaledBlocks e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [joinScaledBlocks, splitScaledBlocks, Equiv.symm_apply_apply]
      rw [val_natCast_val_of_eq (complexify_add_inj e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [joinScaledBlocks, splitScaledBlocks, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := val_natCast_val_of_eq (complexify_add_inj e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.scaledModuli a (AlgNumbers e Q π) (Sum.inl ((), i))))
        show ((joinScaledBlocks e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.scaledModuli a (AlgNumbers e Q π) (Sum.inl ((), i)))) = _
        simp only [joinScaledBlocks, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [joinScaledBlocks, splitScaledBlocks, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.scaledModuli a Q (e (Sum.inr i))))

theorem admissibleScale_pair {Q : σ → ℕ} {a : ℕ} (ha : e.AdmissibleScale a Q) (π : Pl) : e₂.AdmissibleScale a (AlgNumbers e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem split_shear_pair (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    splitBox e Q (e.shearMatrix v X) (.inl π) = e₂.shearMatrix v (splitBox e Q X (.inl π) : Box (AlgNumbers e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.shear5 v X (e (Sum.inl (π, i))) = e₂.shear5 v (splitBox e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [PairDecomposition.shear5, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem split_shear_rest (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : Rest) :
    splitBox e Q (e.shearMatrix v X) (.inr i) = splitBox e Q X (.inr i) := by
  show e.shear5 v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [PairDecomposition.shear5, Equiv.symm_apply_apply]

theorem splitScaledBlocks_pair_val (a : ℕ) (Q : σ → ℕ) (X' : Box (e.scaledModuli a Q)) (π : Pl) (α : hScale10) :
    ((splitScaledBlocks e a Q X' (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) α).val = (X' (inj e π α)).val :=
  val_natCast_val_of_eq (complexify_add_inj e Q a π α) _

theorem lowDigit_splitScaledBlocks (a : ℕ) (Q : σ → ℕ) (X' : Box (e.scaledModuli a Q)) (π : Pl) :
    e₂.recoveredLowerValue a (splitScaledBlocks e a Q X' (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) () = e.recoveredLowerValue a X' π := by
  unfold PairDecomposition.recoveredLowerValue
  rw [splitScaledBlocks_pair_val, splitScaledBlocks_pair_val]
  rfl

theorem highDigit_splitScaledBlocks (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.scaledModuli a Q)) (π : Pl) :
    e₂.recoveredUpperValue a wi (splitScaledBlocks e a Q X' (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) () = e.recoveredUpperValue a wi X' π := by
  unfold PairDecomposition.recoveredUpperValue
  rw [lowDigit_splitScaledBlocks, splitScaledBlocks_pair_val, splitScaledBlocks_pair_val]
  rfl

theorem split_ex_pair (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.scaledModuli a Q)) (π : Pl) :
    splitBox e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (splitScaledBlocks e a Q X' (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (splitScaledBlocks e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [PairDecomposition.ex, Equiv.symm_apply_apply, hs]
    rw [highDigit_splitScaledBlocks, lowDigit_splitScaledBlocks]
    rfl
  · exact x.elim

theorem split_ex_rest (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.scaledModuli a Q)) (i : Rest) :
    splitBox e Q (e.ex a wi X') (.inr i) =
      (((splitScaledBlocks e a Q X' (.inr i) : ZMod (e.scaledModuli a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [PairDecomposition.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end ZetaTheory.PairedBoxDecomposition
