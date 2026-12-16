/- Reading edition
Defines segmentProfile and splitGadgetPolynomial, proves decodability of profiles,
vertex factors, and rowSchedule, propagates HasLocalProductExpansion across gadget
splitting and reindexing, and bounds weighted squared link lengths for δ > 0.
-/

module

public import P.Auxiliary.S.SquareStepScheduling
public import P.Auxiliary.D.DecodableComplexityClosure
public import P.Auxiliary.E.EqualityLoadNormalizationUnderLifts

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : ExpansionContext} {D ExtraLabel X Λ R : Type} [Fintype D] [Fintype ExtraLabel] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : squareCoords D ExtraLabel → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : squareCoords D ExtraLabel → X → (R → F) → ℕ} {V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (TaggedIndex D ExtraLabel × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R →
    F) (g : TaggedIndex D ExtraLabel)
def assembleBits (j : Fin z) : TriBits := fun b => ω (bit ((g, o), j) b)
def segmentProfile : rowProfile :=
  (pairCounts (n · · ω) o g, fun row => countSatisfying (activeSlot row (quarterMin (pairCounts (n · · ω) o g)) fun j =>
      decodeTriBits (assembleBits bit o ω g j)))
def activeBoolBitCount : ℕ := countSatisfying fun j : Fin z => j < quarterMin (pairCounts (n · · ω) o g) ∧
    (decodeTriBits (assembleBits bit o ω g j)).isRight

variable {n} {Γ : ValueContext (Fin z) z}
lemma segment_profile_cheap_decodable (hn : ∀ k o, IsCheapDecodable Γ c (n k o)) :
    IsCheapDecodable Γ (card (TaggedIndex D ExtraLabel) * (14 * c + 1400 + 2) + (14 * c + 1400)) (segmentProfile n bit o) := by
  refine IsCheapDecodable.pi_family fun g => ?_
  have len : IsCheapDecodable Γ _ fun ω => pairCounts (n · · ω) o g := (hn (falseTaggedIndex g) o).pair2 (hn (trueTaggedIndex g) o)
  exact (len.pair2 (IsCheapDecodable.pi_family fun row => len.card_filter2 (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < quarterMin s ∧ t.2 < sideSharedArity row (decodeTriBits b))
        (CardLePow.fin.prod_bound (CardLePow.of_card _)))).mono (by simp; omega)
end data

def splitGadgetPolynomial (π : D → Equiv.Perm X) (cl : squareCoords D ExtraLabel → Bool → Fin 𝒜.z →
    Λ) (n : squareCoords D ExtraLabel → X → (R → F) → ℕ)
    (bit : (TaggedIndex D ExtraLabel × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → LaurentPoly)
    (ω : R → F) (a : X × ExtendedLabel D ExtraLabel → Λ → 𝒜.W) : LaurentPoly :=
  indicator2 (residualConstraints π cl (n · · ω) a) * ∏ g, ∏ o, segmentProduct (𝓦 :=
      𝒜.currentFamily) ψ (quarterMin (pairCounts (n · · ω) o g))
    (segmentLabels cl g (pairCounts (n · · ω) o g)) (fun j => decodeTriBits (assembleBits bit o ω g j))
    (∀ j : Fin 𝒜.z, isValidAct (j < quarterMin (pairCounts (n · · ω) o g)) (assembleBits bit o ω g j)) fun v => a (rotatedPoint π g v o)

abbrev extendedStep {U : Type} (component2 : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim component2 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma extend_split_gadget_expansion {component2 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 →
    𝒜.W) → LaurentPoly} (ok : 𝒜.withinBounds)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, IsSplitGadget 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × ExtendedLabel D ExtraLabel) * 𝒜.Γ.budget c ≤ 𝒜.nb) (h3 : card ((TaggedIndex D ExtraLabel × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V fun ω (a : X × ExtendedLabel D ExtraLabel → Λ →
        𝒜.W) => indicator2 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (condPerm π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (condPerm π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', boundedProductExpansion 𝒜.P (𝒜.k + 1) 𝒜.f (extendedStep (U :=
        (TaggedIndex D ExtraLabel × X) × Fin 𝒜.z) component2 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      HasLocalProductExpansion (𝒜.next 1) c N (Good 𝒜.σ₁ (extendedStep component2 (𝒜.P.i₀ + 𝒜.k))) V'
        (splitGadgetPolynomial (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := HasLocalProductExpansion.extend_product_expansion (U :=
      (TaggedIndex D ExtraLabel × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => residualConstraints π cl (n · · κ) a) _
    (fun κ a u => guardedPhi (ψ · (segmentBlockValues π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 <
        quarterMin (pairCounts (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => guardedWeight (ψ · (segmentBlockValues π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < quarterMin
        (pairCounts (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => guardedPhi_reduces (ok.1 ▸ hψ _)) (fun κ a u => guardedPhi_eq_sum) (fun κ a u b => weight_zero_of_both) h1 h2 h3
    (h.congr fun κ a => by rw [prod_boolIndicator, indicator_mul]; exact (bool_indicator_congr (constraints_iff_split (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [splitGadgetPolynomial, Fintype.prod_prod_type (α₁ := TaggedIndex D ExtraLabel × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (prod_stage_poly_eq_segment_product _).symm)

variable {bit : (TaggedIndex D ExtraLabel × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma option_vertex_factor_cheap_decodable (A : SideFactorFamily 𝒜.W) (o : X) (hμ : IsCheapDecodable 𝒜.Γ c₁
    (segmentProfile n bit o)) (g : TaggedIndex D ExtraLabel) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    IsCheapDecodable 𝒜.Γ (19 * c₁ + 6000) fun ω => optionVertexFactor (𝓦 :=
        𝒜.currentFamily) A (!opt (segmentProfile n bit o ω)) (quarterMin (pairCounts (n · · ω) o g))
      (segmentLabels cl g (pairCounts (n · · ω) o g)) (fun j => decodeTriBits (assembleBits bit o ω g j))
      (∀ j : Fin 𝒜.z, isValidAct (j < quarterMin (pairCounts (n · · ω) o g)) (assembleBits bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.card_filter2 (fun j => bit ((g, o), j)) (fun j s b => ¬ isValidAct (j < quarterMin (s g).1) b) CardLePow.fin).map
      fun m _ => indicator2 (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have hBitFamily := IsCheapDecodable.pi_family fun i : Fin 8 => hμ.card_filter2 (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < quarterMin (s g).1 ∧ t.2 < sideSharedArity (!opt s) (decodeTriBits b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (CardLePow.fin.prod_bound (CardLePow.of_card _))
    refine ((((hμ.pair2 (IsCheapDecodable.coords2 (bit ((g, o), j)))).pair2 hBitFamily).map fun s =>
        vertexFactor (𝓦 := 𝒜.currentFamily) A (!opt s.1.1)
      (quarterMin (s.1.1 g).1) (segmentLabels cl g (s.1.1 g).1) v j (decodeTriBits s.1.2) s.2).mono
          (by simp; omega)).congr fun ω => ?_
    simp only [optionVertexFactor, Option.elim, selectedRank, ← count_eq_card_filter]; rfl

lemma segment_consistency_expansion {A : SideFactorFamily 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) →
    LaurentPoly} (hA : ∀ row s side, 𝒜.IsAdmissible _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ))
    (hμ : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (segmentProfile n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : HasLocalProductExpansion 𝒜 c N G V (splitGadgetPolynomial π cl n bit ψ)) :
    HasLocalProductExpansion 𝒜 (c + card (TaggedIndex D ExtraLabel × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 *
        B + 4 * card (TaggedIndex D ExtraLabel) * card X)) G V
      fun ω a => indicator2 (scheduleConstraints π cl (n · · ω) (segmentProfile n bit · ω) (fun o =>
          opt (segmentProfile n bit o ω)) a) := by
  refine (HasLocalProductExpansion.expand_local_factors (residualFactor := fun ω a =>
      indicator2 (residualConstraints π cl (n · · ω) a)) ((CardLePow.of_card Bool).prod_bound CardLePow.fin) ?_
      (rotatedPoint π) (rotatedPoint_injective π)
    (fun g o v u => ?_) (fun g o => option_vertex_factor_cheap_decodable A o (hμ o) g)
    (fun g o ω => segment_product_decomposition (𝓦 := 𝒜.currentFamily) (hA _) (hψ _) ?_ _ _ _) (fun ω hω =>
        ?_) h).congr fun ω a => (indicator_mul ..).symm
  · have := 𝒜.hz.out; simp [CardLePow]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => auxSupport (quarterMin (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := quarter_le_counts (n := (n · · ω)) o g; have := hn (falseTaggedIndex g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (falseTaggedIndex g) o ω ≤ B := le_trans (by rw [sum_squareCoords_split]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, quarterMin (pairCounts (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (falseTaggedIndex g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (quarter_le_counts (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma link_data_cheap_decodable {μ : X → (R → F) → TaggedIndex D ExtraLabel → rowProfile} {op : X → (R → F) →
    Bool} (hn : ∀ k o, IsCheapDecodable 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (μ o)) (ho : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (op o)) (q p o) :
    IsCheapDecodable 𝒜.Γ (card (ResidualIndex D ExtraLabel) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
        rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((IsCheapDecodable.pi_family fun k : ResidualIndex D ExtraLabel => hn k o).pair2 ((ho o).pair2 (ho
      (π k.1.1 o)))).mono (by omega)).map
      fun s => plainRow cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).pair2 (ho o)).mono (by omega)).map fun s => gadgetRow cl s.1 s.2 g p

lemma expand_linking_constraints {μ : X → (R → F) → TaggedIndex D ExtraLabel → rowProfile} {op : X → (R → F) →
    Bool} (ho : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = pairCounts (n · · ω) o g)
    (h : HasLocalProductExpansion 𝒜 c N G V fun ω a => indicator2 (scheduleConstraints π cl (n · · ω) (μ · ω) (op · ω) a)) :
    HasLocalProductExpansion 𝒜 (card (ExtendedLabel D ExtraLabel × ExtendedLabel D ExtraLabel) + c + 2 * c₁ +
        414) N G V fun ω (a : X → squareSite D ExtraLabel Λ 𝒜.z → 𝒜.W) =>
      indicator2 (∀ q o p (j : Fin 𝒜.z), j < (rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (endpointPermutation π q (rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (endpointPermutation π q (rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.reindex (fun ω x => squarePoint π (op x.1 ω) x) (fun y => ((extendedPerm π y.2.2)⁻¹ y.1,
      y.2.1)) (fun _ _ => by simp [squarePoint])
    fun y => (ho ((extendedPerm π y.2.2)⁻¹ y.1)).map fun s => squarePoint π s ((extendedPerm π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => bool_indicator_congr (schedule_iff (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {component2 : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma good_restrict_inl (h : Good σ (extendedStep component2 i) ω) : Good σ component2 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma good_inr_count_le (h : Good σ (extendedStep component2 i) ω) (b : Bool) : countSatisfying (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma active_bool_bit_count_le {σ : ℕ} {ω : R → F} (h : ∀ b, countSatisfying (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, activeBoolBitCount n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, activeBoolBitCount n bit o ω g ≤ ∑ b, countSatisfying fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [activeBoolBitCount, count_eq_sum_indicator, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (flag_of_isRight h0.2) (by simp [assembleBits, *])
  have all : ∑ o, ∑ g, activeBoolBitCount n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, countSatisfying fun u => ω (bit u (.inl b)) = 1 := by
      simp only [count_prod2 (α := TaggedIndex D ExtraLabel × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * activeBoolBitCount n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((count_mono2 fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma link_length_square_sum_le {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, countSatisfying (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((rowSchedule π cl (n · · ω) (segmentProfile n bit · ω) (fun o =>
        opt (segmentProfile n bit o ω)) q p o).effectiveLength : ℝ)) ^ 2 / replicationWeight q ≤
      (1 + δ) * (Ψ / 640 + card (TaggedIndex D ExtraLabel) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((rowSchedule π cl (n · · ω) (segmentProfile n bit · ω) (fun o =>
      opt (segmentProfile n bit o ω)) q p o).effectiveLength : ℝ)) ^ 2 /
      replicationWeight q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (TaggedIndex D ExtraLabel)) +
        (1 + δ⁻¹) * ∑ g, (activeBoolBitCount n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := opt_potential_le hδ (segmentProfile n bit o ω) (activeBoolBitCount n bit o ω) fun g =>
      exists_row_count_relation (c := quarterMin (pairCounts (n · · ω) o g))
        (by have := quarter_le_counts (n := (n · · ω)) o g; have := hn (falseTaggedIndex g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : ResidualIndex D ExtraLabel, (n k o ω : ℝ) ^ 2 := by positivity
    rw [sum_rowPotential_eq, sum_squareCoords_split]
    simp only [segmentProfile, pairCounts] at h1 ⊢
    linarith
  have hSumSqLe : ∑ o, ∑ g, (activeBoolBitCount n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast active_bool_bit_count_le h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
