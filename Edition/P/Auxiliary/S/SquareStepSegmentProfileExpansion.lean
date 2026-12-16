/- Reading edition
Defines segment profiles and active bit counts from decoded tri-bits, proves their
decodability, and combines gadget, scheduling and growth estimates to build the square
step local product expansion.
-/

module

public import P.Auxiliary.S.SquareStepSlotScheduling
public import P.Auxiliary.C.CheapDecodabilityOfSumsAndCounts
public import P.Auxiliary.B.BoundedEqualityExpansionTransforms

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : ExpansionContext} {D depth4 X Λ R : Type} [Fintype D] [Fintype depth4] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : squareCoords D depth4 → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : squareCoords D depth4 → X → (R → F) → ℕ} {V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly}

private lemma block_fin_mul_fin_eight {z : ℕ} [Fact (2 ≤ z)] : Condition z (1 + 8) (Fin z × Fin 8) :=
  Condition.fin.abelianProd ((Condition.constantLift (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (TaggedIndex D depth4 × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : TaggedIndex D depth4)
def assembleBits (j : Fin z) : TriBits := fun b => ω (bit ((g, o), j) b)
def segmentProfile : rowProfile :=
  (pairCounts (n · · ω) o g, fun row =>
    countSatisfying (activeSlot row (quarterMin (pairCounts (n · · ω) o g)) fun j => centeredMatrixOfCode (assembleBits bit o ω g j)))
def activeBoolBitCount : ℕ :=
  countSatisfying fun j : Fin z => j < quarterMin (pairCounts (n · · ω) o g) ∧ (centeredMatrixOfCode (assembleBits bit o ω g j)).isRight

variable {n} {Γ : ValueContext (Fin z) z}
lemma segment_profile_cheap_decodable (hn : ∀ k o, IsCheapDecodable Γ c (n k o)) :
    IsCheapDecodable Γ (card (TaggedIndex D depth4) * (14 * c + 1400 + 2) + (14 * c + 1400)) (segmentProfile n bit o) := by
  refine IsCheapDecodable.pi_family fun g => ?_
  have hl := (hn (falseTaggedIndex g) o).pair2 (hn (taggedIndexImage g) o)
  refine ((hl.pair2 (IsCheapDecodable.pi_family fun row : Bool => hl.card_filter2 (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < quarterMin s ∧ t.2 < sideSharedArity row (centeredMatrixOfCode b))
    block_fin_mul_fin_eight)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def splitGadgetPolynomial (π : D → Equiv.Perm X) (cl : squareCoords D depth4 → Bool → Fin 𝒜.z → Λ)
    (n : squareCoords D depth4 → X → (R → F) → ℕ) (bit : (TaggedIndex D depth4 × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → LaurentPoly)
    (ω : R → F) (a : X × ExtendedLabel D depth4 → Λ → 𝒜.W) : LaurentPoly :=
  indicator2 (combined_hypotheses π cl (n · · ω) a) * ∏ g, ∏ o, segmentProduct (𝓦 := 𝒜.currentFamily) ψ (quarterMin (pairCounts (n · · ω) o g))
    (widthFactor cl g (pairCounts (n · · ω) o g)) (fun j => centeredMatrixOfCode (assembleBits bit o ω g j))
    (∀ j : Fin 𝒜.z, isValidAct (j < quarterMin (pairCounts (n · · ω) o g)) (assembleBits bit o ω g j))
    fun v => a (rotatedPoint π g v o)

abbrev extendedStep {U : Type} (component2 : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim component2 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma split_gadget_step {component2 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → LaurentPoly}
    (ok : 𝒜.withinBounds) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, IsSplitGadget 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × ExtendedLabel D depth4) * 𝒜.Γ.budget c ≤ 𝒜.nb) (h3 : card ((TaggedIndex D depth4 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V fun ω (a : X × ExtendedLabel D depth4 → Λ → 𝒜.W) =>
      indicator2 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (normalize_permutation_endpoints π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (normalize_permutation_endpoints π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', boundedProductExpansion 𝒜.P (𝒜.k + 1) 𝒜.f (extendedStep (U := (TaggedIndex D depth4 × X) × Fin 𝒜.z) component2 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      HasLocalProductExpansion (𝒜.next 1) c N (Good 𝒜.σ₁ (extendedStep component2 (𝒜.P.i₀ + 𝒜.k))) V'
        (splitGadgetPolynomial (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := HasLocalProductExpansion.exists_power_series_correction (U := (TaggedIndex D depth4 × X) × Fin 𝒜.z) ok hk hR
    (fun κ => combined_hypotheses π cl (n · · κ)) _
    (fun κ a u => guardedPhi (fun s => ψ s (cmFieldPropertiesProof π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < quarterMin (pairCounts (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact guardedPhi_reduces (hψ _)) (fun _ _ _ => guardedPhi_eq_sum)
    (fun _ _ _ _ => weight_zero_of_both) h1 h2 h3 (h.congr fun ω a => by
      rw [prod_boolIndicator, indicator_mul]; exact (bool_indicator_congr (constraints_iff_split (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [splitGadgetPolynomial, Fintype.prod_prod_type (α₁ := TaggedIndex D depth4 × X),
    Fintype.prod_prod_type (α₁ := TaggedIndex D depth4)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (prod_stage_cost_eq_segment_product (𝓦 := 𝒜.currentFamily) _).symm

variable {bit : (TaggedIndex D depth4 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma map_a4 {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : TaggedIndex D depth4) :
    quarterMin (segmentProfile (z := z) n bit o ω g).1 * 4 ≤ n (falseTaggedIndex g) o ω :=
  (quarter_le_counts o g).1

lemma option_vertex_factor_cheap_decodable (A : SideFactorFamily 𝒜.W) (o : X) (hμ : IsCheapDecodable 𝒜.Γ c₁ (segmentProfile n bit o)) (g : TaggedIndex D depth4) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    IsCheapDecodable 𝒜.Γ (19 * c₁ + 6000) fun ω => optionVertexFactor (𝓦 := 𝒜.currentFamily) A (!opt (segmentProfile n bit o ω))
      (quarterMin (pairCounts (n · · ω) o g)) (widthFactor cl g (pairCounts (n · · ω) o g)) (fun j => centeredMatrixOfCode (assembleBits bit o ω g j))
      (∀ j : Fin 𝒜.z, isValidAct (j < quarterMin (pairCounts (n · · ω) o g)) (assembleBits bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.card_filter2 (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ isValidAct (j < quarterMin (μ g).1) b) Condition.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (indicator2 (m = 0) : LaurentPoly)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact bool_indicator_congr (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((IsCheapDecodable.pi_family fun i : Fin 8 => hμ.card_filter2 (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < quarterMin (μ g).1 ∧ t.2 < sideSharedArity (!opt μ) (centeredMatrixOfCode b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    block_fin_mul_fin_eight).pair2 hμ).pair2
    (IsCheapDecodable.coords2 fun b => bit ((g, o), j) b)).map (fun x =>
      vertexFactor (𝓦 := 𝒜.currentFamily) A (!opt x.1.2) (quarterMin (x.1.2 g).1) (widthFactor cl g (x.1.2 g).1) v j (centeredMatrixOfCode x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω => ?_
  · simp <;> omega
  simp only [optionVertexFactor, Option.elim]
  congr 1
  funext i
  unfold growthRate
  congr 1
  ext
  simp only [Finset.mem_filter]
  rfl

lemma segment_consistency_expansion {A : SideFactorFamily 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → LaurentPoly}
    (hA : ∀ row s side, 𝒜.FieldInequalityAt _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ))
    (hμ : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (segmentProfile n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : HasLocalProductExpansion 𝒜 c N G V (splitGadgetPolynomial π cl n bit ψ)) :
    HasLocalProductExpansion 𝒜 (c + card (TaggedIndex D depth4 × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (TaggedIndex D depth4) * card X)) G V
      fun ω a => indicator2 (scheduleConstraints π cl (n · · ω) (segmentProfile n bit · ω) (fun o => opt (segmentProfile n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : Condition 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold Condition
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (HasLocalProductExpansion.expand_local_factors (((Condition.constantLift Bool).mono (show card Bool ≤ 2 by simp)).abelianProd Condition.fin) hC (rotatedPoint π)
    (rotatedPoint_injective π) (fun g o v u =>
      ((hμ o).map fun μ => auxSupport (quarterMin (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => option_vertex_factor_cheap_decodable A o (hμ o) g v)
    (fun g o ω => segment_product_decomposition (hA _) (hψ _) (by
      show 8 * quarterMin (segmentProfile n bit o ω g).1 ≤ _; have := map_a4 n bit ω o g; have := hn (falseTaggedIndex g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (indicator_mul _ _).symm
  calc _ ≤ ∑ g : TaggedIndex D depth4, ∑ o, (13 * n (falseTaggedIndex g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := map_a4 n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sum_squareCoords_split] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma link_data_cheap_decodable {μ : X → (R → F) → TaggedIndex D depth4 → rowProfile} {op : X → (R → F) → Bool}
    (hn : ∀ k o, IsCheapDecodable 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (μ o)) (ho : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (op o))
    (q p o) :
    IsCheapDecodable 𝒜.Γ (card (ComplementaryIndex D depth4) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((IsCheapDecodable.pi_family fun k' : ComplementaryIndex D depth4 => hn k' o).pair2 (ho o)).pair2 (ho (π k.1.1 o))).map
      fun x => plainRow cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).pair2 (ho o)).map fun x => gadgetRow cl x.1 x.2 g p).mono ?_
    omega

lemma expand_linking_constraints {μ : X → (R → F) → TaggedIndex D depth4 → rowProfile} {op : X → (R → F) → Bool} (ho : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = pairCounts (n · · ω) o g)
    (h : HasLocalProductExpansion 𝒜 c N G V fun ω a => indicator2 (scheduleConstraints π cl (n · · ω) (μ · ω) (op · ω) a)) :
    HasLocalProductExpansion 𝒜 (card (ExtendedLabel D depth4 × ExtendedLabel D depth4) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → squareSite D depth4 Λ 𝒜.z → 𝒜.W) =>
      indicator2 (∀ q o p (j : Fin 𝒜.z), j < (rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (endpointPermutation π q (rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (endpointPermutation π q (rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((rowSchedule π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (HasLocalProductExpansion.stageFactor h (fun ω x => squarePoint π (op x.1 ω) x) (fun y => ((extendedKey π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [squarePoint]) fun y => (ho _).map fun b => squarePoint π b _ = y).congr fun ω a =>
      bool_indicator_congr (schedule_iff (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {component2 : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma growth_restrict_inl (h : Good σ (extendedStep component2 i) ω) : Good σ component2 fun r => ω (.inl r) := Good.restrict_inl h
lemma growth_inr_count_le (h : Good σ (extendedStep component2 i) ω) (b : Bool) :
    countSatisfying (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma active_bool_bit_count_le {σ : ℕ} {ω : R → F} (h : ∀ b, countSatisfying (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, activeBoolBitCount n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, countSatisfying (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [count_prod2, Fintype.sum_prod_type (α₁ := TaggedIndex D depth4), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, countSatisfying fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((count_mono2 (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((count_le_of_surjective_on (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (count_prod2 _))
          exact (flag_of_isRight hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma link_length_square_sum_le {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, countSatisfying (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((rowSchedule π cl (n · · ω) (segmentProfile n bit · ω) (fun o => opt (segmentProfile n bit o ω)) q p o).effectiveLength : ℝ))
      ^ 2 / convolveMatrix q ≤
      (1 + δ) * (Ψ / 640 + card (TaggedIndex D depth4) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (activeBoolBitCount n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast active_bool_bit_count_le h
  rw [sum_comm] at hΨ ⊢
  simp only [sum_rowPotential_eq]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (TaggedIndex D depth4)) +
          (1 + δ⁻¹) * ∑ g, (activeBoolBitCount n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := opt_potential_le hδ (segmentProfile n bit o ω) (activeBoolBitCount n bit o ω) fun g =>
          exists_row_count_relation (by have := map_a4 n bit ω o g; have := hn (falseTaggedIndex g) o; omega) _
        rw [sum_squareCoords_split]
        simp only [segmentProfile, pairCounts] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : ComplementaryIndex D depth4) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
