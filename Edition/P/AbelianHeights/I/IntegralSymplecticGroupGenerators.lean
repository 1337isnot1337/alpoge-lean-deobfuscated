/- Reading edition
Proves that the standard symplectic matrix, symmetric upper shears and unimodular block
diagonal matrices generate the integral symplectic group by reducing primitive vectors and
fixing successive basis pairs.
-/

module
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

variable {g : ℕ}

private def standardGeneratorSubgroup (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def upperShear (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def lowerShear (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def symplecticBlockDiagonal (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma upper_shear_mem_closure (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    upperShear S hS ∈ standardGeneratorSubgroup g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma block_diagonal_mem_closure (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticBlockDiagonal U V h ∈ standardGeneratorSubgroup g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [symplecticBlockDiagonal, inv_eq_right_inv h]

private lemma lower_shear_mem_closure (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    lowerShear S hS ∈ standardGeneratorSubgroup g := by
  have hSymJMem : SymplecticGroup.symJ (Fin g) ℤ ∈ standardGeneratorSubgroup g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : lowerShear S hS = SymplecticGroup.symJ (Fin g) ℤ *
      upperShear (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [lowerShear, upperShear, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem hSymJMem (upper_shear_mem_closure _ _)) (inv_mem hSymJMem)

private lemma upper_shear_mul_vec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (upperShear S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [upperShear, fromBlocks_mulVec]

private lemma lower_shear_mul_vec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (lowerShear S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [lowerShear, fromBlocks_mulVec]

private lemma block_diagonal_mul_vec (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (symplecticBlockDiagonal U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [symplecticBlockDiagonal, fromBlocks_mulVec]

private def fixesPairsOutside (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma fixesPairsOutside.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : fixesPairsOutside F γ) (hδ : fixesPairsOutside F δ) : fixesPairsOutside F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma left_basis_eq_single (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma right_basis_eq_single (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma right_row_of_fixed_left_basis (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← left_basis_eq_single, h] at h2
  rw [left_basis_eq_single, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma left_row_of_fixed_right_basis (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← right_basis_eq_single, h] at h2
  rw [right_basis_eq_single, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def PrimitiveVector (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma PrimitiveVector.symplectic_mulVec {v : Fin g ⊕ Fin g → ℤ} (hWitness : PrimitiveVector v)
    (γ : symplecticGroup (Fin g) ℤ) : PrimitiveVector (γ.1 *ᵥ v) := by
  intro d hd
  apply hWitness d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def singleUpperShear (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  upperShear (single i i k) (by simp)

private def singleLowerShear (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  lowerShear (single i i k) (by simp)

private def pairedTransvection (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  symplecticBlockDiagonal (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma single_upper_shear_mem_closure (i : Fin g) (k : ℤ) : singleUpperShear i k ∈ standardGeneratorSubgroup g :=
  upper_shear_mem_closure _ _

private lemma single_lower_shear_mem_closure (i : Fin g) (k : ℤ) : singleLowerShear i k ∈ standardGeneratorSubgroup g :=
  lower_shear_mem_closure _ _

private lemma paired_transvection_mem_closure (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    pairedTransvection i j k hij ∈ standardGeneratorSubgroup g :=
  block_diagonal_mem_closure _ _ _

private lemma single_upper_shear_mul_vec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (singleUpperShear i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [singleUpperShear, upper_shear_mul_vec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma single_lower_shear_mul_vec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (singleLowerShear i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [singleLowerShear, lower_shear_mul_vec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma paired_transvection_mul_vec (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (pairedTransvection i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [pairedTransvection, block_diagonal_mul_vec]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma single_upper_shear_fixes_outside {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    fixesPairsOutside F (singleUpperShear i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [single_upper_shear_mul_vec] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma single_lower_shear_fixes_outside {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    fixesPairsOutside F (singleLowerShear i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [single_lower_shear_mul_vec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma paired_transvection_fixes_outside {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : fixesPairsOutside F (pairedTransvection i j k hij) := by
  intro l hl
  have hiNeL : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [paired_transvection_mul_vec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hiNeL, hjl]

private def weightedAbsNorm (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma weight_lt_of_one_pair_lt {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    weightedAbsNorm a' c' < weightedAbsNorm a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma exists_add_mul_nat_abs_lt (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma one_fixes_pairs_outside (F : Finset (Fin g)) : fixesPairsOutside F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma exists_generator_map_to_basis_vector (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, weightedAbsNorm a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      PrimitiveVector (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ standardGeneratorSubgroup g ∧
        fixesPairsOutside F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ standardGeneratorSubgroup g →
      fixesPairsOutside F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → weightedAbsNorm a' c' < weightedAbsNorm a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ standardGeneratorSubgroup g ∧
          fixesPairsOutside F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm hVectorEq hMapEq hw hs'
    obtain ⟨h, hh, hProp9, hInductionConclusion⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (hMapEq ▸ hprim.symplectic_mulVec m)
    exact ⟨h * m, mul_mem hh hm, hProp9.mul hVectorEq, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, hMapEq, hInductionConclusion]⟩
  have hNonzeroMemF : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have hSupportedStep : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have hDefinable3 := hNonzeroMemF i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := exists_add_mul_nat_abs_lt (a i) (c i) hci hle
      exact step (singleUpperShear i k) _ _ (single_upper_shear_mem_closure i k) (single_upper_shear_fixes_outside hDefinable3 k)
        (single_upper_shear_mul_vec i k a c) (weight_lt_of_one_pair_lt i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a hDefinable3 (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := exists_add_mul_nat_abs_lt (c i) (a i) hai hlt.le
      exact step (singleLowerShear i k) _ _ (single_lower_shear_mem_closure i k) (single_lower_shear_fixes_outside hDefinable3 k)
        (single_lower_shear_mul_vec i k a c) (weight_lt_of_one_pair_lt i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, hSupportedStep i _ c hDefinable3 (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have hDefinable3 := hNonzeroMemF i (Or.inr hci)
    refine step (singleLowerShear i (-1) * singleUpperShear i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (single_lower_shear_mem_closure i _) (single_upper_shear_mem_closure i _))
      ((single_lower_shear_fixes_outside hDefinable3 _).mul (single_upper_shear_fixes_outside hDefinable3 _)) ?_
      (weight_lt_of_one_pair_lt i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a hDefinable3 (fun j hj => (hs j hj).1) j hj,
        hSupportedStep i _ c hDefinable3 (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, single_upper_shear_mul_vec, single_lower_shear_mul_vec]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ standardGeneratorSubgroup g ∧ fixesPairsOutside F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := exists_add_mul_nat_abs_lt (a i) (a j) haj hle
      have hDefinable3 := hNonzeroMemF i (Or.inl hai)
      have hAtJ := hNonzeroMemF j (Or.inl haj)
      refine step (pairedTransvection i j k hij) (a + Pi.single i (k * a j)) 0
        (paired_transvection_mem_closure i j k hij) (paired_transvection_fixes_outside hDefinable3 hAtJ k hij) ?_
        (weight_lt_of_one_pair_lt i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a hDefinable3 (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [paired_transvection_mul_vec]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have hAtQ := hNonzeroMemF q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, one_fixes_pairs_outside F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨pairedTransvection q p (-1) hqp * pairedTransvection p q 1 (Ne.symm hqp),
        mul_mem (paired_transvection_mem_closure _ _ _ _) (paired_transvection_mem_closure _ _ _ _),
        (paired_transvection_fixes_outside hAtQ hp _ _).mul (paired_transvection_fixes_outside hp hAtQ _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, paired_transvection_mul_vec, paired_transvection_mul_vec]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨singleLowerShear q 1 * singleUpperShear q (-2) * singleLowerShear q 1,
        mul_mem (mul_mem (single_lower_shear_mem_closure _ _) (single_upper_shear_mem_closure _ _)) (single_lower_shear_mem_closure _ _),
        ((single_lower_shear_fixes_outside hp _).mul (single_upper_shear_fixes_outside hp _)).mul (single_lower_shear_fixes_outside hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        single_lower_shear_mul_vec, single_upper_shear_mul_vec, single_lower_shear_mul_vec]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨pairedTransvection q p 1 hqp * pairedTransvection p q (-1) (Ne.symm hqp),
        mul_mem (paired_transvection_mem_closure _ _ _ _) (paired_transvection_mem_closure _ _ _ _),
        (paired_transvection_fixes_outside hAtQ hp _ _).mul (paired_transvection_fixes_outside hp hAtQ _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, paired_transvection_mul_vec, paired_transvection_mul_vec]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma reduce_partner_fixing_left_basis (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ standardGeneratorSubgroup g ∧ fixesPairsOutside F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with hS4
  have hS : Sᵀ = S := by
    rw [hS4, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with hdDef2
  have hd : d p = 0 := by simp [hdDef2, he, hcp]
  have hOuterMulSelfZero : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hOuterMulSelfZero]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [hS4, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨symplecticBlockDiagonal _ _ hUV * upperShear S hS,
    mul_mem (block_diagonal_mem_closure _ _ _) (upper_shear_mem_closure _ _), ?_, ?_, ?_⟩
  · intro j hj
    have hPNeJ : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [hdDef2, he, (hs j hj).2, Ne.symm hPNeJ]
    have hMulSingleZero : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [hS4, he, hPNeJ, Ne.symm hPNeJ, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, block_diagonal_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, hMulSingleZero,
        block_diagonal_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm hPNeJ, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, block_diagonal_mul_vec]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_shear_mul_vec, hSc, block_diagonal_mul_vec]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, hdDef2, hcp, Pi.single_apply]

private lemma mul_vec_left_basis_apply (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [left_basis_eq_single, mulVec_single_one]; rfl

private lemma mul_vec_right_basis_apply (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [right_basis_eq_single, mulVec_single_one]; rfl

private lemma exists_mul_fixing_basis_pair (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : fixesPairsOutside F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ standardGeneratorSubgroup g ∧ fixesPairsOutside F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with hWitness
  have hVZeroOffF : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hWitness, mul_vec_left_basis_apply,
      right_row_of_fixed_left_basis γ j (hγ j hj).1, left_row_of_fixed_right_basis γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : PrimitiveVector (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, hWitness]
    refine PrimitiveVector.symplectic_mulVec (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := exists_generator_map_to_basis_vector F p hp _ _ _ rfl hVZeroOffF hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← hWitness, hv₁]
  have hDeltaMem : fixesPairsOutside F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hWZeroOffF : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, mul_vec_right_basis_apply,
      right_row_of_fixed_left_basis δ j (hDeltaMem j hj).1, left_row_of_fixed_right_basis δ j (hDeltaMem j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, mul_vec_right_basis_apply, right_row_of_fixed_left_basis δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := reduce_partner_fixing_left_basis F p hp _ _ hWZeroOffF hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_closure_of_fixes_pairs_outside (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, fixesPairsOutside F γ → γ ∈ standardGeneratorSubgroup g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have hGammaEqOne : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [mul_vec_left_basis_apply, left_basis_eq_single] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [mul_vec_right_basis_apply, right_basis_eq_single] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [hGammaEqOne]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, hProp9, h₁, h₂⟩ :=
      exists_mul_fixing_basis_pair _ p (Finset.mem_insert_self p F) γ hγ
    have hF : fixesPairsOutside F (h * γ) := by
      intro j hj
      by_cases hPNeJ : j = p
      · subst hPNeJ; exact ⟨h₁, h₂⟩
      · exact (hProp9.mul hγ) j (by simp [hPNeJ, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem integral_symplectic_generators : symplecticGeneratorsClosure := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact mem_closure_of_fixes_pairs_outside Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end ArithmeticCore.AbelianHeights2
