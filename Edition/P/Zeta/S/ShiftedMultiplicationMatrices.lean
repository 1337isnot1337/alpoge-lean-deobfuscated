/- Reading edition
Relates multiplication matrices by powers of X and by shifted cofactor powers to selection
and truncation matrices, checks integer-to-rational casts, and bounds a mapped
intersection by a local sum space.
-/

module

public import P.Zeta.N.NodePolynomialCoefficientMatrices
public import P.Zeta.P.PadicJetRelativeIndexBound
public import P.Zeta.S.ShiftTruncationJetFamilies

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.TruncationMatrices

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def shiftedNodeProjection (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.radius8) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem multMatrix_X_pow_mul_eq {m i : ℕ} (hmi : m + i = 2 * F.radius8) (v : Fin k) :
    multMatrix ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.radius8) * shiftedNodeProjection F m i v =
      selectionMatrix ℤ (fun r : Fin (2 * F.radius8) => (r, v)) * upperMask F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, multMatrix, shiftedNodeProjection, selectionMatrix, upperMask, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem multMatrix_mul_trunc_eq_shifted (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.radius8) (v : Fin k) :
    multMatrix (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * shiftedNodeProjection F m i v) =
      Matrix.of fun j p => shiftedCoeffMatrix F b m (j, v) p := by
  have hTruncMulMatrixEq : trunc ℤ b i * shiftedNodeProjection F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.radius8) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, shiftedNodeProjection, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [hTruncMulMatrixEq]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, multMatrix, shiftedCoeffMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.radius8 - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem intMatrixCast_trunc (b i : ℕ) : intMatrixCast ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [intMatrixCast, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem castMatrix_selectionMatrix {ι κ : Type} [DecidableEq ι] (f : κ → ι) : intMatrixCast ℚ (selectionMatrix ℤ f) = selectionMatrix ℚ f := by
  ext a j
  simp only [intMatrixCast, selectionMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem intMatrixCast_multMatrix_X_pow (m i e : ℕ) :
    intMatrixCast ℚ (multMatrix ((Polynomial.X : ℤ[X]) ^ m) i e) = multMatrix ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← LocalModels.map_multMatrix]
  rfl

theorem inf_comap_map_le_localSum (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) {t : ℕ} (ht : t < 2 * F.radius8 / b) :
    (A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (lowerMask F (t * b)) ⊥).map (shiftedCoeffMatrix F b (t * b)) ≤
      F.jetPolyImage ℓ (B (2 * F.radius8 - t * b)) b (2 * F.radius8 - t * b) := by
  have hm : t * b + b ≤ 2 * F.radius8 := by
    have h1 : t + 1 ≤ 2 * F.radius8 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.radius8 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.radius8 := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.radius8 - t * b) = 2 * F.radius8 := by omega
  have hTwoRSubSubEq : 2 * F.radius8 - (2 * F.radius8 - t * b) = t * b := by omega
  have hTwoRSubMem : 2 * F.radius8 - t * b ∈ sampledJetOrders F.radius8 b := by
    unfold sampledJetOrders
    rw [Finset.mem_image]
    refine ⟨2 * F.radius8 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel hBDvd]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hComplementEqOneSub : upperMask F (t * b) = 1 - lowerMask F (t * b) := by
    unfold upperMask lowerMask
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  have hc1 : c ∈ (A.placeImage ℓ (F.stackedSampledJets b B)).1 := SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_left hc
  have hc0 := SubmoduleModel.Sub.mem_comap2.1 (SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_right hc)
  simp only [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at hc0
  have hComplementFixesC : act2 (A.pl ℓ).T.W (upperMask F (t * b)) c = c := by
    rw [hComplementEqOneSub, arithmeticAction_sub_apply, arithmeticAction_one_apply, hc0, sub_zero]
  unfold UniformNodeData.jetPolyImage
  rw [SubmoduleModel.Sub.mem_pi2]
  intro v
  rw [SubmoduleModel.Sub.mem_map2]
  set i := 2 * F.radius8 - t * b with hi
  set d := act2 (A.pl ℓ).T.W (shiftedNodeProjection F (t * b) i v) c with hdDef
  have hMapLeComponent : (F.stackedSampledJets b B).map (intMatrixCast ℚ (selectionMatrix ℤ fun r : Fin (2 * F.radius8) => (r, v))) ≤ F.nodeJetSubspace b B v := by
    rw [castMatrix_selectionMatrix, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := SubmoduleModel.Sub.mem_map_reindex.1 hx
    exact (SubmoduleModel.Sub.mem_pi2.1 hz) v
  have hd : d ∈ (A.placeImage ℓ ((F.nodeJetSubspace b B v).comap2 (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8)))).1 := by
    have e1 := A.frobeniusLift_comap ℓ (multMatrix ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.radius8)) ⊤ (F.nodeJetSubspace b B v)
    rw [top_inf_eq, intMatrixCast_multMatrix_X_pow] at e1
    rw [hTwoRSubSubEq, e1, SubmoduleModel.Sub.val_inf]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.placeImage ℓ (F.stackedSampledJets b B)).map (shiftedNodeProjection F (t * b) i v)).1 := SubmoduleModel.Sub.mem_map2.2 ⟨c, hc1, rfl⟩
      exact SubmoduleModel.Sub.le_iff_pointwise.1 ((A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone le_top)) h1
    · apply SubmoduleModel.Sub.mem_comap2.2
      rw [hdDef, ← arithmeticAction_mul_apply, multMatrix_X_pow_mul_eq F hmi v, arithmeticAction_mul_apply, hComplementFixesC]
      have h2 : act2 (A.pl ℓ).T.W (selectionMatrix ℤ fun r : Fin (2 * F.radius8) => (r, v)) c ∈
          ((A.placeImage ℓ (F.stackedSampledJets b B)).map (selectionMatrix ℤ fun r : Fin (2 * F.radius8) => (r, v))).1 :=
        SubmoduleModel.Sub.mem_map2.2 ⟨c, hc1, rfl⟩
      exact SubmoduleModel.Sub.le_iff_pointwise.1 ((A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone hMapLeComponent)) h2
  refine ⟨act2 (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : act2 (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.placeImage ℓ ((F.nodeJetSubspace b B v).comap2
        (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8)))).map (trunc ℤ b i)).1 :=
      SubmoduleModel.Sub.mem_map2.2 ⟨d, hd, rfl⟩
    have h4 := A.map_frobenius_lift2 ℓ (trunc ℤ b i)
      ((F.nodeJetSubspace b B v).comap2 (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8)))
    rw [intMatrixCast_trunc, UniformNodeData.block_family_comap_trunc F hb hBDvd hB hfin v hTwoRSubMem] at h4
    exact SubmoduleModel.Sub.le_iff_pointwise.1 h4 h3
  · rw [hdDef, ← arithmeticAction_mul_apply, ← arithmeticAction_mul_apply, Matrix.mul_assoc, multMatrix_mul_trunc_eq_shifted F b hmi v]
    funext j
    simp only [arithmeticAction_apply, Matrix.of_apply]

end ZetaTheory.Probabilistic.TruncationMatrices
